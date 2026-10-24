# Independent PhysicsLogic Consumer

Run `python3 -B scripts/check_external_consumer.py` from the PhysicsLogic
package root. The runner creates a separate temporary Lake package with a
path dependency on the library and the library's exact locked dependencies.
It does not copy Git history, references, or generated artifacts into the
consumer's source tree. Its build products remain in the temporary workspace.

The audit still discovers every imported consumer declaration and uses one
shared kernel-collector traversal for foundational axioms and forbidden
paper/diagnostic dependencies. Public reuse is checked through a reverse
dependency index built from that same closed traversal, using the pinned
collector's type, value, opaque, constructor, recursor, and quotient rules.
Reachability is tested separately for each actual consumer; another client's
use cannot satisfy its obligation. Empty or duplicate use registries, missing
checked declarations, and nonpublic or nonconsumer ownership are rejected.

Every build runs positive and negative differential examples, including
type-only references, opaque values, cycles, and disconnected consumers.
For the slower exhaustive comparison of registered consumer/API combinations,
run `python3 -B scripts/check_external_consumer.py --compare-reference`.
This compares both present and absent dependencies with fresh kernel
traversals. It cannot be combined with `--check-only`. Timings distinguish
the shared trust traversal, reverse-index construction, and reuse queries;
no disk dependency cache or weakened shortcut policy is used.
The reference invocation also imports the auditor itself, so its declaration
totals include audit-support code and do not indicate additional physics clients.

The clients below import public technical or foundational modules, never
`PhysicsLogic.Papers`, source maps, or prebuilt countermodel witnesses:

- `ClassicalDynamics.ObservedHistoryReuse` constructs free-particle histories
  and verifies their actual derivatives. Six audited API uses connect
  measurable phase-state closure to paradigm determinism, derive an actual
  unique successor, expose position-only branching, retain a fixed-velocity
  sector, and reject evolution for a velocity absent from that sector.
  Closed velocity evolution does not require recovery of the initial
  position. These are pointwise diagnostics, not a stochastic Markov model or
  evidence of objective randomness.

- `MomentIdentification.lean` tests a limitation exposed by the Langevin
  application: equal mean and mean-square growth do not identify actual
  probability measures or temporal transport. Normalized finite ensembles
  have distinct fourth moments, fail stationary-increment and quartic
  generator balances, and exercise the philosophy determination API as well
  as the technical moment API. These are explicit diagnostic models, not
  microscopic Brownian dynamics; see `docs/validation/moment-identification.md`.
- `Langevin1908.lean` is a new source-grounded, frozen-library application
  of section II of the original 1908 paper, pp. 531-532. Actual probability
  integrals retain position-force and initial-position/displacement
  correlations separately. Explicit averaging and ODE-solution inputs give
  the displacement law with both the exponential-transient correction and
  the cross moment. The stationary specialization recovers the printed
  `thermalEnergy/(3*pi*viscosity*radius)` coefficient and nonvacuous spread.
  A normalized two-trajectory ensemble satisfies actual Newton motion,
  equipartition and symmetric zero-mean forcing while rejecting the force
  closure. Its symmetric unit displacement has squared mean one, but the
  position second-moment difference is three. Five audited API dependencies
  reuse the existing moment and nonvacuity deductions. Production semantics
  were not changed to enable this test. This is not white-noise dynamics,
  a microscopic fluid, a Svedberg refit, or a complete paper edition; see
  `docs/validation/langevin-1908.md` in the library for the frozen baseline.

- `MeasurementRecords.FiniteRecordReduction` independently instantiates the
  shared record-state API with three occupied environmental coordinates,
  amplitudes `5/13` and `12i/13`, and record overlap `8/9`. Four audited API
  uses derive the nonvacuous reduction, global purity with reduced mixedness,
  imaginary coherence `-160/507`, and reduced purity `243449/257049`.
  This is constructed API validation, not a newly held-out physics paper.

- `CriticalCollapse.lean` supplies the nonexact curve
  `m(g)=2*sqrt(|g|)*(1+g/(1+|g|))`, threshold five, and its own positive
  Schwarzschild mass/horizon readouts. Five audited public-API uses derive
  the zero mass limit, reject a positive mass floor, certify a nonvacuous
  realized family, obtain arbitrarily small positive horizon masses, and
  reject inferring a zero limit from a fixed absolute tolerance. These are
  algebraic exterior and mass-curve diagnostics, not Einstein-matter Cauchy
  evolutions, source simulations, or held-out-paper validation.

- `CosmologicalPosterior.lean` constructs a four-point prior on two actual
  matter/vacuum-density pairs and nuisance values 60 and 70. Its selected
  chi-square contrast gives Gaussian weights `1/3` and `1`, normalizer `8/3`,
  and marginal acceleration probability `3/4`. Sixteen source theorems and
  ten registered public-API uses test proper normalization, physical support,
  nuisance integration, the same deceleration event, and nonvacuous
  acceleration evidence. Independent flat-prior and coasting-atom controls
  retain the one-third threshold and boundary mass. These are finite
  posterior diagnostics, not historical supernova likelihoods or refits.

- `NebularCalibration.lean` constructs three independent synthetic objects
  with distances `(1,3,4)`, observed velocities `(11,17,32)`, projected
  corrections `(2,-3,1)`, coefficient `7`, and weights `(1,2,4)`. Its actual
  residuals are `(2,-1,3)` and weighted loss is `42`. Thirteen source theorems
  and seven audited API uses certify an inhabited positive-distance scale
  comparison, preserve loss under doubled distances and coefficient `7/2`,
  and preserve corrected data under paired numerical offsets. Controls reject
  changing only velocities or only distances, zero-scale residual invariance,
  negative-distance admissibility, and empty-sample nonvacuity. These are not
  historical catalogs, refits, cosmological conclusions, or a physical
  realization of the paired offset field as an observer boost.

- `ScaleFlowReuse` in `CondensedMatter.lean` independently constructs
  `g(t)=2*exp(-3*t)` and `g(t)=2*exp(-3*t)+eta` for positive eta and
  logarithmic width t. Twelve source theorems and four audited public API
  uses derive a zero limit for the first curve, exclude a persistent
  conducting response there, and calibrate the second curve's actual beta
  `-3+3*eta/g`. The curves differ by eta at every scale and the second has
  negative beta at every finite scale on its trajectory, but its limiting
  conductance is eta. Its beta function has a zero at eta, so it does not
  satisfy AALR's global negative-beta premise. These are conditional
  extrapolation controls, not microscopic Anderson models or fitted data.

- `SymmetryRoleReuse` in `ClassicalDynamics.lean` constructs actual
  translation-covariant unit-mass motion q''=-gamma*q'. Nineteen source
  theorems distinguish physical covariance, invariance of a candidate
  kinetic function, and its Euler-Lagrange realization. Two audited API
  uses derive free mechanical-momentum conservation and the distinct
  time-weighted canonical conservation law for damped motion. On the same
  damped trajectory, mechanical momentum changes from 1 to 1/2 while the
  weighted canonical momentum stays at 1. Compile-time checks reject
  projecting absent vacuum, descriptive, or variational roles from the
  focused physical interface, or physical roles from the variational one.
  These are constructed one-time-variable first-integral controls, not a
  claim that damping excludes all actions or conserved quantities, and not
  Noether's separate multidimensional conservation interpretation.
- `UnclassifiedOrbitReuse` in `QuantumInformation.lean` interprets four labels
  in a three-level Hilbert space with Hamiltonian diag(0,0,5). Global negation
  and exchange of two orthogonal ground states are actual unitary operators
  commuting with that Hamiltonian and inducing the same label flip. Global
  phase preserves every pure-state density matrix; the exchange changes one.
  Fourteen source theorems and two audited public API uses retain normalized
  states, actual energy eigenvalues, selected movement, and valid densities
  while separating the physical interpretations. A compile-time check rejects
  access to classification fields on the neutral interface. The labels do
  not enumerate the full ground-state manifold, and no thermodynamic
  symmetry-breaking transition or incomplete-observable gauge criterion is
  inferred. Its interpreted model now uses the selected physical interface
  without descriptive or variational fields; phase redundancy is witnessed
  by actual equality of pure-state densities.
- `SelectedStateReuse` in `CondensedMatter.lean` constructs the continuous
  free energy `F(T,q)=q^4+(T^2-9)q^2`. Its selected positive-temperature
  states minimize the actual function over all real q. The minima are
  exactly +/-2 at T=1 and zero at T=4. Four audited API dependencies derive
  selected-state breaking and the other minimum, and reject the excited
  asymmetric configuration q=1 at T=4. Reflection is functional and preserves
  the selected family. This is a homogeneous variational control, not a
  microscopic or finite-volume quantum transition proof.
- The `SuctionLayerReuse` namespace in `FluidCorrelations.lean` independently
  tests Blasius's pp. 7-8 boundary conditions with `rho=5`, dynamic viscosity
  `k=3`, `u=7*(1-exp(-2*y))`, and `v=-6/5`. Actual derivatives establish both
  full planar momentum equations and continuity. Two audited public API uses
  recover exact retained momentum balance and certify nonzero viscous balance
  with zero discarded-term budget. Thirteen source theorems retain tangential
  no-slip and far-field speed seven while rejecting impermeability and the
  original self-similarity weights. This is a constructed steady suction
  control, not a solution of the impermeable flat-plate boundary problem.
- `Fluctuations.lean` constructs a two-step walk on three sites with
  clockwise probability `3/4`. Its reversal starts at the actual endpoint,
  reverses step order, and flips orientation. Twenty audited public API uses
  derive normalized current-event probabilities, their ratio 9, possible
  reverse events, and statistical asymmetry. A uniform unbiased control
  keeps the same reversal without the bias. Initial probabilities
  `(1/2,1/3,1/6)` give one path ratio 27 but retain aggregate ratio 9;
  bounded reweighting gives bounds 3 and 27. The reverse path's initial site
  therefore matters to its actual weight. A separate family conditioned on
  the two monotone histories has ratio `3^n` and logarithmic rate `log(3)`.
  This is not the full walk distribution or a realization of either chaotic
  fluid. The construction tests the weight and time-scope distinctions in
  ECM 1993 pp. 2401-2402 and GC 1995 pp. 2695-2696, using 43 source theorems.
  Its finite current bin realizes the controlled approximation with the
  actual `log(9)` target, not the reference `log(3)`. The exact reference
  event can be empty. Fixed resolution does not give the reference's leading
  rate. Reweighting conditioned histories by `(n+1)^2` gives actual ratio
  `(n+1)^2*3^n` and an unbounded correction but unchanged rate `log(3)`.
  This preparation family is not asserted to be one stationary full path law.
- `MeasurementRecords.lean` constructs a three-outcome state with amplitudes
  `1/3`, `2i/3`, and `2/3`. Ten public API uses check calibrated agreement,
  normalization, preserved complex coefficients, and pointer versus
  correlation-only access. Two thermometers read `temperature+bias`:
  `(300,0)` and `(299,1)` both display 300 but have different temperatures.
  The library rejects temperature determination from that agreement and
  derives it when a separate bias reference is accessible. Refinement
  preserves a genuinely determined display fact, not an unsupported claim
  about the true temperature; an impossible record cannot determine a
  value. These tests add no consciousness or quantum-outcome ontology.
  Its independent `ReversalCalibration` model now computes an opposite-Doppler
  gain and thermally corrected gravity estimator from affine mean-response
  records. The two states `g=-1, T_up=1/2, T_down=-1/2` and
  `g=-2, T_up=T_down=0` share signal and calibration contrasts when the gain
  is 5, intrinsic offset -6, and thermal coefficient -2. Positive absolute
  temperatures are retained; shifts use constructed `10^-15` units and
  temperatures are offsets in kelvin from 300 K. Two additional audited public API uses prove
  that thermometry permits gravity determination and that the shared count
  records alone do not. Ten new source theorems also check the decoder and
  record refinement. The affine response, common gain, and stable offset
  are explicit model restrictions; no actual experimental noise or RMS
  coverage is inferred from this idealized mean-response test.
- `StellarHydrostatics.lean` constructs a nonuniform Newtonian fluid sphere
  with `G=1`, radius one, and density `2-r^2`. Its actual enclosed mass is
  `(8*pi/3)*r^3-(4*pi/5)*r^5`; a positive polynomial pressure obeys the
  Newtonian hydrostatic equation and vanishes at the surface. Four audited
  public API uses establish interior mass growth, recover the density from
  the actual mass derivative, reject a second density for the same mass
  profile, and exclude constant enclosed mass. At radius one half, the
  computed mass, density, and mass slope are `37*pi/120`, `7/4`, and
  `7*pi/4`. The center has density two but zero mass slope; the polynomial
  extension beyond the declared star is not automatically physical matter.
  No degenerate EOS, relativistic solution, mass limit, or stability result
  is claimed.
- `RadioactiveDecay.lean` constructs an equal tagged mixture of actual
  exponential lifetime laws with rates 1 and 3. Both components are
  memoryless, but the mixture has no constant exponential rate. At time
  `log(2)`, survival is `5/16`; at twice that time it is `17/128`.
  Conditional future survival is `17/40`, not the original `5/16`.
  The slow component's share among survivors changes from `1/2` to `4/5`.
  Actual escape-event mass `23/128` differs from conditional escape
  probability `23/40`; the two conditional outcomes sum to one.
  A separate three-level normalized solution has amplitudes
  `(3/5)cos(2t)`, `-(3/5)i sin(2t)`, and `4/5`. Its actual coupled
  Schrodinger equations and norm are checked, while occupation of the
  first and third levels revives from `16/25` to `1`. The public lifetime
  API rejects its interpretation as a survival tail on any record space.
  Ten public API uses are audited. These are independent statistical and
  coherent-state controls, not isotope observations, nuclear tunneling
  models, or additional claims attributed to Gamow or Gurney-Condon.
- `StatMech.lean` independently tests the ordered-limit paradigm with
  `p(rate,time)=1-exp(-rate*time)`. The same population is normalized for
  nonnegative rate/time, starts at zero, and obeys `dp/dt=rate*(1-p)`.
  Long time then vanishing positive rate gives one; the reverse order gives
  zero. Three audited public API uses reject interchange, an incorrectly
  assigned ordered value, and a bottom time filter. At `time=1/rate`, the
  response remains `1-exp(-1)>0`, exposing the nonuniform relaxation time.
  This is an independently constructed rate-equation model, not either
  production paper's magnetic or regulator control.
- `StatMech.lean` also constructs an independent six-mode excitation gas with
  momenta `+/-2 e_i`, energy `log 3`, inverse temperature `1`, and current
  normalization `3`. Sixteen theorems derive occupation `1/2`, response
  weight `3/4`, weighted moment `18`, and actual isotropic current response
  `2`. An occupation-only coefficient `4/3` cannot be that derivative.
  Four audited public API uses exercise the new equilibrium-excitation
  component without paper imports or production countermodel witnesses.
  This checks units and statistics dependence, not microscopic helium.
- `StatMech.lean` also tests whole-history conditional prediction under its own
  three-coordinate variance-two Gaussian law. An actually independent third
  input retains its Gaussian conditional kernel given two earlier observations;
  every integrable future query predicts through the current coarse readout.
  A separately correlated history retains exact static coarse predictions but
  is not Markov: its past-known, current-independent residual has variance one.
  Six additional audited API uses exercise these implications and obstruction.
- `ControlledApproximation.lean` constructs leading, effective-range, and
  shape-corrected real phase functions on `[1/4,1/2]`. Computed uniform
  budgets `1/8` and `1/64` compose to `9/64`, not `1/8`.
  Six audited public-API uses check the composition, conditioned amplitude
  readout, actual unitary predictions, active-sector restriction, and
  pointwise positive-momentum error estimate. Negative tests reject an empty
  restricted sector and extrapolation to zero momentum. A parameterized
  family of constant inverse scattering lengths proves that unitarity and
  nonzero denominators do not give a momentum-independent amplification
  factor. Equal total S-wave cross sections also fail to determine the real
  phase function. These are independent conditional scattering tests, not
  fitted data, a derivation of omitted EFT terms, or a fixed finite-range
  model with nonanalytic `K(k)=k`.
- `CoarseGraining.lean` constructs a five-spin Ising star with only
  hidden-to-outer pair couplings, `beta = 1`, and `K = log(2)/2`.
  Exact elimination gives partition `81/2`, retained pair mean `1/9`, and
  four-spin mean `1/81`. The public canonical API constructs the actual
  normalized microscopic law, and the public projection API preserves every
  retained observable law and its integrable mean. The computed effective
  energy has four-spin coefficient `log(625/544)/8 > 0`; a Walsh-sum argument
  rules out every pairwise Gibbs model, with arbitrary fields, all pair
  couplings, and additive energy constant. Two positive-probability states
  with opposite hidden spins have the same retained state, obstructing
  reconstruction. A further magnetization reduction composes correctly;
  doubling its coordinate preserves the reexpressed law but changes the
  unreexpressed second moment from `16/3` to `64/3`. This is an independent
  finite test of the elimination/closure distinction in Kadanoff 1966
  pp. 264-265 and FNS 1977 pp. 736-737, not a thermodynamic-limit Ising model
  or a fluid solution. Controlled neglect of generated terms is not refuted.
- `ThermalNoise.lean` constructs three energy levels with canonical
  probabilities 4/7, 2/7, and 1/7. Two adjacent transitions have a common gap
  log(2), with Hermitian matrix elements 1+i, 1-i, and 2. Their actual ordered
  spectral weights are 16/7 and 8/7. The public API proves normalization,
  detailed balance, nonvacuity, and the quantum noise/relaxation relation.
  A second fixed observable on the same three-level Hamiltonian has exactly
  four nonzero matrix elements, at gaps +/-log(2) and +/-2log(2). Its computed
  weights are 8/7, 4/7, 36/7, and 9/7. Four additional public API uses test
  the common canonical state, both frequency signs, Hamiltonian time phases,
  and preservation of nonzero spectra under invariant subtraction.
  Its counting-measure resolution reconstructs both actual state-pair sums
  on every measurable energy band. Four further API uses check equality of
  countably additive complex spectral measures, nonzero-band FDT, actual
  nonvacuity, and a two-gap averaging failure: the positive-band noise is
  57/14, whereas using the first line's thermal factor outside the integral
  gives 15/4.
  A third observable, diag(0,1,2), uses the same canonical state and has
  nonzero mean 4/7. Its actual invariant weight and full canonical response
  are both 6/7, while its commutator spectrum vanishes. Six further API uses
  check the nonzero-gap canonical kernel, nonvacuous zero-gap response,
  its full-response fluctuation identity, invariant subtraction, and the
  impossibility of an ordinary integrable density for its spectral atom.
  The isolated value is 0 and the mean-subtracted isothermal value is 26/49,
  different from both 0 and the unsubtracted 6/7. These readouts are computed
  from the independently constructed state and operator, not assigned scalars.
  This is an independent finite spectral test of Callen-Welton 1951
  sections II-IV and Kubo 1957 sections 3-4, not a continuum golden-rule,
  bath approximation, spectral-transform, or observation derivation.
  A separate effective relaxation model tests Kubo's section-2 causal
  distinction with the kernel `(3/2)*exp(-lag/2)` and drive `exp(time)`.
  Its actual past integral is `exp(time)` and solves `2*m' + m = 3*F`.
  Two audited public paradigm-API uses establish a nonzero retarded response
  and exclude future dependence. An independently changed future drive
  differs on a whole interval but leaves the already computed initial mean
  unchanged. This is not a Hamiltonian realization, a Gibbs preparation,
  or a claim about undisturbed continuous observation.
  The same three-level Gibbs system also supplies actual matrix propagators
  with `hbar=3`, a trace-one density matrix, and an evolved observable.
  Three additional public API uses recover the initial observable, compose
  its actual evolution, and normalize the matrix density. The ordered matrix
  trace is independently calculated as
  `(16/7)*exp(i*log(2)*t/3) + (8/7)*exp(-i*log(2)*t/3)`;
  it has nonzero equal-time fluctuation `24/7`. This checks the link between
  spectral coefficients and actual operator products without importing
  Kubo's energy-basis adapter or any production countermodel.
- `FluidCorrelations.lean` constructs a normalized, centered two-point
  velocity ensemble in two dimensions, with velocities +/-(1,2) and wave
  vector (2,-1). Its covariance is computed from the ensemble, including the
  nonzero cross-correlation 2. The public API extracts the actual transverse
  contraction and rejects both a changed wave vector and a negative covariance.
  An independent three-dimensional radial profile L(r)=r^2, T(r)=2r^2 at r=3
  yields the actual derivative 6 through the same public contract. These are
  selected-operator tests motivated by Kolmogorov 1941 equation (12) and
  Forster, Nelson, and Stephen 1977 equation (3.5), not realizations of their
  turbulence, Navier-Stokes dynamics, or RG limits.
  Its separate `BoundaryLayerReuse` namespace tests the field operators
  extracted from Prandtl 1904 pp. 486-487 and Blasius 1908 pp. 4-5.
  The actual flow `u=exp(-t)*sin(10*y)`, `v=p=0`, `rho=1`,
  `k=1/100` satisfies both planar momentum equations and continuity,
  with a stationary no-slip wall. At `t=0, x=2, y=pi/20`, both the
  time derivative and retained viscous acceleration are `-1`.
  Selecting `P=s*x` leaves an actual reduced residual `s`; its
  `|s|` error budget does not assert the outer Euler condition.
  The zero-slope flow obeys the unsteady retained equation but not the
  steady equation. The public filter theorem sends the residual to zero
  as the outer calibration error vanishes, not as viscosity vanishes.
  A separate signed-curvature balance with `p=-y`, `u=1`, and
  `kappa=1` has pressure variation of first order in layer thickness,
  contradicting an unconditional planar second-order estimate. These
  are local analytic operator tests, not complete wall/far-field
  matching problems, a general curved-coordinate NS derivation, or
  solution-convergence results.
- `BrownianMotion.lean` constructs two actual Gaussian step processes using
  the public displacement-measure API. Every individual step has the same
  standard Gaussian law, and the first displacement observations agree.
  Independent first/second steps give mean-square displacement 2, whereas
  repeating the same centered step gives 4 and, for n steps, n squared.
  The second process is proved not to have independent increments.
  These are independent finite-step tests of the distinctions in Einstein
  1905 pp. 556-559 and Smoluchowski 1906 pp. 765-768, not Smoluchowski's
  fixed-angle model, a continuous Brownian process, or a heat-equation proof.
  A coordinate probe uses laboratory origins 3 and 7 with the same actual
  unit Gaussian displacement. Raw position second moments are 10 and 50,
  while subtracting each initial position gives identical observations and
  unit central dispersion through the public moment API. A zero initial
  displacement is not a common laboratory starting position.
  A finite-population probe gives equal empirical weight to two recorded
  particles while generating the records with independent unit Gaussians.
  The same observation API computes the recorded RMS. Its square has ensemble
  expectation one but is less than one quarter on a positive-probability
  rectangle, so a unit-prefactor inverse estimate exceeds four there.
  These are noiseless records, not exact ensemble measurements. The probe
  supplies no confidence level, sampling-error guarantee, or continuous
  Brownian construction. Its observational motivation is Einstein's original
  pp. 558-560.
  A further process has increments `(sqrt(j+1)-sqrt(j))*Z` for one shared
  standard Gaussian `Z`. Every prefix observation is Gaussian with variance
  equal to the step count and the diffusive mean square, yet its first two
  increments are correlated. The endpoint consumes the public observed-moment
  and independent-step cross-moment theorems. Matching all prefix marginals
  does not make this a Brownian process.
- `StatMech.lean` independently applies the probability-role layer to two
  noninteracting two-level systems at beta = 1 and energy gap log 3.
  It computes excitation probability 1/4, the actual reference integral,
  and the product-sample failure probability 1/16. The shared typicality
  API exhibits a selected state and transfers its property only with an
  explicit selection premise. A mixed sample passes the tolerance test
  without its frequency being the exact ensemble mean; the positive-weight
  double-excitation sample fails. No paper or production witness is imported.
- `StatMech.lean` derives the finite Gibbs-quench exponential-work identity,
  obtains the mean-work bound through the shared measure/Jensen API, and
  exhibits a three-state run below that bound with probability `1/5`.
  Source: [Jarzynski 1997](https://arxiv.org/abs/cond-mat/9610209v1),
  equations (2), (5), and (8). The instantaneous-switching specialization
  does not establish arbitrary reservoir dynamics or weak-coupling validity.
  The same client now independently constructs a two-state, three-event
  protocol at beta = 2 with energies A = (0, log(3)/2),
  M = (0, log(2)/2), and B = (log(2)/2, 0). Two identity-kernel quenches
  surround a genuine stochastic heat update with rows (3/4, 1/4) and
  (1/2, 1/2). Its exponential work average is 9/8, its final law is
  (11/16, 5/16), and its canonical reverse preparation is (1/3, 2/3).
  A low-work run has probability 1/8. A normalized reverse experiment
  prepared from the actual forward terminal law fails the canonical work
  ratio. The actual endpoint entropy retains its nonequilibrium correction.
  These tests also use [Crooks 1999](https://arxiv.org/abs/cond-mat/9901352v1),
  the canonical and entropy/work formulas and the finite driving window;
  they do not assume instantaneous equilibration or general momentum reversal.
  Memory tests use a decaying-plus-oscillating kernel and a changing history,
  with an actual finite-time error below `1/25`, past-only dependence, and
  noncommuting observation maps. A further three-coordinate Gaussian ensemble
  of variance `2 I` drives two mixed force channels with covariance
  `[[10,-4],[-4,4]]`. The client checks actual joint laws, time relabeling,
  repeated observations, and their Dirac collapse at a fixed initial state.
  Independent thermal inputs do not make the mixed outputs independent.
  State-sufficiency tests rotate two thermal coordinates while leaving
  a third unobserved. The retained pair is predictively closed and Markov
  without reconstructing that hidden coordinate; its scalar projection is
  not Markov. A separate three-time process `X0=0`, `X1=z0`, `X2=z0+z1`
  is Markov without deterministic closure. Its final innovation has actual
  Gaussian law `N(0,2)`, variance two, and independence from `X1`.
  Six further compiled public-API checks audit these conditional-prediction
  and closure boundaries, without claiming a continuous Brownian limit.
  These tests import only the public framework, not either paper or the
  production counterexample fixtures.
- `ClassicalDynamics.lean` uses the actual solution of `dx/dt = rate*x` to
  realize the finite-resolution inference in
  [Lorenz 1963](https://doi.org/10.1175/1520-0469%281963%29020%3C0130%3ADNF%3E2.0.CO%3B2),
  journal p. 133. Unique evolution, loss of point prediction, and absence of
  ontic branching are separately checked. This is not the Lorenz attractor
  or a proof of an atmospheric prediction horizon.

  Its `ModalReturn` extension independently constructs the frequency-two
  harmonic flow with energy `p^2/2+2*q^2`, initial state `(0,3)`, and a
  half-percent energy neighborhood. Eight theorems check the actual
  Hamiltonian equations, conserved energy `9/2`, state reversal at `pi/2`,
  and full return at `pi`. One additional audited public API use transfers
  exact full-state return to the energy observation. At the half period,
  energy return holds but phase-space return fails. This is a test of the
  observable/state distinction in FPU 1955 pp. 981 and 986, not a solution
  or validation log for the nonlinear FPU chain.

  Four further theorems rescale the same physical energy by seven. The
  half-percent neighborhood is unchanged, and a second audited public API
  use certifies full-period return in those units. The initial energy changes
  from `9/2` to `63/2`, so the same unconverted bound of ten no longer passes.
  This tests relative versus absolute assertions without importing any
  paper-specific calibration theorem or witness.

  The `QuadraticDirections` extension uses the independently constructed
  map `Q(x,y)=(3*x/4,3*y/4+x^2/32)`. Nine theorems establish genuine
  nonlinearity, actual iterates, unique evolution through the public dynamics
  interface, and exclusion of branching through a second audited API call.
  Positive vertical orbits remain nonzero at every finite step and have
  normalized direction `(0,1)`, while their vectors tend to zero. This tests
  the direction/vector distinction used by the FPU 1955 p. 987 analogy;
  it is neither the positive-matrix model nor a nonlinear FPU integrator.

  Its independent canonical-system extension uses the regular constraint
  `p=2` and actual polynomial generators `p-2` and `q(p-2)`. Actual
  coordinate derivatives establish local first-order constraint completeness
  for every weakly vanishing polynomial; the public API derives first-class
  closure and a nonzero commutator action. A quadratic primary addition
  preserves the entire infinitesimal action on the surface, yet differs off
  it and cannot be substituted into arbitrary further brackets. The selected
  Hamiltonian generates an actual translation that preserves every weak
  constraint while changing the canonical position readout. That readout is
  not asserted gauge invariant; no physical-state equivalence or inequivalence
  follows from its change. Sources: Dirac 1950
  pp. 130-136 and 141, and Anderson-Bergmann 1951 pp. 1021-1022. These are
  finite canonical realization tests, not a reconstruction of either entire
  theory, covariant field dynamics, global integrability, or physical gauge
  identification.
- `BellLocality.lean` reconstructs the finite hidden-state version of
  [Bell 1964](https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195),
  equations (1)-(3) and (12)-(15). It derives the three-setting inequality
  from a normalized setting-independent distribution and actual dichotomic
  responses. Three unit directions violate it under the specified singlet
  correlation law. Local support no-signalling remains a distinct result.
- `CosmicVariance.lean` derives the mean and variance of a full-sky harmonic
  power estimator from explicit Gaussian joint-moment inputs. It retains the
  full translated quadratic probability law separately, then derives
  distinct possible sky estimates and failure of exact ensemble recovery
  through the public actual-measure API. A concrete three-point distribution
  has the same Gaussian second and fourth moments but a different law.
  Source: [Knox 1995](https://arxiv.org/abs/astro-ph/9504054v1), manuscript
  pp. 5-8 and equation (4). The exact Gaussian moment calculation remains a
  mathematical input; partial-sky, beam-calibration, and foreground claims
  are not inferred.
- `GeodesicFocusing.lean` tests the local optical argument in
  [Penrose 1965](https://doi.org/10.1103/PhysRevLett.14.57), p. 59. Actual
  Minkowski null rays, neighboring-ray derivatives, and the transverse Gram
  area realize the shared finite-focusing contract. Distinct ingoing rays
  meet and continue smoothly beyond their caustic, while the outgoing family
  expands. This is not a future-trapped sphere and does not satisfy the
  global singularity theorem's premises. A short regular segment separately
  demonstrates why contraction and evolution need a sufficiently long
  continuation domain.
- `NuclearScattering.lean` reconstructs the pionless running C0 and C2
  contributions from [Kaplan-Savage-Wise 1998](https://arxiv.org/abs/nucl-th/9801034v2),
  printed equations (11)-(13). Their scale dependence cancels in both
  reduced amplitude terms. The leading amplitude is exactly unitary and
  its single derivative insertion satisfies the first-order optical theorem;
  the truncated sum has a nonzero quadratic unitarity defect. A separately
  resummed contact is exactly unitary but adds a checked higher-order
  remainder and can depend on the subtraction scale even when both retained
  terms are invariant. The explicit short-distance hierarchy is not an error estimate,
  and no pion-inclusive, three-body, or empirical validity claim is inferred.
  The same client independently tests the radial logic of
  [Bethe 1949](https://doi.org/10.1103/PhysRev.76.38), pp. 39-40, and
  [Blatt-Jackson 1949](https://doi.org/10.1103/PhysRev.76.18), pp. 26-27.
  In units hbar=1 and reduced mass=1/2, a square well of depth 2 and radius
  3*pi/4 has a nonzero regular interior matched in value and derivative to
  exp(-r) at energy -1. Both radial-equation pieces, the source-convention
  S zero obtained from the actual interior logarithmic derivative, and the
  exterior radial-weight integral are checked. This is not a complete
  self-adjoint spectral construction or an empirical deuteron model.
  Separate analytic on-shell data K(k)=-57/256+k^2/2+k^4 are unitary at
  real positive momentum and have a nonpole zero of S at k=-i/4. The
  binding residual is -1/256 and the inferred range error is -1/8.
  No global potential is reconstructed from these on-shell data.
  Its separate `LowEnergyExpansion` namespace uses the shared error/limit
  API with `F(k)=-7+3*k^2+5*k^4` and a reconstructed phase `F(k)+2*k^4`.
  Thirteen source theorems and nine audited API uses derive the unique
  coefficients, a positive prediction witness, composed quartic control,
  and distinct actual elastic amplitudes despite equal coefficients. The
  source residual at `k=1/2` is `5/16`; the amplitude error is controlled
  by `5*k^2` for positive momentum using the actual denominator bounds.
  A separate resonant comparison `F(k)=k^4` versus `F(k)=0` has phase
  error `1/16` at `k=1/2`, but amplitude error greater than `1/16` (its
  squared magnitude is `4/65`). This rejects unchanged tolerance transfer,
  not every possible fourth-order amplitude estimate. These are
  dimensionless on-shell diagnostics, not measured nuclear data or a
  fixed-potential reconstruction.
  `CoulombPhaseTransfer` separately uses Bethe (51)'s conversion from the
  dimensionless plotted function to the Coulomb-relative nuclear phase.
  Its actual exponential penetration factor gives the conversion scale
  D*C0^2. The public scattering API derives elastic unitarity and transfers
  a plot error epsilon to an amplitude bound epsilon/(D*C0^2*k^2).
  At D=1 and k=1/4, two independently constructed unitary amplitudes have
  squared distance 8 despite plot difference at most 1/4, for any shared
  additive Coulomb correction. Three additional audited public-API uses
  test this distinction. The source correction is an input that cancels at
  the same energy; neither the total charged cross section nor a fixed
  nuclear potential is reconstructed.
  `NeutralParameterComparison` propagates independent inverse-length and
  effective-range errors through the public amplitude bound. At unit momentum
  and zero effective range, opposite unit inverse lengths give different
  unitary amplitudes but identical `2*pi` S-wave cross sections. Three
  source theorems and three audited public-API calls test this distinction;
  the two-parameter response is an on-shell diagnostic, not an exact
  fixed-potential model or a measured fit.
  `CrossSectionRecords` extends the diagnostic to every momentum in the
  dimensionless band `0 < k <= 1`, composing scattering and philosophy
  measurement APIs. For nonzero inverse length alpha and zero effective
  range, the ideal cross-section curve is `4*pi/(alpha^2+k^2)`: it fixes
  alpha squared, but cannot distinguish alpha from minus alpha. The
  magnitude-two example has an inhabited record fiber, fixes the magnitude,
  and rejects any uniquely determined signed value. An independently
  supplied complex amplitude at unit momentum gives a calibrated signed
  decoder. This richer access refines rate-only access, not conversely.
  Thirteen source theorems and seven audited API calls exercise these
  statements without new production definitions. A continuum of ideal
  readouts is not an experimental procedure; no spin mixture, finite-range
  fit, bound state, potential reconstruction, or phase retrieval from
  intensities is inferred.

- `CondensedMatter/DensityVariational.lean`, reexported by `CondensedMatter.lean`,
  tests the density-minimum API with its own
  three-site complete-graph kinetic Hamiltonian. It proves that
  `T_s(rho)=3-(sum_i sqrt(rho_i))^2` is the constrained-search minimum over
  normalized complex waves with the specified density. The uniform density
  `(1/3,1/3,1/3)` has minimum zero; changing one relative phase leaves that
  density unchanged but gives kinetic energy `8/3`. Five audited public API
  uses establish the selected route, its nonvacuous minimum, and bounds on
  admissible candidate densities, together with a parametric primitive read-back.
  An unnormalized density can have a lower
  value of the totalized formula without contradicting that scoped minimum.
  This finite noninteracting construction tests the reference-selection
  distinction in Kohn-Sham 1965 pp. A1133-A1134; it is not a continuum
  Coulomb solution, an interacting functional, or an LDA accuracy result.
  A normalized boundary density `(1,0,0)` has no eigenstate for any finite
  local scalar potential on the same connected hopping graph, whereas the
  uniform density has an explicit zero-potential eigenstate. This separates
  state representation from potential representation without claiming a
  counterexample for strictly positive continuum densities.

- `CondensedMatter.lean` independently tests the thermal ensemble distinction
  in Kohn-Sham 1965 (3.3), (3.9), and (3.10)-(3.12). Three modes of energy
  `log 2` at `beta=1, mu=0` give eight grand configurations with `Z=27/8`,
  mean number `1`, and number variance `2/3`. The fixed-one-particle sector
  has three configurations, the same site densities `(1/3,1/3,1/3)`, and zero
  number variance. Actual entropies are `3 log 3 - 2 log 2` and `log 3`;
  conditioning on the grand event `N=1`, of probability `4/9`, recovers the
  canonical probabilities. Seven audited public API uses cover nonvacuous
  normalization, actual measure expectations, and log-weight entropy. This
  is an independent finite statistical test, not a continuum material,
  density-functional representability proof, or Sommerfeld calculation.

- `CondensedMatter.lean` reconstructs the two honeycomb corner masses and
  their actual continuum dispersions from
  [Haldane 1988](https://doi.org/10.1103/PhysRevLett.61.2015), pp. 2016-2017.
  Opposite chiralities have identical cone spectra but opposite signed
  density slopes and Hall responses; a gapped trivial case has zero index.
  The source mass-sign law is connected to the density law before applying
  the public Streda API. A nonlinear current has quantized zero-field slope
  but a different finite-field ratio. A separate
  [TKNN 1982](https://doi.org/10.1103/PhysRevLett.49.405) equations-(9)/(11)
  example distinguishes the within-level gap label from the total index
  after lower levels are filled. These are conditional source-logic tests,
  not a global Bloch diagonalization, finite-field material model, or a
  proof of gap preservation along an interpolation.
  Its spectral probe also constructs `H = diag(0, 2)` with Pauli-x and
  Pauli-y operators, verifies an actual complete eigenbasis and positive
  occupied/empty gap, and computes the Kubo sum. In units `e = hbar = A = 1`,
  the local response is `-1/2`, not an integer multiple of `1/(2 pi)`.
  Exchanging the operators reverses the response without changing the gap;
  rephasing eigenvectors preserves it. An actual torus-average check protects
  NTW's reversed-bracket normalization. The local Hamiltonian probe is not
  periodic in its parameters and supplies no Chern-bundle hypothesis.
  Its `MajoranaWire` namespace independently constructs two canonical
  fermions on a four-dimensional Fock space using `a_0 = a tensor I`
  and `a_1 = Z tensor a`. The actual two-site pairing Hamiltonian has
  two uncoupled end Majoranas; adding end coupling `t = 3/5` preserves
  parity while making both end commutators nonzero. Two orthogonal,
  nonzero parity kets have computed energies `-23/10` and `-17/10`.
  The shared API derives nonempty parity blocks and their selection rule.
  Actual hopping preserves total parity but changes first-orbital parity;
  superconducting pairing preserves total parity but not electron number.
  A complex spin combination with weights `(3/5, 4i/5)` has unit square
  only with conjugate creation coefficients. An imaginary rephasing is
  not literally self-adjoint, although the self-adjoint representative is
  recovered by the inverse phase. Ten audited public-API uses test the
  source distinctions in Kitaev's equations (1)-(3) and end Hamiltonian,
  Fu-Kane's equation (5), and Oreg-Refael-von Oppen's equation (6) and
  printed second-crossing phase. These are finite operator tests, not a
  thermodynamic bulk classification, continuum interface solution, or
  material realization.
- `AMOSpectroscopy.lean` independently specializes
  [Ramsey 1950](https://doi.org/10.1103/PhysRev.78.695), pp. 695-698,
  equations (4)-(6), (12), (14), and (19). Actual resonant pulse dynamics
  and a drive-free phase give constructive or destructive recombination,
  although the free interval alone preserves both level populations.
  The original continuous weight `2 v^3 exp(-v^2)` has proved integral one.
  Every positive-speed molecule remains normalized, but the beam's exact-
  resonance probability is strictly between zero and one even when the
  selected-speed molecule has probability one. The pulse strength is chosen
  for that selected speed, not optimized for the beam. Separate independent-
  trial tests reject averaging amplitudes of global-phase-equivalent states
  and replacing a single molecule's large phase by a dephased probability.
  No linewidth calculation, far-detuned error estimate, or exact linearly
  oscillating laboratory solution is inferred.
  `PhysicalPulseScale` independently varies the actual coupling and speed
  scale together. Shared coherent-evolution APIs give equal pulse areas and
  resonant probabilities, but off-resonance probabilities zero and one-half;
  the free-transit time cannot be recovered from the area alone. Three public
  proof uses also check the coupling-dependent Schrodinger generator and
  positive transit time of the normalized two-pulse evolution.
  `ConventionalSinglePulse` uses cyclic coupling 3 and cyclic detuning 4,
  hence generalized angular frequency `10*pi`. Shared Schrodinger and
  coherent-transition APIs yield probability `9/25` after duration `1/10`.
  A second identical pulse with zero intervening relative phase gives zero,
  so the conventional region cannot be replaced by the separated-field
  two-pulse formula. This is an effective two-level example, not an exact
  solution of a laboratory linearly oscillating field.
- `MeasurementRecords.WeakLineIntensity` tests the intensity qualification in
  Ramsey 1950 p. 698 using an independent bounded additive-error readout model.
  A line with response 1/16 and detector error at most 1/16 can give the same
  record as no line at incident intensity one. The shared record-ambiguity
  theorem rejects value identification; at intensity four a calibrated
  threshold decoder determines line presence. This is not a noise-law model
  or a quantitative fit to the historical apparatus.
- `MeasurementRecords.TailOnlyLineWidth` independently tests Figure 2's
  interpolation limitation. Its continuous, symmetric probability profiles
  have actual full widths one and two but give identical outer-probe records.
  Shared record-access logic rejects identification of the width from that
  probe. A calibrated inner probe determines the width throughout the
  admissible interval from one to two. These are diagnostic completed curves,
  not fits to Ramsey's calculated or observed response.
- `QuantumInformation.lean` tests the coherent recovery argument in
  [Calderbank-Shor 1996](https://arxiv.org/abs/quant-ph/9512032v2), section IV,
  and [Steane 1996](https://arxiv.org/abs/quant-ph/9601029v3), Theorem 6.
  Its independent three-qubit code has states
  `(|000> + |110>)/sqrt(2)` and `(|011> + |101>)/sqrt(2)` and corrects
  noise on the known first-qubit support. Actual complex recovery matrices
  are lifted from kernel-checked rational identities; both are isometries.
  The public component theorem handles arbitrary environment responses
  subject to norm-preserving local coupling, without imposing orthogonality
  or individual normalization on the error branches. A concrete dephasing
  dilation records the first qubit in an orthogonal environment basis.
  First-basis correction leaves a normalized state with missing codeword
  coherence; the second stage restores the original density. A normalized
  input with relative complex phase has a common normalized residual
  environment, and the same recovery preserves reference-indexed
  coherences. This is not either source's seven-qubit code, a decoder for
  an unknown error location, or a noisy fault-tolerance result.

- `PlasmaPhysics.lean` uses the actual Vlasov, Fourier-mode, and Poisson API
  motivated by [Landau 1946](http://homepage.physics.uiowa.edu/~ghowes/teach/phys225/readings/Landau46.pdf),
  pp. 25-29, and [Bernstein-Greene-Kruskal 1957](https://www.osti.gov/servlets/purl/4343243),
  original report equations (1)-(4). Its two equal, oppositely charged
  populations have positive density
  `exp(-pi*v^2) * (1 + cos(2*pi*(x-v*t))/2)` and zero electric field.
  Actual derivatives, velocity integrability, and charge cancellation prove
  nonlinear Vlasov-Poisson self-consistency. The number density is
  `1 + exp(-pi*t^2)*cos(2*pi*x)/2`, initially `3/2` at `x=0` and tending
  to one. Fourier velocity moduli stay positive, and time reversal recovers
  the initial amplitude. The same zero-field single-species mode solves
  linear kinetics but fails fixed-ion Poisson closure. This is a spatially
  periodic infinite plasma, not a finite-total-mass system, Landau's
  self-consistent field-damping solution, a BGK trapped wave, or a proof of
  entropy production or collisional equilibration.

- `Supersymmetry.lean` constructs independent two-, three-, and four-state
  complex Hilbert-space models. Actual matrices give a normalized vacuum,
  a positive-energy even/odd pair, and the library's involutive pairing map.
  Shifting the energy origin changes the vacuum expectation without
  changing charge annihilation. A nonzero even-observable expectation or
  excited-state anticommutator expectation does not establish vacuum
  breaking. The even observable is not identified with a relativistic
  scalar field. Computed finite supertraces distinguish the unnormalized
  index from thermal mean parity. Two zero-index systems have respectively
  no invariant state with attained ground energy nine, and two normalized
  opposite-parity vacua. Thirteen additional differential tests construct
  `hbar=2`, a frequency-three Gaussian, and wells at -2 and 2. Actual
  derivatives, square integrability, and nondecaying half-lines determine
  their normalizable complex kernels. The 40 source theorems include
  twenty-two audited public-API dependency pairs. Neither the finite models
  nor the differential diagnostics construct Yang-Mills dynamics, an
  unbounded self-adjoint realization, or infinite-volume physics.

The independent `StatMech.FiniteWorkSamplingReuse` quench computes canonical
weights `2/5, 2/5, 1/5` and exponential work weights `1/2, 1, 2`. The actual
ensemble mean is one. A one-trial relative-error test has failure mass `1/5`;
the public typicality bridge transfers the logarithmic readout interval only
to a selected accurate trial. A five-trial dataset with multiplicities
`2,2,1` returns the exact free-energy difference without making every trial
correct. These 11 source theorems add two audited public API uses, import no
paper or production diagnostic, and do not assert that the log estimator is
unbiased.

`ControlledApproximation.ArgumentScopeReuse` supplies independent mechanics
controls for the shared argument-scope API. Mass two and recorded force six
admit acceleration three with zero bias, or zero acceleration with bias six.
Both explanations satisfy the unresolved bound six; the tighter bound one
retains a nonempty class and establishes positive acceleration. Four audited
public uses derive non-entailment of either uniform conclusion, distinct
retained cases, a case outside the sufficient argument's scope, and calibrated
identification. Further checks reject calling an empty class or a known
accelerating singleton inconclusive. No paper or production diagnostic is
imported, and argument applicability is not identified with theory validity.

`MeasurementRecords.IntervalConstraints` exercises all six shared
record-constraint deductions with its own biased thermometers. The 300-degree
record constrains actual temperature to `[299, 301]` and hence to positive
values without determining the exact temperature. Finer calibration-reference
access preserves the interval and establishes an equality constraint.
An impossible negative record cannot constrain even a true property, and an
admissible configuration with a different record cannot inherit the interval.
The eleven new theorems add six audited public API uses without paper imports.

`MeasurementRecords.EstimateAssignment` connects the same concrete thermometer
to the public operational-value interface. A performed 300 K record with a
bounded 1 K bias is a represented estimate while the physical value is 299 K.
The audited shared establishment projection rules out exact physical equality
to 300 K. This test imports neither paper adapters nor production witnesses.

`MeasurementRecords.MomentStandards` independently models two moments and a
common field-standard scale. The same readings `(15, 6)` identify the ratio
but admit physical moments `(5, 2)` or `(10, 4)` under different calibrations.
The public record API rejects absolute identification until the scale is
also recorded; three audited uses exercise these distinct inferences.

`Audit.lean` checks every elaborated consumer declaration, rejects
nonfoundational proof axioms and production countermodel shortcuts, and
requires the main arguments to depend on named public API theorems. These
are release/reuse tests, not additional certified paper editions.
