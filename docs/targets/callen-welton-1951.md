# Callen-Welton 1951 Formalization Target

## Primary Source

H. B. Callen and T. A. Welton, *Irreversibility and Generalized Noise*,
Physical Review 83 (1951), 34-40.

The archived original publisher PDF is:

`references/paradigm/statistical-mechanics/callen-welton-1951/callen-welton-1951.pdf`

## Required Formal Content

`PhysicsLogic/Papers/CallenWelton1951.lean` must distinguish:

1. equilibrium thermodynamic parameters and their spontaneous fluctuations;
2. generalized forces from extensive variables;
3. a small periodic perturbation, its conjugate response, and a densely
   distributed equilibrium spectrum;
4. the perturbative transition calculation yielding power dissipation
   quadratic in perturbation amplitude;
5. impedance and its real dissipative part from the perturbative calculation;
6. the zero-applied-force equilibrium fluctuation calculation;
7. Boltzmann weighting and the relation between upward and downward
   transitions;
8. the exact generalized quantum noise-dissipation relation;
9. the high-temperature reduction to Nyquist's classical electrical law;
10. the zero-point contribution from the thermal oscillator factor;
11. equations (4.8)-(4.11) as value-level propositions: the positive-frequency
    `2/pi` resistance-times-oscillator-energy integral, the explicit
    `hbar*omega/2 + hbar*omega/(exp(hbar*omega/(k*T))-1)` oscillator factor,
    the frequency-qualified approximation to `k*T`, and the conditional
    classical integral;
12. the Brownian-motion specialization from viscous drag to fluctuating
    force, with the high-frequency qualification;
13. the electric-dipole radiation specialization from radiation resistance to
    vacuum electric-field fluctuations and the Planck law;
14. the acoustic-radiation specialization from impedance to gas-pressure
    fluctuations;
15. the factor-of-two distinction between wall and volume pressure
    fluctuations;
16. the concluding two-system interpretation: an initially isolated simple
    source with internal energy, periodic motion, and coherence supplies a
    periodic force to the dense-spectrum dissipative system; after coupling,
    equilibrium fluctuations act back on the source, destroy periodic motion
    and coherence, transfer energy, and randomize the remainder to
    equilibrium;
17. the interpretation of dissipation as the macroscopic manifestation of
    fluctuation-induced loss of source coherence;
18. the paper's proposal for a future general theory of irreversible
    processes from a theory already completed in the paper.
19. normalized canonical weights and actual Hermitian transition products,
    with a common energy gap almost everywhere and explicit convergence;
    the selected detailed-balance ratio and distinct fluctuation/dissipation
    sums must be derived, not separately supplied as numerical labels;
20. the separate (4.6)-(4.7) matrix-element prefactors and their checked
    elimination, without assuming the quantum noise equality in that input;
21. the full positive-frequency transition sum from Kubo's symmetrized
    half-sum, with a normalized finite spectral control and no assertion that
    this control realizes the source's dense-spectrum golden-rule regime.
22. actual complex force/velocity phasors, the physical time-period average,
    and the peak-amplitude factor 1/2; reactance is not dissipative resistance;
23. absorption minus emission energy transfer from the same canonical weights,
    with a nonzero probe required when extracting the resistance coefficient;
24. the actual Heisenberg derivative and commutator velocity matrix, its zero
    diagonal, squared-gap spectral factor, and the separate positive-hbar
    energy-gap-to-frequency integration Jacobian;
25. real-valued noise and resistance, complex impedance, and a genuine frequency
    measure whose pushforward is positive-frequency Lebesgue measure;
26. a pointwise quantum theorem derived from the separate response and velocity
    fluctuation readouts, with no final noise equality supplied as its premise;
27. additional finite-integral conclusions with retained physical domain,
    positive-frequency scope, and actual integrability of noise, R*E, and R;
28. a conservative quantitative classical comparison: |E-kT| <= hbar*omega/2
    and a relative error bound when hbar*omega <= 2*epsilon*kT; the integrated
    bound requires this condition almost everywhere on the nonzero response
    band, not just at one selected frequency;
29. exact quantum validity without an unconditional classical-regime premise,
    and explicit counterexamples separating finite bins from continuum
    reference measures and pointwise relations from finite total variance.

## Shared Framework Test

Callen-Welton 1951 and Nyquist 1928 must independently realize the same narrow
equilibrium noise-dissipation inference. Callen-Welton may generalize the
force, response, and quantum equilibrium factor, but the shared component
must not define quantum perturbation theory, a Kubo response function,
Green functions, susceptibilities, Brownian motion, radiation, or acoustics.

The Callen-Welton adapter must recover the classical electrical relation
without identifying its quantum calculation with Nyquist's transmission-line
derivation.

## Acceptance Criteria

- Dissipation, equilibrium fluctuation, generalized-relation, Brownian,
  vacuum-radiation, acoustic, and scope claims remain distinct routes.
- Every dependent route recovers its inherited dissipation, fluctuation, or
  generalized-relation premise through the checked `ClaimsHold` map for its
  declared step rather than accepting the established result again as a fresh
  theorem hypothesis; predecessor certificates establish availability only.
- `all_routes_are_semantically_realizable` rebuilds all seven route
  certificates from raw dissipation, equilibrium, generalized-relation,
  application, and interpretation inputs rather than assuming completed route
  certificates at the exhaustive boundary.
- Spectral reconstruction, dense-spectrum/golden-rule power correspondence,
  measured readout identifications, and application calculations remain explicit
  hypotheses. The cycle average, commutator velocity, canonical comparison,
  finite integration, and quantitative error deductions are checked.
- The selected generalized force is tied to a typed extensive thermodynamic
  coordinate by a separate paper-local conjugacy proposition; a bare
  `generalizedForceFor` label does not supply that relation.
- Implication-shaped perturbative, fluctuation, generalized-relation,
  Brownian, radiation, acoustic, and interpretation calculations are
  independent paper hypotheses; source-map result steps apply them to the
  exact local setups and certified predecessor outputs they require.
- Equilibrium-fluctuation, Brownian, vacuum-radiation, acoustic, and
  source-coupling setup claims retain only their local physical inputs.
  Coverage reconstructs the full paper-local setup by combining those inputs
  with certified dissipation or generalized-relation outputs.
- The generalized relation is an equality of represented values and retains a
  selected `GeneralizedNyquistFormulaReadout` tied to the same frequency,
  temperature, dissipation, noise, mean-square force, and positive-frequency
  integral used by the route.
- `SourceFormulaAt` keeps equations (4.8)-(4.11) as propositions rather than
  replacing them with a named quantum-noise function: the exponential
  oscillator factor, `2/pi` integral, pointwise positive-frequency spectrum,
  high-temperature or low-frequency predicate, approximation, and conditional
  classical integral are all present.
- `generalized_relation_retains_printed_equations_four_eight_through_four_eleven`
  projects the printed formula package from the established relation;
  `named_generalized_relation_does_not_supply_printed_nyquist_formula` blocks
  a name-only replacement.
- `relation_route_exposes_selected_nyquist_formula_package` makes that
  package a distinct source-map output only after `relationResult` has
  been established; it is not a premise-free replacement for the spectral
  comparison.
- `dissipation_setup_retains_extensive_coordinate_and_conjugate_force`
  projects the thermodynamic coordinate setup from the perturbative route;
  `established_dissipation_retains_extensive_coordinate_and_conjugate_force`
  shows that the checked dissipation result still carries it, while
  `generalized_force_label_does_not_supply_extensive_conjugacy` blocks the
  name-only collapse.
- The established perturbative-dissipation, equilibrium-fluctuation, and
  generalized-relation packages directly construct the shared established
  result rather than obtaining it merely from generic route applicability.
- A named proof-free calculation model retains the selected generalized
  system, regime, temperature, force, frequency sector,
  dissipation/noise/prediction maps, zero-force equilibrium and
  spontaneous-fluctuation semantics, physical readouts, and all three
  calculation predicates and the positive-frequency mean-square force-spectrum
  convention. A definitional certificate retains all nineteen shared
  components.
- The established shared result directly retains the exact dissipation and
  fluctuation readouts, positive-frequency mean-square convention, and
  generalized sector-wide relation. The interpretation bridges remain
  reconstructible route contracts.
- `callen_welton_route_exhibits_nonvacuous_shared_noise_dissipation` exposes
  an inhabited setup and sector-wide generalized-force relation from the
  established perturbative, fluctuation, and spectral-comparison calculations.
- `callen_welton_source_inputs_realize_structural_noise_dissipation_explanation`
  reconstructs the packaged generalized relation from the perturbative
  dissipation setup and calculation, zero-force equilibrium fluctuation stage,
  and common-spectral-sum calculation before entering the applicable shared
  route. No established or nonvacuous shared endpoint is a premise.
- All nineteen retained components are covered both by exact-model
  observability and direct route-activity theorems.
- The perturbative setup places the selected driving frequency in the declared
  spectral sector, and the established result exposes that witness.
- The established result realizes all ten shared claims, and a grounded
  Callen-Welton theorem transfers that complete family to both the generalized
  quantum-noise theory and selected equilibrium system.
- The spectral calculation, generalized quantum-noise theory, and represented
  equilibrium system are distinct Lean objects. Grounding uses only the
  perturbative setup, equilibrium, linear-dissipative status, absence of
  applied force, generalized force, and spontaneous-noise representation; it
  delegates to the generic setup-only constructor and does not assume the
  established perturbative package, generalized relation, or shared result.
- High-temperature and high-frequency qualifications are explicit.
- `GeneralizedRelationCalculation` supplies readout and representation inputs,
  not `SelectedGeneralizedNyquistFormulaPackageAt` or finished quantum/classical
  equalities. The main theorem derives that package from both predecessors.
- The pointwise theorem has no integral-convergence premise; the finite formula
  package must not reinterpret the radiation application's divergent zero-point
  contribution as a finite mean square.
- The epsilon criterion is sufficient, not necessary or optimal. Small epsilon
  expresses a requested small relative error; the bound is a formal refinement
  of the source's approximate sign, not a numerical estimate attributed to the
  authors. The classical reference and quantum observation remain distinct.
- Independent fidelity replaces assigned-value classical controls with actual
  oscillator and integral calculations, and checks zero drive, reactance, peak
  versus RMS conventions, nonclassical quantum validity, finite-bin measure,
  selected-band insufficiency, and divergent-continuum boundaries.
- The framework-only three-level consumer uses its independently constructed
  Gibbs state and two matrix-element transitions, hbar=2, and a complex impedance
  to recover the source force-noise normalization. It imports neither paper
  modules nor production countermodel witnesses.
- The zero-point contribution is not attributed to Nyquist 1928.
- The conclusion retains a separate source-system index rather than reusing
  the Brownian application system, and its dissipative partner is the same
  dense-spectrum generalized system established by the central relation.
- The source's initial isolation, internal energy, simple periodic motion,
  coherence, supplied periodic force, later coupling, fluctuation
  backreaction, loss of motion and coherence, energy transfer, and final
  randomization are proposition-valued premises or conclusions, not prose.
- The proposed broader theory of irreversible processes remains future work.
- The final two-system conclusion retains interpretive-inference status rather
  than being promoted to a completed general theory.
- The two reduced countermodels retain source-shaped values: the generalized
  Nyquist witness keeps positive frequency, temperature, reduced Planck and
  Boltzmann constants, and nonnegative dissipation while falsifying the
  oscillator formula; the thermodynamic-force witness keeps a selected force,
  an explicit extensive-coordinate count, variation, and work increment.
  No constant proposition or `ThermodynamicForceDescription` truth table
  supplies either boundary.
- Twenty-seven additional source-valued countermodels independently
  distinguish detailed balance, dissipative differences, fluctuation sums,
  zero-point and Planck terms, the classical approximation, Brownian noise,
  dipole radiation, acoustic wall physics, and two-system coherence scope.
- Every source-map route has exhaustive semantic coverage.
- All source, policy, build, formal-logic, and axiom audits pass.

## Source-Valued Detailed Balance, Applications, And Coherence

An independently inhabited instance of the complete equations
(4.8)-(4.11) uses `hbar=k=T=1`, `omega=log(2)`, resistance `pi`, and a
one-bin positive-frequency integral. The Boltzmann transition ratio is
`1/2`; downward and upward weights `2` and `1` give the dissipative
difference `C_-=1`, the equilibrium fluctuation sum `C_+=3`, and ratio
`C_+/C_-=3`. The zero-point contribution is `log(2)/2`, the distinct
Planck occupation contribution is `log(2)`, and their oscillator energy
is `3log(2)/2`. The represented quantum force spectrum is `3log(2)`,
whereas its classical prediction is `2`. The classical regime is actually
inhabited because `log(2)<1`, while the quantified approximation
`|3log(2)/2-1|<=1/2` is never asserted to be exact equality.

Viscous friction `eta=3` gives distinct low- and high-frequency Brownian
spectra `9log(2)/pi` and `10log(2)/pi`, together with classical white
prediction `6/pi`. An electric dipole with `e=2`, `c=2`, and `omega=2`
has radiation resistance `4/3`; field-component variance `4pi` produces
isotropic energy density `3=1+2`, retaining separate zero-point and Planck
contributions. For `rho=2`, `c=2`, `omega=2`, and oscillator energy `3`,
the acoustic volume pressure variance is `3/(2pi^2)` and its rigid-wall
value is `3/pi^2`. The wall has a zero velocity node while the bulk
velocity remains `1`; `C_p=4`, `C_v=1`, and `kappa_T=1/2` reproduce
the independent adiabatic sound relation `c^2=4`.

The source and dissipative systems have distinct identifiers `1` and `2`.
Initial coupling `0` becomes `1`, periodic amplitude `3` and coherence `1`
both vanish, and the source energy obeys `10=2+8`. Exactly zero completed
general theories and one proposed future theory preserve the paper's open
scope. All selected numerical values are reconstructed physical instances,
not numbers claimed to appear in the source. This source-equation phase
supplied **thirty-four physically inhabited Callen-Welton noise boundaries**.
The later spectral and response refinements bring the current independent
certificate to forty-five boundaries, including the controls listed above.
