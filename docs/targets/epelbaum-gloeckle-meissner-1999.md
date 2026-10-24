# Epelbaum-Gloeckle-Meissner 1999

## Primary Source

- E. Epelbaum, W. Gloeckle, and U.-G. Meissner, *Nuclear forces from
  chiral Lagrangians using the method of unitary transformation II:
  The two-nucleon system*, arXiv:nucl-th/9910064v1 (1999).
- `references/paradigm/nuclear/epelbaum-gloeckle-meissner-1999/`
  contains the original PDF, author source, figures, provenance, and
  checksums.

## Target

Parse the paper's seven main logical routes:

1. import the Part-I chiral potential and establish its finite-order,
   renormalized NNLO content;
2. apply sharp and exponential regulators within declared cutoff and
   low-energy scope;
3. iterate the regulated potential in the Lippmann-Schwinger equation to
   obtain scattering and bound-state dynamics;
4. calibrate the actual nine contact parameters: two coefficients in each of
   two S waves, one in each of four P waves, and one shared S-D mixing
   coefficient; retain the NLO/NNLO fit windows, sharp/exponential cutoffs,
   and published NNLO coefficient row;
5. calculate an unfitted three-D-one phase shift as a post-calibration
   prediction;
6. calculate deuteron observables while retaining the non-fitted binding
   energy, nonobservable D-state probability, and out-of-regime deep-state
   qualifications;
7. retain the explicit-Delta analysis as incomplete and its quantitative
   conclusion as open.

## Logical Cautions

- Importing the Part-I potential does not perform the Part-II renormalization,
  regulator, fit, scattering, or bound-state calculations.
- Perturbative construction of the potential does not make the full
  two-nucleon dynamics perturbative. The paper obtains the dynamics only
  after all-orders iteration.
- A fit to selected low partial waves is not a calculation of an excluded
  target. The three-D-one result requires a separate partial-wave
  calculation.
- A bare count of nine parameters does not specify the source's `4 + 4 + 1`
  S/P/mixing decomposition or projected contact potentials. The common S-D
  coefficient multiplies `p'^2` and `p^2` in opposite directions; equal
  coefficients do not imply equal transition values.
- NLO calibration below 50 MeV and NNLO calibration below 100 MeV differ.
  The source's sharp and exponential cutoffs also differ and cannot be
  identified by the single word "regulator."
- Renormalization, regulator, iteration, fit, prediction, deuteron, and Delta
  calculations are implication-valued source contracts. They are supplied
  independently; only the route's application steps may use selected setups
  and local classifications to obtain results.
- Agreement of one unfitted prediction does not establish regulator or
  cutoff independence.
- Deep bound states attributed to short-distance behavior outside the EFT
  regime do not by themselves spoil the selected low-energy observables.
- Order-by-order improvement does not establish that the truncated EFT is an
  exact underlying theory.
- NNLO binding energy is closer to experiment but not exact, whereas the
  quadrupole prediction worsens from NLO to NNLO. Reported `P_D` values are
  model-dependent and have no experimental source-table entry.
- The explicit-Delta comparison omits required terms and cannot be promoted
  to a completed quantitative conclusion.
- The proposed repair by higher-order contacts is an expectation, not a
  result derived in the paper.

## Lean Semantics

`PhysicsLogic/Papers/EpelbaumGloeckleMeissner1999.lean` defines paper-local
orders, regimes, potential contributions, potentials, regulators, partial
waves, calibration procedures, targets, theory roles, physical systems, and
proposition-valued physical relations. Numerical integrations, fits, and
equation solutions are explicit theorem hypotheses whose exact outputs are
consumed by checked deductions.

### Value-Level Nine-Contact Calibration

The original author TeX writes the contact operator as

```text
V_contact = C_S + C_T sigma_1 . sigma_2 + V^(2)(C_1,...,C_7),
```

then projects its nine independent coefficients into

```text
V(^1S_0) = Ctilde(^1S_0) + C(^1S_0) (p^2 + p'^2)
V(^3S_1) = Ctilde(^3S_1) + C(^3S_1) (p^2 + p'^2)
V(P)     = C(P) p p'       for four separate P-wave channels
V(D<-S)  = C_SD p'^2
V(S<-D)  = C_SD p^2.
```

Lean separately records two S-wave channels times two coefficients, four
P-wave channels times one, and one mixing channel times one, then proves
`2*2 + 4*1 + 1*1 = 9`. The unstarred NNLO table row is retained exactly:

```text
(-4.249, 11.945, -6.508, 11.293,
 -2.045, -7.061, -2.832, -8.056, -3.424).
```

Leading coefficients have the source's displayed `10^4 GeV^-2` units;
two-derivative coefficients have `10^4 GeV^-4` units. The same selected
readout retains NLO/NNLO laboratory-energy fit limits of `50/100 MeV`, sharp
cutoffs `500/875 MeV`, and exponential cutoffs `600/1050 MeV`.
`ProjectedContactFormulaReadoutRepresentsSelectedPhysicsAt` links every
coefficient, projected potential, mixing direction, parameter count, fit
window, and cutoff to the exact paper-local framework data. The existing
`nineContactsFixed` source atom now includes this complete formula package.

### Published Deuteron Data And Observable Status

`DeuteronObservableTableReadout` retains the NLO, NNLO, and experimental
columns of the original exponential-regulator deuteron table:

```text
                         NLO       NNLO      experiment
E_d [MeV]               -2.1650   -2.2238   -2.224575
Q_d [fm^2]               0.266     0.262     0.2859
eta                      0.0248    0.0245    0.0256
r_d [fm]                 1.975     1.967     1.9671
A_S [fm^(-1/2)]          0.866     0.884     0.8846
P_D [%]                  3.62      6.11      no observable entry.
```

The source reports two spurious NNLO states at `47.1 GeV` and `2.5 GeV`,
both above the selected `1.05 GeV` exponential cutoff, while the low-energy
discussion stops below `350 MeV`. Lean proves both inequalities and checks
that NNLO binding improves without becoming exact. It also proves directly
from the source numbers that binding improvement does not imply quadrupole
improvement and that a published `P_D` is not an experimental measurement.
The deuteron result retains this complete selected table without turning the
unfitted binding energy into a calibration datum.

### Value-Level Regulator and Lippmann-Schwinger Boundary

The regulator and iteration routes no longer stop at named predicates such as
"regulated potential" or "solved Lippmann-Schwinger equation."
`RegulatedLippmannSchwingerFormulaReadout` retains the selected cutoff,
exponential power, positive boundary parameter, nucleon mass, bound-state
energy, regulator functions, potential and T-matrix values, orbital sum,
positive-radial integral, S-D orbital set, and bound-state wave function.
`RegulatedLippmannSchwingerFormulaReadoutRepresentsSelectedPhysicsAt` ties
every one of those values to the exact paper-local framework data before any
formula package can be used.

The regularization package retains the author-source equations

```text
V_R(p,p') = f_R(p) V(p,p') f_R(p')
f_R^sharp(p) = theta(Lambda^2 - p^2)
f_R^expon(p) = exp(-p^(2n) / Lambda^(2n))
```

together with `Lambda > 0`, positive `eta` and nucleon mass, the permitted
family `n >= 2`, and the paper's selected `n = 2` member. The checked theorem
`selected_exponential_power_excludes_one` records that the selected package
cannot silently revert to the source-excluded `n = 1` choice.

The iteration package retains the projected scattering composition

```text
T_l'l(p',p) =
  V_l'l(p',p) +
  sum_l'' integral_0^infty dp'' p''^2/(2 pi)^3
    V_l'l''(p',p'') [p^2 - p''^2 - i eta]^-1 T_l''l(p'',p)
```

and the homogeneous deuteron equation

```text
phi_l(p) =
  [E_d - p^2/m]^-1
  sum_{l' in {0,2}} integral_0^infty dp' p'^2/(2 pi)^3
    V_l,l'^(s=1,j=1)(p,p') phi_l'(p').
```

Lean retains the printed measure, denominator, `i eta` prescription, orbital
sum, and `s = j = 1`, `l,l' = 0,2` channel restriction as propositions over
selected values. The radial integral, orbital summation, partial-wave
projection, limiting analysis `eta -> 0+`, and numerical equation solution
remain imported operations rather than fabricated proofs. The regulator and
Lippmann-Schwinger calculations separately project
`SelectedRegulatorFormulaPackageAt` and
`SelectedLippmannSchwingerFormulaPackageAt`; the source map gives those
packages their own atoms, claims, and retention steps before downstream
results consume them. A finite countermodel proves that a merely named
regulated/iterated output does not supply these printed formulas.

The paper-local route graph now keeps inherited and local inputs separate.
The regulator route consumes the certified finite-potential result; the
iteration route consumes both finite and regulated potentials; calibration,
prediction, deuteron, and Delta routes recover their certified dynamics or
fit outputs from checked premise maps before applying their own independent
calculation contracts. The target-agreement step consumes the prediction
setup, target exclusion, no-contact classification, and partial-wave
calculation instead of treating the bare implication contract as evidence.
The complete assessment assembles seven certified route outputs through
`established_route_outputs_assemble_complete_scoped_result`, rather than
replaying the root potential, regulator, fit, and numerical calculations.
Each dependent coverage theorem receives the exact transitive
`routeDependencyIds` bundle declared by that graph. The raw
`all_routes_are_semantically_realizable` theorem is the only place that
assembles those bundles from the independently reconstructed routes, and it
certifies `routedArgument.routeIds` rather than an unscoped enumeration of
route names.

Together with Ordonez-Ray-van Kolck 1995 and Epelbaum-Gloeckle-Meissner 1998,
the paper realizes `Framework/EffectiveInteractionDynamics.lean`: a
finite-order interaction is constructed perturbatively while full dynamics
is generated by a separate nonperturbative iteration. The selected
two-nucleon scattering and bound-state dynamics is retained as a typed object;
required iteration and actual generation relate that object to the selected
NNLO potential. The adapter separately
retains the paper's one-pion-exchange LO contribution and two-derivative NLO
contact contribution as a strict comparison, making power-counting soundness
nonvacuous before the NNLO result enters the shared route. It then
selects the elastic-prediction regime and NNLO in the shared context, which
derives the corresponding potential as its unique `selectedModel`. Replacing
the regime or order fails exact semantics. The adapter proves the model's
`SelectedEffectiveInteractionSemanticsAt` certificate, and grounds that model
in the iterated chiral two-nucleon theory and selected physical system using
the certificate, the finite-potential result, explicit low-energy potential
validity, theory use, world representation, and conditional claim transfer.
Its grounding theorem does not consume the iterated-dynamics result,
technical route, or established organization. It
must prove all twelve model-local technical claims from the established
route, then separately quantify over
the two transferable physical claims: nonperturbative treatment and
iteration-generated full dynamics, both indexed by the same selected
dynamics/regime pair.

It must also build `NonvacuousEffectiveInteractionDynamicsAt` directly from
the paper-local finite-potential and iterated-dynamics results, rather than
delegating through route applicability, thereby using the elastic regime,
NNLO order, selected potential, and all seven shared relation families. The
primary source identifies shallow bound states as requiring resummation on p. 2,
states that the regulated potential is solved through the
Lippmann-Schwinger equation on p. 3, and separates that dynamical solution
from the finite-order NNLO potential.

The source-sensitive adapter follows the complete Part-II calculation chain.
`EGM1999EffectiveInteractionDerivationObtains` associates the
`renormalizedRegulatedNNLOPotentialAndLippmannSchwingerSolution` token with
the imported-potential setup, finite-order renormalization calculation, sharp
and exponential regulator premises, regulator calculation, and
Lippmann-Schwinger calculation. The ordinary theorem
`egm1999_source_inputs_realize_effective_interaction_derivational_reduction`
and the provenance-sensitive theorem
`egm1999_source_inputs_realize_source_effective_interaction_derivational_reduction`
derive their shared routes directly from those raw inputs. They consume no
terminal finite-potential, regulated-potential, or iterated-dynamics result
and no calibration, excluded-target prediction, deuteron assessment, Delta
extension, established shared organization, or nonvacuity projection.
The same chain now separately yields
`egm1999_source_inputs_realize_structural_effective_interaction_dynamics_explanation`,
while
`egm1999_source_inputs_realize_source_structural_effective_interaction_dynamics_explanation`
retains the typed imported-potential/regulator/Lippmann-Schwinger provenance
without consuming an established organization, ordinary explanation, or
derivational reduction. The explained phenomenon stops at the selected NNLO
potential/full-dynamics organization; calibration, prediction, deuteron, and
Delta branches stay downstream.

Term-level power-counting assignments remain paper-local; only nonvacuous
soundness and completeness through NNLO enter the shared retained model.

Together with Kaplan-Savage-Wise 1998 and Bedaque-Hammer-van Kolck 1998, the
paper realizes `Framework/PostCalibrationPrediction.lean`: a selected input
is calibrated, a distinct target is excluded from that calibration and
requires no additional contact through NNLO, and a separate calculation
produces the target prediction. The adapter constructs the exact shared model,
binding the NNLO potential, low-partial-wave fit, excluded target, and elastic
regime in the context before deriving its unique `selectedModel`. It proves
that the model retains the paper-local validity, fit, exclusion, contact, and
calculation relations and consumes that certificate in applicability.
Grounding uses only the exact selected model and NNLO potential validity in
the elastic regime; it does not assume the fit, target exclusion, missing
contact, or target calculation. The established result is definitionally
exact selected semantics plus the direct
`NonvacuousPostCalibrationPredictionAt` proposition and reconstructs its
calculation contract and route, anchored at v1 pp. 9-15.

The raw excluded-target route also realizes
`DirectStructuralPostCalibrationPredictionExplanationAt` for the exact
NNLO-potential/low-wave-fit/three-D-one-target/elastic-regime phenomenon.
`EGM1999PostCalibrationPredictionDerivation.lowPartialWaveContactFitAndParameterFreeThreeDOnePrediction`
retains the low-wave contact fit, excluded three-D-one target, no-contact
claim, and later calculation. Its source theorem reconstructs the raw shared
route before producing
`DirectSourceStructuralPostCalibrationPredictionExplanationAt`; it consumes
neither the established shared endpoint nor the ordinary explanation.

The paper's regulator choices, cutoff windows, partial waves, contact count,
deuteron observables, deep states, Delta extension, numerical values, and
higher-order expectations remain paper-local.

`SourceMap.lean` records eight source-anchored routes, including the complete
paper assessment. `Coverage.lean` interprets every atom and proves a semantic
certificate for every route. The three-D-one fit exclusion and no-contact
classification are local source claims rather than consequences silently
borrowed from the finite-potential route. The Delta lane separately records
the selected ordinary NNLO comparison potential. Source-map theorems pin the
exact predecessor graph and the inherited output named by every downstream
setup, while policy forbids downstream certificates from reintroducing raw
upstream calculations.

## Non-Goals

The paper-local converse witnesses are value-level. A positive cutoff,
positive eta and nucleon mass, the selected exponential power two, and a
negative bound-state energy still do not supply the printed regulator and
Lippmann-Schwinger formulas. Zero calibration residual does not calculate an
excluded target; one cutoff can match the target while a second differs; a
deep state can lie above the EFT breakdown scale with zero low-energy shift;
and a strictly smaller higher-order error can coexist with a nonzero
exact-theory residual.

- proving the loop integrals, renormalization, fits, or numerical solutions
  inside Lean;
- reconstructing the Part-I potential derivation in this paper file;
- claiming regulator independence or all-order EFT accuracy;
- identifying D-state probability as an observable;
- treating short-distance deep states as low-energy predictions;
- completing the omitted explicit-Delta terms;
- extracting a generic nuclear-potential, regulator, partial-wave, or
  deuteron framework.

## Acceptance

- The original PDF and author source are archived and checksum-audited.
- Every major route terminates in substantive Lean theorems.
- Potential construction, regularization, dynamical iteration, calibration,
  prediction, deuteron assessment, and Delta scope remain distinct.
- External calculations have exact proposition-valued outputs used by
  downstream deductions.
- The selected regulator package retains `V -> f_R V f_R`, sharp and
  exponential regulator formulas, the allowed `n >= 2` family, and the
  paper's actual `n = 2` choice.
- The selected Lippmann-Schwinger package retains the projected scattering
  equation, positive-radial measure, resolvent denominator, homogeneous
  deuteron equation, and `{0, 2}` S-D channel restriction.
- Formula packages are tied to exact selected framework data, recovered from
  exact stage inputs in source-map retention steps, and protected by a
  name-only countermodel.
- Calculation contracts remain independent hypotheses; route results apply
  them to selected setups and local classifications.
- Dependent route certificates recover their declared predecessor outputs
  through checked premise maps and cannot replay upstream root calculations
  as fresh theorem parameters.
- Dependent coverage theorems consume exact certified dependency bundles, and
  the all-routes theorem reconstructs the declared route list from the raw
  potential, regulator, dynamics, fit, prediction, deuteron, Delta, and
  higher-order-expectation inputs.
- The effective-interaction adapter retains a complete applicability route,
  while its established conclusion is assembled directly from paper outputs.
- The effective-interaction adapter realizes the direct nonvacuous shared
  route rather than relying only on selected-record equality.
- The raw Part-II chain realizes ordinary and source-sensitive structural
  explanations of the mixed organization without importing calibration,
  prediction, deuteron, or Delta conclusions.
- Mutating only the selected dynamics object invalidates the shared route.
- The post-calibration adapter is audited as a third independent client and
  exposes an exhaustive transfer for the excluded partial-wave target.
- The excluded three-D-one route projects to a direct nonvacuous
  post-calibration proposition; the shared finite witness and vacuity
  countermodel block an implication-valued calculation without setup.
- The checked shared empirical-boundary witness retains zero calibration and
  target-calculation residuals, equal predicted/observed target values, and
  observation/truncation allowances `1/10`. Epelbaum-Gloeckle-Meissner v1
  pp. 9-15 therefore realizes bounded agreement for an unfitted target while
  the independent two-cutoff witness still refutes cutoff independence.
- Model, theory, and represented physical system remain distinct and are
  connected by checked grounding theorems.
- Open obligations, controlled approximations, interpretations, and
  expectations retain their epistemic status.
- Every claim and step has a primary-source anchor and semantic realization.
- All source, policy, build, formal-logic, and axiom audits pass.
