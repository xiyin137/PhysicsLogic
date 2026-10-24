# Density-Potential Determination up to Gauge

`PhysicsLogic/Framework/DensityPotentialGaugeDetermination.lean` formalizes
the exact overlap between Hohenberg and Kohn's original 1964 static
ground-state theorem and Runge and Gross's original 1984 time-dependent
density theorem.

The shared proof-free context retains the selected full description,
external potential, density, fixed physical condition, electron system,
validity regime, and source-specific gauge branch. A genuine result requires
an inhabited physical domain, the exact selected density and potential, the
correct branch, an independently completed source calculation, and the full
classification

```text
equal admissible densities <-> gauge-equivalent external potentials.
```

The static branch uses paired nondegenerate ground states and their external
potentials at fixed particle number. The original strict variational
inequalities, ground-energy identity, potential-energy difference,
antisymmetry, additive-constant transport, and ground-state uniqueness remain
separate paper-local inputs. Its gauge is a spatially constant potential shift;
potentials with values `(0,1)` and `(2,3)` can therefore share one density
without being literally equal.

The dynamic branch fixes the actual initial many-body state, interaction,
initial time, time-analytic potential domain, required spatial derivatives,
and initial-density falloff. Its paper-local Taylor-current, continuity, and
boundary-reductio arguments retain the printed equation (6):

```text
partial_t^(k+2)(n-n') = -div(n_initial * grad(partial_t^k(v-v'))).
```

A gauge shift may vary with time: the explicit witness has initial shift two
and later shift three. Such a shift is not the static additive-constant
branch. Runge-Gross stationarity does not establish an action minimum.

Neither paper proves literal potential equality, global representability of
all positive normalized densities, coverage across arbitrary initial states,
or availability of practical exact density functionals. The energy-minimum
contract shared by Hohenberg-Kohn and Kohn-Sham remains in the separate
`DensityFunctional.lean` framework; it is not imported into the dynamic
gauge-determination result.

Value-bearing countermodels reject degenerate ground states, nonconstant
static shifts, unfixed initial conditions, nonanalytic dynamic potentials,
the wrong sign in equation (6), an omitted boundary reductio, false action
minimization, invented global initial-state scope, and source-sensitive
explanations lacking their independent original derivation.

Primary-source anchors: Hohenberg-Kohn 1964, original pp. B864-B865,
equations (6)-(10) and footnote 11; Runge-Gross 1984, original pp. 997-999,
theorem 1, equations (3)-(6), fixed-initial-state scope, and the explicit
stationary-action versus minimum distinction.
