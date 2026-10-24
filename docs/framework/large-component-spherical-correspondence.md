# Source-Qualified Large-Component Spherical Correspondence

`PhysicsLogic/Framework/LargeComponentSphericalCorrespondence.lean` captures
only the physical overlap independently realized by Stanley's original 1968
vector-spin paper and Wegner and Houghton's original 1973 exact RG paper:
a selected infinite-component vector observable agrees with its selected
spherical-model reference in its actual source-specific regime.

The proof-free context retains the vector family, spherical reference,
observable, regime, branch, observable kind, zero inverse component count,
nonempty positive finite-component family, limiting vector value, spherical
reference value, and independently completed source calculation. The two
branches are

```text
noncritical thermodynamic free energy;
exact infinite-component interacting critical exponent.
```

The shared equality is only between those selected limiting observable
values. It is not equality of finite-component spin models, convergence of
finite-component critical exponents, or commutation of the large-component
and critical-temperature limits.

## Stanley 1968

Original journal p. 718 equations (1b) and (2b) distinguish a single global
Berlin-Kac spherical constraint from an independently required vector-spin
constraint at every lattice site:

```text
sum_i sigma_i^2 = N,
sum_alpha S_(i alpha)^2 = nu, for every site i.
```

A two-site Lean countermodel satisfies the first equation while violating the
second at one site. The paper's equation (24) separately retains the
normalized free-energy expression, stationary-point contribution, and a
normalized-log remainder that vanishes only in the selected joint limit.
Its shared adapter retains this accounting, the selected spherical
free-energy value, and the restriction `T != T_c`.

The source-valued witness has `N = 2`, `nu = 3`, `T = 2`, `T_c = 1`,
finite-component free energy `3/2`, limiting spherical free energy `1`,
nonzero finite-component correction `1/2`, and vanishing normalized-log
remainder. The original appendix equations (A1)-(A3) expressly leave
critical-index convergence and interchange of the two limits unresolved.

## Wegner and Houghton 1973

Original journal pp. 408-409 equations (4.35)-(4.39) concern the already
infinite-component interacting fixed point, not Stanley's off-critical
convergence theorem. On its selected domain `2 < d < 4`, the retained
formulas are

```text
y_m = d - 2m,
eta = 0,
nu = 1 / (d - 2),
alpha = (d - 4) / (d - 2),
gamma = 2 / (d - 2),
beta = 1/2.
```

The selected positive thermal eigenvalue is `y_1 = d - 2`. Lean derives
the three-dimensional spherical-model values

```text
d = 3: y_1 = 1, nu = 1, alpha = -1, gamma = 2, beta = 1/2, eta = 0.
```

The exact infinite-component critical result does not prove that
finite-component critical exponents converge, that Stanley's two limits
commute, that finite-`n` epsilon-expansion truncations are exact, or that
the paper integrates its infinitesimal RG generator into finite-step
recursions.

## Countermodels and Scope

Independent source-valued countermodels reject the wrong local vector
constraint, evaluating Stanley's free-energy route at critical temperature,
a nonvanishing equation-(24) remainder, falsely established critical-index
convergence or limit interchange, the wrong spherical susceptibility
exponent, the wrong thermal eigenvalue, the lower and upper critical
dimensions, a finite inverse component count, an exact finite-`n`
perturbative result, exchanging the noncritical and critical branches,
deleting the finite vector family, and omitting the original source
calculation.

Thus the common infrastructure represents precise large-component spherical
correspondence while keeping Stanley's off-critical and Wegner-Houghton's
already-infinite-component critical arguments logically independent.
