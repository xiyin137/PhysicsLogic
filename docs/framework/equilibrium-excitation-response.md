# Equilibrium Excitation Response

`PhysicsLogic/Framework/EquilibriumExcitationResponse.lean` is a physical
response component independently used by Landau 1941 and Feynman 1954.
It does not supply a theory/world interpretation or a microscopic liquid.

## Physical Data

`EquilibriumExcitationData` contains the statistics, inverse temperature,
current normalization, momentum measure, energy function, and three momentum
components. These same data define the occupation and moving momentum current:

```text
sigma = 1 (Bose), 0 (Boltzmann), -1 (Fermi)
n(E) = 1 / (exp(beta E) - sigma)
j_i(v) = integral p_i n(E(p) - p_j v) dmu / D
w(p) = exp(beta E(p)) n(E(p))^2 = n(E(p))(1 + sigma n(E(p)))
M = integral p^2 w(p) dmu
responseDensity = beta M / (3D)
```

The domain requires positive beta and normalization, almost-everywhere
positive excitation energy, and scalar/tensor integrability. It is a
zero-chemical-potential excitation model, not a general finite-density Fermi
gas with occupied negative-energy modes. The normalization fixes physical
units; it is not silently interpreted as mass density.

## Inputs And Results

`each_mode_has_the_actual_momentum_current_derivative` differentiates the
actual occupation. `DifferentiationUnderIntegralAt` states the precise
analytic interchange obligation; `IsotropicResponseIntegralAt` states the
full tensor identity, including off-diagonal zeros. Neither assumes the
desired normalized response coefficient.

`the_momentum_calculation_realizes_a_nonvacuous_response` derives a positive
coefficient and the actual full-tensor current derivative from those inputs
and `M > 0`. Its output is
`NonvacuousEquilibriumExcitationResponse`. A scalar trace is not enough to
establish isotropy, and a positive domain alone is not the response theorem.

## Independent Uses

- Landau uses mass-current normalization `(2 pi hbar)^3`, Bose phonons, and
  classical rotons. Paper-local radial identities derive
  `rho_n/rho = (4/3) E_ph/c^2 + m_r N_rot`, where energy and population are
  per unit mass. The original zero-momentum roton minimum, thermal
  prefactors, quantum-statistics error bound, and rotating-wall assumptions
  remain paper-local.
- Feynman uses number-current normalization `m_He (2 pi)^3`. His adapter
  proves equality with the existing current and response coefficient, then
  consumes the shared physical result in the printed-formula consistency
  test. The literal equation-(42) `n^2` coefficient is not replaced by the
  differentiated `n(1+n)` coefficient.
- The isolated `StatMech.lean` consumer constructs six modes with momenta
  `+/-2 e_i`, energy `log 3`, beta `1`, and normalization `3`. It proves
  occupation `1/2`, weight `3/4`, moment `18`, and response `2`; an
  occupation-only coefficient `4/3` is rejected by derivative uniqueness.
  It imports no papers or production countermodel witnesses.

The component's own finite controls distinguish Bose, Boltzmann, and Fermi
responses, normalization changes, and a genuinely anisotropic tensor.
Microscopic realization and validity of the ideal-excitation approximation
remain explicit obligations of each client.
