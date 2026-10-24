# Scoped Dimensional Form Selection

The active Lean dossier is
`PhysicsLogic/Paradigm/DimensionalAnalysis.lean`. Its purpose is not to
formalize a calculus of physical dimensions. It formalizes the logical scope
of dimensional arguments used in papers.

## Shared Semantics

`DimensionalFormContext` keeps nine relation families distinct:

- membership of a form in a declared candidate family;
- relevance of selected physical inputs;
- sufficiency of that selected input family;
- dimensional admissibility of a form from those inputs;
- relevance and support supplied by selected independent constraints;
- admissibility and explicit underdetermination of a dimensionless
  coefficient by the dimensional route; and
- physical establishment of the fully normalized form.

`ScopedDimensionalFormAt` requires nonempty input and constraint families. It
does not imply that the selected constraints exhaust every relevant test,
that the form is unique even within the declared family, that its coefficient
is fixed, that it holds outside the selected regime, or that it is a physical
law. `DimensionalToPhysicalBridgeAt` is the separate premise needed for the
last step.

Finite countermodels witness all of those failures. In particular, naming a
nonempty relevant input family does not establish its sufficiency, two forms
can pass the same selected dimensional and constraint tests, and one tested
constraint can leave another relevant constraint unsupported.

## Primary-Source Realizations

Kolmogorov 1941, Russian reprint pp. 479-481 and English translation pp.
735-736, first postulates which quantities determine the selected local
increment law. Equations (21)-(23) then fix the two-thirds second-moment form
in the intermediate range while leaving the absolute constant `C`
numerically undetermined. The paper-local Lean semantics retains the displayed
`beta_dd(r') ~ C(r')^(2/3)` and
`B_dd(r) ~ C epsilon^(2/3) r^(2/3)` as asymptotic propositions, while the
neutral adapter preserves both the unproved status of the second similarity
hypothesis and the open constant.

Bekenstein 1973, pp. 2336-2338, rejects square-root area scaling with a merger
argument, checks the linear candidate against the area theorem, and uses the
Planck area as the selected universal area scale. Equation (14) has an
undetermined dimensionless coefficient. The later one-bit argument proposes
that coefficient only semiclassically and explicitly retains factor-of-two
uncertainty. The Lean adapter therefore realizes a scoped linear form and an
open coefficient, not the later Hawking normalization.

These are independent fluid-turbulence and black-hole-thermodynamics uses of
the same logical contract. Their distribution laws, entropy interpretation,
merger physics, scales, constraints, forms, and coefficients remain
paper-local. No turbulence or black-hole technical framework is extracted.

## Regression Boundary

The policy gate requires the nonempty scoped-form theorem, constraint-
coverage theorem, explicit physical bridge theorem, finite countermodels, and
both paper adapters. The axiom audit covers the shared theorems and the two
source-backed realization routes.
