# Quantum Current Anomaly

`PhysicsLogic/Framework/QuantumCurrentAnomaly.lean` captures the narrow
current-level inference independently realized by Adler 1969, Witten 1982,
and Seiberg-Witten 1994.

The technical route requires a selected physical system and classically
conserved current, a paper-local quantum calculation, an explicit bridge from
that calculation to failed quantum conservation, and a separate criterion
identifying the obstruction as a current anomaly. The output-led established
result retains exact selected classical-current setup, the performed quantum
calculation, failed quantum conservation, and anomaly identification. It
reconstructs the implication-valued obstruction bridge, anomaly criterion,
and complete route from those direct outputs.

The explanatory interface has two levels. The ordinary
`DirectStructuralQuantumCurrentAnomalyExplanationAt` requires the complete
selected route and explains the direct nonvacuous anomalous-current
phenomenon. The source-sensitive
`DirectSourceStructuralQuantumCurrentAnomalyExplanationAt` requires that same
route plus a typed paper-local derivation satisfying its own proposition. It
therefore distinguishes derivations that share a current-level endpoint
without pretending that their calculations are interchangeable. A checked
projection exposes the source derivation, and another proves that every
source-sensitive explanation entails the ordinary explanation.

The context owns the selected system and current and constructs one unique
`selectedModel`. Exact selected semantics is equality with that model, rather
than reconstruction from a candidate model's own indices. The proof-free
model retains those two indices and all six route-used relation families:
system selection, current selection, classical and quantum conservation, the
quantum calculation, and anomaly identification. Checked mutation theorems
show that changing either selected index or any of the six relation families
fails the unchanged context's exact semantics.

Its paradigm foundation is the exact three-relation
`CurrentAnomalyContext`. The technical context has no background type
parameter and contains no global-symmetry, background-coupling, current-
improvement, simultaneous-gauging, or mixed-anomaly relation. Those notions
cannot be populated with dummy values by current-anomaly papers.

Theory/model/world grounding is intentionally route-independent. It requires
exact selected semantics together with the physical system selection, current
selection, and classical conservation law, plus paper-local theory use, world
representation, and conditional claim-transfer bridges. It does not require
the quantum calculation, obstruction bridge, anomaly criterion, failed
quantum conservation, or established anomaly.

Adler grounds the exact model in massless spinor electrodynamics. Witten
grounds it in pure four-dimensional `N = 1`, `SU(N)` Yang-Mills at one
retained color rank. Seiberg-Witten grounds it in microscopic pure `N = 2`,
`SU(2)` Yang-Mills. Their anomaly calculations and all downstream finite-
subgroup, breaking, condensate, and vacuum semantics remain separate. The
established route exhaustively realizes nine shared claims, including exact
selected semantics.

The three source relations retain genuinely different mechanisms. Adler's
`vectorGaugeInvariantTriangleAndMasslessGammaFiveReduction` requires the
linearly divergent triangle calculation, vector-gauge-invariant divergence
bridge, and the separate massless gamma-five reduction. Witten's
`pureNOneInstantonABJCurrentObstruction` retains the pure `N = 1`
instanton/ABJ current obstruction, coefficient `2N`, and a nontrivial
instanton sector.
Seiberg-Witten's
`microscopicUOneRInstantonCurrentObstruction` retains the microscopic
`N = 2` current obstruction, coefficient eight, and a nontrivial instanton
sector. Candidate-subgroup invariance, larger-subgroup obstruction, and
phase-to-exactness bridges are deliberately absent from both current-level
source relations. They remain downstream inputs to residual-symmetry
calculations; neither residual subgroup nor any vacuum conclusion is part of
the explained phenomenon.

The Seiberg-Witten adapter does not encode that microscopic system or its
`U(1)_R` current as `Unit`. Its paper-local system stores spacetime dimension,
gauge group, supersymmetry order, and matter-hypermultiplet count. Its current
stores continuous Abelian rank and supersymmetry order. Selection,
conservation, calculation, theory-use, and world-representation predicates
inspect those values, and a named theorem exposes all six retained fields.

The shared extraction is anchored independently in Adler's original journal
p. 2434, where gamma-five invariance of massless electrodynamics coexists with
nonconservation of the axial current; Witten's original p. 269, where the
chiral current is naively conserved but has anomalous divergence; and
Seiberg-Witten's original author TeX §2, where the microscopic `U(1)_R` is
classically present and quantum mechanically anomalous. Witten p. 297 and
Eq. (74) calculate the residual `2N` group, while Seiberg-Witten separately
calculates `Z8`; neither is an output of this component.

Countermodels show that classical setup does not supply a quantum
calculation, a calculation does not supply an obstruction without its bridge,
and an obstruction does not identify an anomaly without a criterion. A typed
countermodel also grounds a selected classical-current setup while the quantum
calculation and established anomaly are false. Conversely, a quantum
calculation, failed conservation, and anomaly identification cannot ground a
model whose selected physical-system setup is false.
An additional countermodel completes the explanatory audit: the technical
route, established anomaly, and ordinary structural explanation can all hold
while the chosen source-derivation relation is false. Thus ordinary endpoint
agreement cannot recover paper-local provenance.
