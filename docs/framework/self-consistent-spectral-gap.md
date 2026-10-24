# Self-Consistent Spectral Gap

`PhysicsLogic/Framework/SelfConsistentSpectralGap.lean` is earned
independently by Bardeen-Cooper-Schrieffer 1957 and Nambu 1960.

The shared route selects a description, candidate gap, excitation, spectrum,
and validity regime. It requires a valid self-consistency problem, a separate
calculation producing a nontrivial solution, and a separate bridge placing
the selected excitation in a spectrum with a finite gap. The established
proposition is output-led: exact selected semantics plus the inhabited setup,
nontrivial solution, excitation membership, finite gap, and spectrum-gap
relation as direct facts. The implication-valued calculation and
interpretation route is reconstructed from those outputs.

The component now also imports `Paradigm/ExplanationModes.lean` and exposes a
route-bounded structural projection. The proof-free
`SelfConsistentGapStructuralConstraint` and
`SelfConsistentSpectralGapPhenomenon` retain the same five selected indices
as different types. A candidate satisfies the constraint only through the
complete `GapRouteApplicableAt` route; the phenomenon records only the
derived nontrivial solution, selected excitation membership, finite gap, and
spectrum-gap relation. Consequently a value called a gap cannot explain
itself, and the explanation theorem consumes neither the output-led
`EstablishedSelfConsistentSpectralGapAt` nor the direct nonvacuous endpoint.

The source-sensitive extension keeps the two physical derivations distinct.
`SelfConsistentSpectralGapSourceConstraint` retains the exact selected model,
one typed paper-local derivation, and its proposition-valued realization
relation, but no proof or gap output. BCS's token is realized by the coherent
variational paired-state setup, zero-temperature nonzero solution, and
pair-breaking-spectrum interpretation on pp. 1182-1183. Nambu's different
token is realized by the generalized Hartree-Fock anomalous self-energy,
nonperturbative solution, and separated quasiparticle branches on pp. 652-653.
Nambu's later Ward-identity, Meissner, and collective-mode calculations are
not premises of this token. The source explanation exposes its token
realization and conservatively entails the ordinary self-consistent spectral-
gap explanation after forgetting only that provenance.

The proof-free model has eleven semantic components: five selected indices
and six relation families for validity, self-consistency, nontrivial
solution, excitation membership, gap finiteness, and the spectrum-gap
relation. Exact model equality is part of route applicability. Grounding uses
`SelectedSelfConsistentSpectralGapSetupAt`, which combines that equality with
the inhabited unsolved setup. No field stores a proof of the setup,
calculation, bridge, or conclusion.

BCS instantiates the model with its weak-coupling paired state,
zero-temperature gap, selected quasiparticle, and superconducting spectrum.
Nambu instantiates it with an anomalous self-energy, nonperturbative gap, and
quasiparticle branches. This is not a claim that the complete superconducting
spectrum is gapped: Nambu separately derives a gapless collective branch, and
BCS explicitly leaves other excitation sectors open. Pairing, self-energy
kernels, dispersion equations, threshold values, and superconductivity remain
paper-local.

Within that paper-local BCS sector, equation (2.40) proves strict gap
positivity from positive density of states, attractive coupling, and phonon
cutoff. Equation (2.50) excludes selected quasiparticle energies below the
gap, and equation (2.49) realizes the two-quasiparticle threshold as an
attained minimum at the Fermi surface. These source-specific inequalities are
not imposed on Nambu's separate anomalous-self-energy route or on the generic
shared framework.

Theory/model/world grounding requires the exact selected model, the unsolved
gap-equation setup, and paper-local theory/world interpretation bridges. It
does not assume the nontrivial-solution calculation or spectral bridge. The
later grounded result combines those independent certificates and transfers
all ten shared claims as a sound interpretation of the selected calculation.

Countermodels separate setup from solution, solution from spectral
interpretation, spectrum membership from a finite gap, technical completion
from grounding, and declared physical outputs from reconstruction of the
self-consistent route. A false setup cannot be theory/model/world grounded,
even when both implication-valued contracts hold vacuously. An eleven-part
mutation audit detects replacement of every retained model component. The
downstream transverse-Meissner framework consumes the reconstructed exact gap
route through an explicit paper-local admissibility proposition.

Two additional finite countermodels delimit the explanatory claim. All four
terminal solution and spectral predicates can hold with an invalid
description and no posed self-consistency problem; the phenomenon obtains but
there is no route or structural explanation. Conversely, a complete
structural explanation can gap the selected quasiparticle spectrum while a
second collective excitation belongs to a distinct ungapped spectrum. This
formalizes the scope needed by Nambu's separate gapless collective branch.

A provenance countermodel retains the complete route, ordinary structural
explanation, established result, and selected gap phenomenon while making the
source relation false. It therefore has no source-sensitive explanation:
matching gap outputs do not identify whether pairing variation or anomalous
self-energy produced them.

The downstream Meissner composition preserves that same source distinction.
Its stronger source-sensitive endpoint retains the selected gap explanation,
the separately sourced transverse screening mechanism, and an independently
realized joining calculation. BCS's join carries its variational gap and
case-II/London-current formulas; Nambu's carries anomalous nonperturbative
pairing, the matrix Ward identity, a neutral collective intermediate,
longitudinal cancellation, and the still-nonzero physical transverse
response. A finite inhabited countermodel distinguishes the BCS/Nambu gaps
and selected quasiparticle/collective modes while showing that completed gap
and screening source explanations do not imply their missing joining source.

The two paper-local formula-boundary families now expose their quantitative
content. Nambu keeps positive pairing scale/gap data before falsifying the
selected pairing equality in equation (2.15). BCS keeps positive `N(0)`,
`V`, phonon cutoff, and gap before falsifying equation (2.40), keeps a
positive quasiparticle energy while falsifying equation (2.50)'s square-root
dispersion, and keeps a positive threshold while falsifying the
`2 epsilon_0` relation from equations (2.49)-(2.50). Its remaining
countermodels retain variational energies, pair-channel amplitudes and
momenta/spins, critical-temperature values and equation (3.31), and the
equation-(3.29) isotope factors. No enum truth table stands in for a gap or
pairing inference.
