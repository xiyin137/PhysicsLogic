# Causality and Locality Foundation

This note records why `Paradigm/Causality.lean`,
`Paradigm/CausalLocality.lean`, `Paradigm/ResponseCausality.lean`, and
`Paradigm/Locality.lean` keep several notions separate. The Lean definitions
and theorems are the formal content; this file is an audit map.

## Primary-source pressures

- Minkowski 1908 defines past and future light cones by worldpoints that send
  light to or receive light from the selected event, and separates them from
  the between-cones region whose temporal order can vary by frame. This
  supports a light-signal propagation relation, not every later causal notion.
- Dieks 1982 derives no faster-than-light readout for one selected spacelike
  EPR pair by two different routes: repeated-trial expectation-value
  independence and one-run linear multiplier statistics. It supplies
  operational signal exclusion without a causal-reachability relation.
- Lieb and Robinson 1972 derive asymptotic commutator suppression outside an
  interaction-dependent cone and interpret it as finite information velocity.
  The result is not exact commutator vanishing or relativistic signal
  exclusion.
- Bell 1964 distinguishes spacelike experimental arrangement, independence
  from the distant apparatus setting, factorized hidden-variable response,
  a more complete hidden-state specification that can be read as past initial
  data, instantaneous influence in a frame, Lorentz invariance, and observable
  no-signalling consequences.
- CHSH 1969 uses total deterministic local response functions for every
  selected apparatus setting. It explicitly describes the hidden information
  as shared in past contact and then carried locally, while keeping
  hidden-state averaging and the experimental counting-rate bridge as
  additional premises.
- Aharonov and Bohm 1959 predict flux-dependent interference, propose a
  within-exposure flux variation, and explicitly bound the transient induced
  electric field as an alternative channel. They do not report the direct
  experiment, and they leave nonlocal-field and local-potential causal
  interpretations open.
- Prandtl 1904 reports a performed slot-suction intervention that intercepts
  one cylinder boundary layer and changes the observed separation pattern.
  Garwin, Lederman, and Weinrich 1957 report a performed magnetizing-current
  scan whose counting pattern changes, together with a stopped-pion null
  control. These independently require performance to be represented rather
  than inferred from physical availability.
- Seiberg and Witten 1994 use "mutually nonlocal" for electric-magnetic charge
  sectors that cannot be represented simultaneously by one ordinary local
  low-energy field description. That obstruction is not itself a claim of
  superluminal spacetime signalling.
- Gaiotto, Kapustin, Seiberg, and Willett 2014 distinguish genuine local
  operators, extended operators requiring attached surfaces, mutual locality
  through the Dirac pairing, and operator commutation. These uses of
  "locality" cannot be collapsed into Bell factorization.
- Nakano 1956 and Kubo 1957 express response at an observation time as a
  superposition of pulse effects from earlier source times. This supports a
  nonvacuous retarded-response predicate, not interventionist influence or a
  spacetime no-signalling theorem.
- Landau 1946 poses a different causal problem: an arbitrary electronic
  distribution is prescribed at an initial moment, the operational transform
  integrates only over later nonnegative times, and its inverse reconstructs
  the resulting distribution and electric field. This supports retarded
  initial-data dependence, not the driven equilibrium-transport semantics of
  Nakano and Kubo and not Landau's separate spatial half-space prescription.

## Archived originals

- `references/paradigm/spacetime/minkowski-raum-zeit-1908/minkowski-1908-original-compressed.pdf`
- `references/paradigm/quantum-foundations/dieks-1982/dieks-1982.pdf`
- `references/paradigm/condensed-matter/lieb-robinson-1972/lieb-robinson-1972.pdf`
- `references/bell-1964/bell-1964.pdf`
- `references/paradigm/quantum-mechanics/chsh-1969/chsh-1969.pdf`
- `references/paradigm/quantum-mechanics/aharonov-bohm-1959/aharonov-bohm-1959.pdf`
- `references/paradigm/fluid-mechanics/prandtl-1904/prandtl-1904-original-german.pdf`
- `references/paradigm/nuclear-particle-physics/garwin-lederman-weinrich-1957/garwin-lederman-weinrich-1957-original.pdf`
- `references/seiberg-witten-1994/seiberg-witten-1994-v1.pdf`
- `references/seiberg-witten-1994/source-v1/9407087.tex`
- `references/generalized-global-symmetries-2014/generalized-global-symmetries-2014-v1.pdf`
- `references/generalized-global-symmetries-2014/source-v1/generalized_global_symmetries.tex`
- `references/paradigm/statistical-mechanics/nakano-1956/nakano-1956.pdf`
- `references/paradigm/statistical-mechanics/kubo-1957/kubo-1957.pdf`
- `references/paradigm/plasma-physics/landau-1946/landau-1946-original.pdf`

## Formal distinctions now enforced

- observed association is not interventionist causal influence;
- raw outcome-support change under a targeted intervention is not yet
  interventionist influence: the intervention must be physically available,
  preserve the relevant background, and control alternative outcome channels;
- physically available interventionist influence does not imply that the
  intervention was performed; performed interventionist influence retains an
  explicit performed-run witness in addition to the controlled change;
- performing a controlled intervention does not by itself establish influence
  when no outcome-support change is obtained;
- common-cause support screening requires an actual common-cause value and is
  not probabilistic conditional independence;
- finite propagation yields no spacelike signal only with an explicit bridge
  from spacelike separation to causal non-reachability;
- operational signal exclusion has a narrower context containing only
  spacelike separation and signal possibility; it does not silently acquire
  a causal-reachability or propagation relation;
- the universal propagation law is kept separate from an actually possible
  signal, and universal causal or signal exclusion is kept separate from an
  actually inhabited spacelike scope;
- all three universal causal laws can hold when the region type is empty, so
  none is counted as a substantive physical result without the corresponding
  witness;
- finite propagation alone does not exclude spacelike signals, and exact
  no-superluminal signalling alone does not supply the propagation bridge;
- finite propagation does not imply Bell factorization;
- possibility-level factorization alone does not imply no-signalling, because
  a distant setting may remove all joint outcomes and hence erase a marginal;
- factorization together with total joint support does imply
  possibility-level no-signalling;
- total joint support alone does not imply no-signalling, and no-signalling
  alone does not imply factorization;
- total deterministic response functions supply total joint support, so the
  Bell 1964 and CHSH 1969 local-response adapters obtain no-signalling support
  only after also establishing factorization;
- Bell and CHSH factorization also makes each explicitly supplied hidden-state
  value support-screen the two outcomes at fixed settings; the theorem is
  nonvacuous because the hidden-state value is an argument, and it makes no
  claim about the averaged probability distribution;
- the Seiberg-Witten obstruction to one common local description of mutually
  nonlocal charge sectors is paper-local and is not a spacetime-signalling
  claim;
- past-supported dependence is not retarded response unless a real
  stimulus-response dependence is witnessed;
- retarded response does not imply deterministic uniqueness,
  interventionist influence, or no-superluminal signalling.
- unique forward evolution does not imply retarded temporal support; Landau's
  adapter therefore derives these as distinct outputs of the same one-sided
  initial-value calculation.

Earlier prototypes separately represented spacelike observable compatibility
and determination of a global state by all regional restrictions. Neither had
an active paper or framework client, so both are archived under
`deprecated/paradigm-prototypes/` rather than counted as mature locality
semantics.

Minkowski's causal route now directly realizes the first exact propagation
inference, with `signalPossible` interpreted only as light exchange in the
lecture. Its source-mapped setup additionally supplies an actual past-cone
light signal and an actual point between the cones, so the strengthened result
is nonvacuous in both the signal and spacelike scopes. Its operational
projection and Dieks's EPR communicator analysis independently realize the
same narrower nonvacuous signal-exclusion proposition. Dieks reaches it once
from commuting spacelike measurements and once from the actual linear burst
statistics; neither route is promoted to Minkowski's finite-propagation or
causal non-reachability result. Bell and CHSH directly
exercise both the separate total-support bridge and witnessed common-cause
support screening at fixed hidden state and settings. Neither result is
averaged operational no-signalling or an
equivalence between no-signalling and Bell locality. Seiberg-Witten retains
its charge-sector obstruction as a direct paper-local deduction; the former
generic sector-locality wrapper is archived until a second paper needs the
same inference. The former universal and unconditioned support-screening
extension is likewise archived because no paper consumed it; the active
shared semantics stops at witnessed screening for a supplied hidden-state
value. The Lieb-Robinson shared
framework stores only localization and its approximate commutator-cone
relations; it imports the causal foundation solely to prove that this route
does not imply exact signal exclusion.

Aharonov-Bohm directly realizes only predicted controlled interventional
dependence. The practical setup supplies availability and a within-exposure
comparison, while its induced-field estimate supplies alternative-channel
control. The gauge-invariant phase remains a calculational mediator, and the
formalization does not turn it into a uniquely selected physical causal
mechanism.

Prandtl 1904 and Garwin-Lederman-Weinrich 1957 independently realize the
stronger performed-intervention proposition. Prandtl's slot interception and
Garwin's magnetizing-current scan each supply an actual performed relation,
controlled outcome change, preserved selected background, and scoped
alternative-channel control. Garwin's stopped-pion result excludes only the
selected field-induced counting alternative, so performed influence does not
silently become exhaustive artifact exclusion.

Landau is now the third independent client of `ResponseCausality`, and the
first whose stimulus is an initial datum rather than a time-dependent external
force. This broadens the tested meaning of the neutral paradigm while leaving
`Framework/LinearResponseTransport` correctly restricted to Nakano and Kubo.
