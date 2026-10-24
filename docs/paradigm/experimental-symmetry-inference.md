# Controlled Experimental Symmetry Falsification

This note records the independent-paper pressure behind
`Paradigm/ExperimentalSymmetryInference.lean`. The Lean module, not this note,
is the formalization.

## Formal contract

The shared result retains four logically distinct ingredients:

- an established calibrated and controlled detection;
- a physical transformation relating two admissible configurations;
- a paper-local calculation saying law invariance would make the selected
  observable values equal; and
- a paper-local bridge saying the controlled detection makes those values
  unequal.

The checked theorem derives failure of law invariance by contradiction and
combines it with physical-transformation status to obtain explicit symmetry
breaking. It does not define the physical interpretation of either record.

## Independent realizations

Wu et al. 1957 realize the contract with cobalt-60 orientation, gamma
calibration, a beta-asymmetry record, field reversal, and two unpolarized
specimens. Garwin, Lederman, and Weinrich 1957 realize it with a forward
pion-muon decay chain, delayed positron detection, spin precession, and a
stopped-pion isotropic control.

The adapters preserve distinct decay systems, calibration relations,
controls, angular configurations, and detected phenomena. Both use the same
logical role for reflection invariance and controlled directional
distinction.

## Guarded non-implications

Finite countermodels establish that an observable distinction without the
invariant-law prediction does not break the law, and failure of invariance
under a nonphysical map is not explicit physical breaking.

The module therefore does not license a generic beta-decay, pion-decay,
muon-polarization, neutrino, magnetic-moment, charge-conjugation, or
time-reversal framework.
