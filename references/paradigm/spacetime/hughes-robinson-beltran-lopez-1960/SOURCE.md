# Hughes-Robinson-Beltran-Lopez 1960

V. W. Hughes, H. G. Robinson, and V. Beltran-Lopez, *Upper Limit for the
Anisotropy of Inertial Mass from Nuclear Resonance Experiments*, Physical
Review Letters 4 (1960), 342-344. DOI: `10.1103/PhysRevLett.4.342`.

The previously archived original publisher scan remains unchanged:
`hughes-robinson-beltran-lopez-1960.pdf`, SHA-256
`8a123a95625eb5d08afc5fabc655b154ea1c24a49fe5c946d62d29a3e8575d28`.
The preceding Josephson fragment and following Werner-Brill article in the
scan are not part of this paper.

## Local Invariance Review, 2026-09-07

The original text was reread, and p. 343 visually reinspected. The orientation
comparison uses the direction of the magnetic field relative to the galactic
center. Earth's rotation changes that relative orientation even though the
electromagnet remains fixed in the laboratory. The frequency reference must
not share the hypothesized anisotropy; the paper explicitly rejects treating
an unqualified crystal standard as suitable. Its nuclear conclusion depends
on a selected nuclear model and the specified angular response, and its
reported upper limit is not an exact invariance theorem.

These distinctions inform the separate configuration and position arguments
in the equivalence-principle paradigm. A fixed configuration there includes
the selected comparison convention, not merely an instrument label attached
to Earth. The synthetic response `1 + a*f^2 + b*p` and disconnected laboratory
domains are our diagnostic models, not this experiment's measured frequencies
or complete dynamical theories. They do not prove or refute Schiff's
conjecture with additional physical assumptions.

Pound-Rebka's original 1960 experiment, independently archived nearby, concerns
a source-to-absorber comparison across a potential difference with thermal,
reversal, and calibration qualifications. It must not be treated as equality
of arbitrary local readouts in differently configured laboratories.

## Frequency Reference Review, 2026-09-07

The original three-page letter was reread. On p. 343 the nuclear experiment
stabilizes the field against proton resonance with the Atomichron as frequency
standard. `NuclearScanSetup` previously omitted the Atomichron control even
though `AtomicScanSetup` retained it, so the combined adapter recovered it only
from the atomic route. The nuclear setup now includes both reference controls.
Their response to the selected anisotropy remains an explicit physical input;
the repair does not calculate the cesium transition or proton response.

The independent `FrequencyReference` consumer normalizes signal and reference
frequencies to their respective baselines. Its quotient records, common-scale
ambiguity, and error bound `d + e + d*e` are our diagnostic deductions, not
the paper's data or a mass-anisotropy bound. Positive reference frequencies
prevent Lean's totalized division at zero from masquerading as a measurement.
Reference-access records require genuinely independent calibration information.

## Spin-Response Review, 2026-09-07

The p. 343 paragraph distinguishes the proton reference at constant magnetic
field from a spin-three-halves lithium nucleus with four levels and three
adjacent intervals. It asserts that the selected cesium transition is
insensitive but does not derive its atomic response. The formalization must
not manufacture that derivation or silently identify insensitivity with
magnetic-field stability.

`RankTwoNuclearSpectrum` is an explicitly scoped mathematical reconstruction
of the first-order diagonal rank-two response, not an equation transcribed
from the letter: `E_m/h = w*m + q*(3*m^2 - j*(j+1))`. The spin basis is selected
by the magnetic field; `q` includes the angular response and the independent
nuclear matrix element. The two spin-half levels give gap `w`; the four
spin-three-halves levels give gaps `w-6q`, `w`, `w+6q`. Their positivity domain
is explicit. Higher-order mixing, cesium dynamics, nuclear matrix elements,
and the instrumental relation between unresolved splitting and measured width
are not supplied by these calculations. In particular, the factor six is a
consequence of our displayed coefficient convention, not a quoted conversion
of the paper's eight-cycle-per-second allowance to a mass ratio.

The old arbitrary reference predicates are replaced by a frequency-shift map
and the condition that the selected shift vanish at every represented
orientation. The proton theorem requires an explicit identification of that
physical shift with the spin-half calculation at fixed field. It cannot
establish the identification merely by naming a reference. The orientation
diagnostic uses one fixed response `q(c) = (3*c^2-1)/2`: at `c = sqrt(1/3)`
the calculated spectrum is unsplit, whereas at `c = 1` its three gaps are
positive and distinct. The first cosine is proved strictly between zero and
one. This compares two orientations of one model, not two unrelated response
coefficients. Neither these cosines nor the field-drift diagnostic are
published data, and an unsplit calculated spectrum is not the same claim as
one observed unresolved line.
