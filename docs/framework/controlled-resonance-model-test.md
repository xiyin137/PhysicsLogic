# Controlled Resonance Model Tests

`PhysicsLogic/Framework/ControlledResonanceModelTest.lean` formalizes the
narrow experimental overlap between Pound and Rebka's original 1960
gravitational-redshift measurement and Hughes, Robinson, and Beltran-Lopez's
original 1960 nuclear-resonance anisotropy search.

The shared proof-free context retains separately selected physical model,
experiment, resonance, first configuration, second configuration, protected
reference, observed readout, selected outcome, finite sensitivity, validity
regime, and experimental branch. Its nonvacuous result requires:

1. Actual validity of the selected model in its selected regime.
2. A real selected resonance measured in genuinely distinct configurations.
3. Protection of the actual reference or calibration used by that resonance.
4. A selected observed readout with independently established finite
   experimental sensitivity.
5. A separate paper-local calculation connecting that observation to the
   selected model.
6. The branch-specific affirmative agreement or finite null bound.

The Pound-Rebka branch is calibrated gamma-ray reversal, not an anisotropy
null search. Its source-sensitive explanation retains the physical 74-foot
tower, reversal-effective 148-foot baseline, distinct six-inch offset control,
opposite-Doppler calibration, temperature correction, and independent
inherent-offset stability under inversion. The actual Table-I corrected
readings `-19.7` and `-15.5` have half-sum `-17.6`. The reported measured
fractional shift `-(5.13 +/- 0.51) * 10^-15` agrees with the independently
calculated prediction `-4.92 * 10^-15` within finite uncertainty and has
reported ratio `1.05 +/- 0.10`. Measured and predicted shifts are not equal.

Its paper-local refinement now computes the selected observed readout from
integer counts, positive live exposures, opposite quarter-cycle gates,
nonzero measured Doppler gain, and weighted thermal histories. The original
temperature paper and the separately attributed Josephson mass-change
argument retain first-order and harmonic-sharing assumptions. The common
framework's affirmative branch is still finite agreement, not a claim that
the intrinsic offset or every reconstruction residual has vanished.

The reversal identity is
`difference = 2 * oneWayGravityShift + offsetDrift + residual`.
Inversion stability removes only `offsetDrift`; a deterministic gravity-error
bound needs a separate residual bound. Reported RMS is the standard deviation
of the actual supplied count/calibration sampling estimator. It is neither
that residual bound nor a confidence-coverage statement. Orientation
covariance and inverse-gain bias remain visible. Table I covers four days,
not the final ten-day data; the printed ratio is not the exact quotient of
the printed shifts.

The existing philosophy measurement API is independently exercised on
these readouts: differing gravity parameters may share the same records,
while an ideal additional residual reference determines gravity under
inversion stability. That reference is not attributed to the historical
experiment. The external consumer separately uses its own affine
mean-response model with accessible thermometry, not paper imports or
production witnesses. The new counting semantics remain paper-local until
another original experiment needs the same technical abstraction.

The Hughes branch is a nuclear null bound on one selected galactic `P2`
anisotropy, not a redshift measurement. Its source-sensitive explanation
retains distinct 22-degree and 104-degree orientations, protected Atomichron
and proton-field references, half-sidereal comparison, and lithium resonance
in 4700 gauss. The observed width is 4.3 ppm, the instrumental expectation
is `5.0 +/- 1` ppm, and at most eight cycles per second of additional
broadening is allowed. The original atomic formula is
`Delta E = (Delta m / m) * T * P2(cos theta)` with
`P2(x) = (3 * x^2 - 1) / 2`. A distinct single-p-three-halves-proton
central-potential nuclear calculation is required to convert the lithium
observation into the finite `10^-20` bound; it is stronger than the `10^-10`
atomic bound and excludes the quoted `3 * 10^-10` galactic estimate only
within the selected `P2` model.

Neither branch establishes exact agreement, exact mass isotropy, other
angular dependences, unrestricted preferred directions, or its complete
parent theory. Support for even the selected physical model requires
independent evidence accessibility, evidence acquisition, and a separately
supplied support bridge.

Value-bearing countermodels reject collapsed reversal configurations or
galactic orientations, absent Doppler calibration, an unprotected Atomichron,
missing finite sensitivity, an incorrect 148-foot baseline, drifting inherent
offset, false agreement ratio, incorrect `P2` polynomial, missing nuclear
structure conversion, false exact isotropy, and a source-sensitive explanation
without its independently supplied original derivation.

Primary-source anchors: Pound-Rebka 1960, original journal pp. 339-341;
Hughes-Robinson-Beltran-Lopez 1960, original journal pp. 342-343, especially
equation (2), the printed chlorine and lithium readouts, and the distinct
atomic versus nuclear structure-model calculations.
