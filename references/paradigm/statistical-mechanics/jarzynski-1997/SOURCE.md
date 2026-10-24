# Jarzynski 1997 Primary Source

C. Jarzynski, *A Nonequilibrium Equality for Free Energy Differences*,
arXiv:cond-mat/9610209v1, submitted October 30, 1996; published in Physical
Review Letters 78 (1997), 2690-2693.

## Archived Files

- `jarzynski-1997-v1.pdf`: the PDF rendered from the original arXiv
  submission.
- `jarzynski-1997-v1-source.gz`: the original compressed TeX submission.
- `source-v1/iden1.tex`: the extracted author TeX.

## Download Locations

- PDF: `https://arxiv.org/pdf/cond-mat/9610209`
- Source: `https://arxiv.org/e-print/cond-mat/9610209`
- Metadata: `https://arxiv.org/abs/cond-mat/9610209`

## Checksums

```text
4e07ea85a2a0398b041c0d27d098c52c655f536760b1c18c93b84215206b2697  jarzynski-1997-v1.pdf
5748cbc08c3694494fb5519a81f91ba6aad63115cbc32c64b702931317ebca37  jarzynski-1997-v1-source.gz
cf52cc10a8009fd95593f9e07cc7d59b0b0840ca7dd1bec5153600a53ced0d89  source-v1/iden1.tex
```

The original submission is retained because the benchmark concerns the
paper's stated assumptions and inference structure, not a later exposition.

## Finite-Protocol Source Review (2026-08-22)

The complete original `source-v1/iden1.tex` was reviewed for the composed
finite driven-work realization. Lines 552-562 state the discrete Metropolis
extension: work is a sum of controlled Hamiltonian changes at successive
phase-space locations. This motivates separate energy functions and
stochastic updates, not an identification of work with the bath-inclusive
system energy change.

The finite derivation computes canonical preparation and all trajectory
weights. It does not require final equilibration or identify arbitrary
Gibbs-preserving updates with the Metropolis algorithm. The original
isolated, full-reservoir, weak-coupling, and Nose-Hoover routes retain their
own assumptions. The ensemble second law, rare low-work contributions, and
finite-sampling limitations remain distinct. Archived primary artifacts and
their hashes are unchanged.

## Finite-Sampling Source Review (2026-08-31)

Re-read original author TeX lines 350-450 and 550-625, with the rendered
manuscript pp. 7 and 9 checked visually. Equation (12) defines sigma squared
as the ensemble variance, not an unrelated reported parameter. The practical
discussion says low-work tails may dominate and require unreasonably many
measurements. The computational discussion also says the exponential-work
estimator converges as the number of simulations tends to infinity.

The reconstruction therefore separates the exact identity from a specified
accuracy, confidence, and sampling budget, and adds a separate consistency
route. Its quantitative IID and finite-exponential-second-moment argument is
a sufficient realization of the convergence input, not an attribution of
that precise theorem or a necessary moment condition to the author.
Constructed two-state Hamiltonian quenches test budget failure, consistency,
correlated repetitions, and selected-dataset accuracy. They are diagnostics,
not examples claimed to appear in the source. Primary artifacts and their
checksums remain unchanged; the preceding 1970-byte provenance note is
preserved verbatim.

## Continuous-Transport Source Review (2026-09-04)

Re-read original author TeX lines 105-348. Equation (3) defines work along
the selected trajectory. The finite-rate ensemble need not be canonical at
the final Hamiltonian. Equations (6)-(8) use canonical initial density,
the unique inverse trajectory, Liouville transport, and the energy difference
on that same trajectory before integration. The full-reservoir extension
uses the combined Hamiltonian and phase space to obtain equation (9), before
the separate weak-coupling and quasistatic comparison.

The Lean reconstruction now uses actual density-weighted measures,
pushforwards, and phase-volume preservation. Integration congruence and
scaling are derived from Mathlib. Hamiltonian-flow existence and its
Liouville realization are not inferred from a label. A continuous Gaussian
phase-space shear checks the mechanism but is not a reconstruction of a
complete equation-(3) switching protocol. A finite unequal-volume example
separates probability normalization from phase-volume preservation. Both are
constructed validation examples, not examples claimed to occur in the paper.
Archived primary artifacts and their checksums are unchanged.

## Hamiltonian-History Source Review (2026-09-04)

Re-read original author TeX lines 124-160 and 197-340. Equation (3) integrates
the Hamiltonian control derivative on the same physical trajectory; the
isolated argument uses Hamiltonian evolution to identify that work with
endpoint energy change before the density-work cancellation. The new local
realization exposes the Hamiltonian differential, actual Hamilton equations,
constant-rate parameter path, integrable time power, and inverse trajectory
endpoints, and derives that work-energy relation.

The constructed oscillator test supplies an actual finite-time Hamiltonian
history, canonical initial measure, and computed endpoint partition
integrals. Its final law differs from final equilibrium by an observable
average, consistent with the paper's finite-rate nonequilibrium distinction.
A frozen linear-Hamiltonian diagnostic retains correct endpoint work without
Hamiltonian motion. Neither constructed example is attributed to the author.
General existence and Liouville preservation are not claimed as consequences
of assigned data; the full-reservoir route retains its own total-work scope.
Primary artifacts and their hashes are unchanged.

## System-Reservoir Work Source Review (2026-09-04)

Re-read original author TeX lines 275-340. The printed decomposition makes
only the system Hamiltonian depend explicitly on the switching parameter.
The combined system is isolated; its Hamiltonian evolution makes that
system-controlled work equal to the full energy difference. Full canonical
initial preparation and the preceding Liouville argument give equation (9).
The later large-reservoir, weak-interaction, and quasistatic comparison are
not prerequisites for the exact combined partition ratio itself.

The new helper encodes the decomposition for the entire control family,
derives actual system control power from the full differential, and retains
all three endpoint energy changes. A constructed finite oscillator pair
checks the canonical subsystem split, actual motion, and nonzero interaction
energy exchange. Its thermodynamic API test still exposes preparation and
measure-preservation obligations. An initial-only energy match diagnostic
rejects a full-family inference. Neither example is attributed to Jarzynski.
The archived PDF and author-source artifacts remain unchanged.

## Full Ensemble and Reduced Sampling Review (2026-09-04)

Re-read the original author TeX lines 275-329. Full canonical initial
preparation is defined using G0, not by independently assigning bare system
and bath Gibbs laws. The exact full partition identity follows from the
combined Hamiltonian argument. The statement that the reduced system samples
the bare Boltzmann factor is separately tied to the large-reservoir and
small-interaction assumptions.

The constructed oscillator client now supplies an actual full Gaussian law,
its normalization, the same volume-preserving quarter-turn, and both endpoint
partition integrals. Public APIs derive the actual work average. Its true
subsystem marginal and a normalized bare-system canonical reference have
different bounded-observable averages. Since control only adds an energy
offset here, the full and bare partition ratios coincide nonetheless; this
does not restore equality of the reduced probability laws. The example tests
the source's logical scope and is not attributed to the author or asserted
to realize a thermodynamic reservoir limit. The original artifacts are unchanged.

## Ordinary Variance and Exponential Sampling Review (2026-09-07)

The complete original author TeX was reread. The discussion following the
Gaussian cumulant formula says that rare low-work values may dominate the
exponential average and make experimental or numerical estimation impractical.
The later numerical paragraph distinguishes eventual convergence from the
number of realizations needed in practice. These are not a theorem that
small ordinary work variance suffices for affordable accuracy.

The independent `WorkSamplingTail` consumer tests that tempting converse,
without importing any paper or production diagnostic. In k_B T units, the
initial two-state energies are zero and log(999999), and the protocol lowers
the excited level by 20. The canonical probability of that state is one
millionth. The same-law work variance is below 1/1000 and the exact work
identity holds, but the independent sampling law misses the rare state with
probability at least 999/1000 at every positive count through 1000. That
event fails both the 25-percent relative exponential test and the free-energy
error test at log(2). The numerical model is not attributed to the paper.
It concerns this estimator and budget, not all estimators or every finite
count. The source sampling interface retains exponential-moment and
independence premises separately from ordinary work moments. No original
source artifact was changed; human semantic review remains pending.
