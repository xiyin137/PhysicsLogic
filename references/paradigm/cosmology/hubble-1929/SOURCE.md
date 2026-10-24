# Hubble 1929 Primary Source

Edwin Hubble, "A Relation between Distance and Radial Velocity among
Extra-Galactic Nebulae," *Proceedings of the National Academy of Sciences of
the United States of America* **15** (1929), 168-173.

## Archived Files

- `hubble-1929-original.pdf`: the six original PNAS pages containing the
  complete article.
- `hubble-1929-ocr.txt`: searchable OCR of those pages.

No author TeX exists for this 1929 paper. The original article is the
authoritative parsing source.

## Source Location

- DOI: `https://doi.org/10.1073/pnas.15.3.168`
- PubMed Central record: `https://pmc.ncbi.nlm.nih.gov/articles/PMC522427/`
- Internet Archive scan used for the stable local PDF and OCR:
  `https://archive.org/details/B-001-001-868`

The PDF preserves journal pages 168-173. The article begins partway down page
168 after the conclusion of the preceding PNAS paper.

## Checksums

```text
bc98cc36e172a76db65988d813510c1fe34b7ba2ea15ccefa2ef413cd6499ba2  hubble-1929-original.pdf
39b4f04283ac4cad333c904a16a55fc6e04103b3ea5dbef5bab85aef4ee22e6d  hubble-1929-ocr.txt
```

The formalization retains Hubble's own scope: a roughly linear relation over
a restricted distance range, substantial distance uncertainty and peculiar
motions, a request for more distant data, and only the possibility of a de
Sitter interpretation.

## Observer-Correction Source Audit

The original scans of pp. 170-172, including both tables and the Figure 1
description, were checked directly. The p. 170 Cartesian solar coefficients
enter as a reflex contribution: Table 2's NGC 278 values reproduce its
distance by `(650-(-110))/500=1.52`. For NGC 404, `v=-25` and `v_s=-65`
give the corrected central value `+40 km/s`; its distance entry is blank.
The qualitative relative-peculiar-motion argument needs a chosen distance
and cannot mean a residual necessarily exceeding `K*r` just because `v<0`.
The Lean tolerance used to quantify relative smallness is a reconstructed
conditional input, not a reported error bound.

The 24-object, 9-group, and adopted solar solutions have different printed
apex reports. The Cartesian central values do not have squared norms equal
to the corresponding printed speed squares. They are retained as reports,
without imposing joint exactness or deciding how to repair the discrepancy.
No group membership list, full set of sky coordinates, or precise fitting
algorithm is supplied by the original article.

## Distance-Scale Dependence Reading

The original pp. 168-171 were reread. Page 168 states that the numerical
distance scale depends on the Cepheid period-luminosity zero point; the other
criteria only check the order of the distances. Page 170 uses rK plus the
angular solar-reflex terms as the velocity model. The individual and grouped
fits reuse the observations, with separate reductions and solar solutions.
Their agreement is not independent validation of an absolute distance scale.

The formal refinement constructs actual distance and coefficient families:
r'=lambda*r and K'=K/lambda preserve the radial readout and its computed
residual at fixed velocity data and solar solution. All three reported
coefficient/solar selections retain their own family. This is a radial-fit
identity, not a claim that all rescalings remain compatible with independently
supplied stellar distance calibration or with a recomputed grouping algorithm.

An exact nonzero reference-distance constraint removes this particular scale
freedom. The positive-distance and scale-floor error inequalities in Lean are
sufficient conditional reconstructions, not quoted error budgets or a new
Cepheid calibration. Other statistical and systematic uncertainties remain.
The two-object positive-distance/noisy-residual control is a diagnostic, not
the published dataset or a revised value of the Hubble constant. The original
PDF and OCR checksums are unchanged.

## Shared Radial-Data Extraction

The source-grounded equation-of-condition reading now supplies an exact
adapter to common numerical radial data. Its solar-reflex entry is the
selected Cartesian projection at each object's actual right ascension and
declination. The coefficient is prescribed; the adapter neither reconstructs
a least-squares fit nor changes the grouping or adopted solar solution.

The common API proves radial-product, residual, and fixed-weight loss
identities. Its nonvacuous scale comparison requires nonempty finite
positive-distance data. It does not make all rescalings consistent with the
independent stellar distance scale, or identify this empirical argument with
Lemaitre's expanding-metric interpretation. The original PDF and OCR remain
unchanged; the separate three-object consumer is synthetic, not source data.

## Complete Calibration Review, 2026-09-06

The original six-page article was reread, with direct visual inspection of
pp. 168, 170, and 173. The selected argument joins the absolute-scale input,
the angular solar-reflex equation, finite radial residuals, and the source's
restriction of its empirical and cosmological conclusions. The individual
and grouped solutions reuse the data and do not independently calibrate the
Cepheid zero point. The full source adapter remains separately inspectable;
its possibility and non-establishment predicates are explicit interpretation
inputs, not deductions from the fit.

The Lean refinement derives a positive scale floor from a distance-anchor
error strictly smaller than the positive reference distance. Its coefficient
bound has denominator reference distance minus error. These are sufficient
conditional inequalities, not Hubble's probable-error calculation. A
three-object positive-distance control keeps the fixed-weight residual loss
unchanged while permitting unbounded coefficients when that error budget
reaches the anchor distance. Another control permits two coefficients under
a smaller nonzero error. Neither replaces the independent stellar
calibration, varies a grouping algorithm, reconstructs the catalog fit, or
establishes a cosmological model. Original PDF and OCR bytes are unchanged.

## Joint Solar-Coefficient Inference, 2026-09-08

The original p. 170 was re-read directly and visually. Its equation fits K
together with X, Y, and Z, using each nebula's right ascension and declination.
The discussion of poorly distributed material and the Virgo objects' common
peculiar motion does not supply an exact identifiability theorem or a fully
specified fitting algorithm. The preceding absolute-scale diagnostic kept the
solar solution fixed; it did not address this additional joint-fit question.

The new Lean consequences use the same angular equation. Antipodal directions
cancel the solar projection in a sum; equal directions at distinct distances
cancel it in a difference. Both decoders retain peculiar residuals. Separate
bounds on two residuals give a coefficient interval. A projection-correlated
synthetic sample has distinct directions and distances yet retains every
residual at two different coefficients, without rescaling distances. Another
synthetic sample attains the nonzero-residual bound and admits another
coefficient with zero residuals under the same allowed errors. These are diagnostics of
the equation, not Hubble's reported probable errors, a rank assessment of his
24-object catalog, or claims that his historical coefficient was not
identifiable. No physical definition or primary reference artifact was changed.
