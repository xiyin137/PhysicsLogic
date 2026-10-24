# Noether 1918 Primary Source

Emmy Noether, *Invariante Variationsprobleme*, Nachrichten von der
Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische
Klasse (1918), 235-257.

## Archived File

- `noether-1918.pdf`: the original German article digitized by the Göttingen
  State and University Library.

## Download Locations

- Article record: `https://eudml.org/doc/59024`
- Göttingen record:
  `https://gdz.sub.uni-goettingen.de/dms/resolveppn/?PPN=GDZPPN00250510X`
- Article PDF:
  `https://gdz.sub.uni-goettingen.de/download/pdf/PPN252457811_1918/LOG_0022.pdf`

## Checksum

```text
19b5b5069c564f5f651ff78ba99bf96a0448dd3882f72dbfeb3c984a3f45a1c1  noether-1918.pdf
```

The article is used for the conditional relation from variational invariance
to conservation identities. The mathematical derivation remains external to
the philosophy layer.

## Symmetry-Role Review

The 2026-08-31 review visually rechecked the original opening p. 235
(PDF page 2, after the digitization cover). Noether distinguishes
variational problems from arbitrary differential equations admitting a
Lie group. The selected philosophy adapter now records only variational
invariance and on-shell conservation. It no longer invents a physical
transformation, state action, observable, or selected vacuum family.

An independent mechanics client tests the distinction with free and damped
translation-covariant motion. Its bare and time-weighted kinetic functions
give different canonical momenta. This is a constructed one-time-variable
first-integral diagnostic, not a worked example attributed to Noether or
her separate multidimensional conservation interpretation. The original
PDF is unchanged.

## Coordinate-Current Review

The original pp. 239, 241-242, and 245 (including footnote 1) were visually
rechecked. Equation (9) corrects the dependent-variable transformation by
subtracting the induced coordinate change. Equation (12) constructs
`B = A - f delta x`; equation (13) pairs the same Euler expressions with
the corrected finite-generator variations. On p. 245, setting `psi_i = 0`
gives the divergence equations. Footnote 1 separately permits `psi_i = T_i`
and gives sourceful balance, not zero divergence. Page 239 calls the
multidimensional divergence equations conservation laws; no global constant
charge without integration and boundary assumptions is inferred here.

`FiniteCurrents.lean` uses actual coordinate derivatives and history-dependent
fields for these steps. Its kinetic counterexamples and the independent
two-dimensional free-scalar client are constructed diagnostics, not worked
examples claimed to appear in the source. The PDF and checksum are unchanged.
