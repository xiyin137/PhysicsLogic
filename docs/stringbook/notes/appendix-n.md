# Appendix N: Supergravity

- Status: reading extraction retained; theorem-bearing 11D count implemented
- Source page start: 779
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/GeneralRelativity/Supergravity.lean`, `PhysicsLogic/StringTheory/Backgrounds.lean`

## Reading Summary
- Introduces spinors in curved space via frame fields, curved gamma matrices, and spin connection compatibility with Levi-Civita geometry.
- Summarizes 11D supergravity field content (`e`, `C_3`, gravitino), local supersymmetry transformations, and the canonical 2-derivative action including the Chern-Simons term.
- Reviews type IIA/IIB supergravity field content and (pseudo-)actions in string frame, modified RR field strengths, and the IIB five-form self-duality constraint.
- Describes type I supergravity field content, Green-Schwarz-modified `H`-flux definition, gauge variation structure, and anomaly-cancellation requirements.
- Summarizes 4D `${\cal N}=2` supergravity couplings: special-Kahler vector-multiplet geometry, quaternionic-Kahler hypermultiplet geometry, gauging data, and scalar potential structure.
- Summarizes 4D `${\cal N}=1` supergravity couplings: Kahler target geometry, holomorphic Killing vectors/moment maps, gauge-kinetic constraints, and scalar potential decomposition.

## Candidate Formalization Units
- `MasslessSupergravityMultipletDof` and
  `elevenDMasslessSupergravityDof`: field-content data for the massless
  eleven-dimensional supergravity multiplet, including the SO(9) transverse
  little group and the real spinor size used in the gravitino count.
- Curved-spinor geometry, type-II form relations, type-I Green-Schwarz flux,
  special-Kahler geometry, quaternionic-Kahler geometry, and gauged-potential
  packages remain reading targets.  They should not return as source-claim
  package records; each needs typed differential-geometric substrate or a
  concrete theorem-bearing example.

## Source/Support Boundaries
- No active source/support boundary IDs are maintained for Appendix N package summaries.
  The old source-claim wrappers were retired because they did not provide
  derived physics content.

## Current Formalization Mapping
- Implemented in `PhysicsLogic/GeneralRelativity/Supergravity.lean`:
  `elevenDMasslessSupergravityDof`,
  `elevenD_graviton_physicalDof`,
  `elevenD_threeForm_physicalDof`,
  `elevenD_gravitino_physicalDof`,
  `elevenD_bosonic_physicalDof`,
  `elevenD_supergravity_bose_fermi_balance`, and
  `elevenD_supergravity_total_physicalDof`.

## Subsections
- [ ] N.1 Spinor fields in curved space (p.779)
- [x] N.2 11-dimensional supergravity (p.779)
- [ ] N.3 Type II supergravity (p.780)
- [ ] N.4 Type I supergravity (p.783)
- [ ] N.5 4D ${\cal N}=2$ supergravity (p.784)
- [ ] N.6 4D ${\cal N}=1$ supergravity (p.787)

## Subsubsections
- [ ] N.5.1 Special K\"ahler geometry (p.785)
- [ ] N.5.2 Quaternionic-K\"ahler geometry (p.786)
- [ ] N.5.3 Recipes for gauging (p.787)

## Extraction Checklist
- [x] Multiplet degree-of-freedom definitions and equations captured
- [ ] Remaining geometric/form/action equations require typed substrate
- [x] Dependency chain to prior sections identified
- [x] Multiplet Lean declarations implemented
- [ ] Remaining candidates deliberately not mapped to active source/support boundaries
