# Section 24: Strings from ${\cal N}=4$ SYM II: mirror TBA and the quantum spectral curve

- Status: extraction complete; physics-interface hardening in progress
- Source page start: 573
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/StringTheory/AdS5MirrorTBAQSC.lean`

## Reading Summary
- Introduces the mirror model by double Wick rotation of AdS5xS5 magnons and
  motivates finite-volume spectra from mirror thermal observables.
- Derives one-species TBA, then excited-state quantization via zeros of
  `1+exp(-zeta)`, and generalizes to nested mirror Bethe-Yang systems.
- Classifies mirror Bethe strings (`bullet_n`, `oplus/ominus`, `n|yw`,
  `n|w`) and formulates coupled mirror-TBA equations with kernel/scattering
  data and fermionic chemical-potential signs.
- Rewrites mirror TBA into the T-hook Y-system and Hirota `T`-system,
  including analyticity-strip and branch-cut structure.
- Develops finite-volume excited-state energies and asymptotic conditions,
  including wrapping corrections and Konishi weak-coupling checks.
- Reformulates the spectral problem as the `Pmu` quantum spectral curve,
  with monodromy constraints, asymptotic power laws, weak-coupling Baxter
  reduction, and small-spin expansion logic.

## Candidate Formalization Units
- `MirrorDoubleWickData`
- `MirrorMagnonDispersionData`
- `OneSpeciesMirrorTBAData`
- `MirrorExcitedStateTBAData`
- `MirrorBetheYangFactorizationData`
- `MirrorBetheStringData`
- `MirrorMultiSpeciesTBAData`
- `MirrorYSystemData`
- `FiniteVolumeMirrorEnergyData`
- `KonishiWrappingData`
- `QuantumSpectralCurvePMuData`
- `PMuAsymptoticData`
- `WeakCouplingBaxterData`
- `SmallSpinExpansionData`

## Formalization Progress
- Implemented in `PhysicsLogic/StringTheory/AdS5MirrorTBAQSC.lean` with the
  listed equations carried as fields on law-bearing data structures and the
  mirror Bethe-string families represented by typed table labels rather than
  source-claim placeholders.
- Physics-interface hardening pass:
  retired the detached `*Package` Prop exports while preserving the
  double-Wick, mirror dispersion, one- and multi-species TBA, excited-state
  quantization, Bethe-Yang, Bethe-string, Y-system/Hirota, finite-volume,
  Konishi, `Pmu`, weak-coupling Baxter, and small-spin equations in the
  corresponding typed structures.
- The Y-system/Hirota interface now uses the source T-hook and Hirota index
  regions directly (`MirrorYSystemTHookIndex` and `MirrorHirotaTHookIndex`)
  instead of a supplied `tHookIndex : ℤ → ℤ → Prop` field.
- The Bethe-string interface now exposes the level-I `bullet_n`, level-II
  `oplus/ominus`, mixed level-II/III `n|yw`, and level-III `n|w` families as
  typed labels with named equality laws.

## Source/Support Boundaries
- No active source/support-boundary declarations. The section remains a formula and
  typed-label substrate: source equations are represented as structure laws,
  and later paper-facing uses should introduce concrete Bethe-string
  spectral-parameter maps, kernels, scattering phases, documented theorems, or
  explicit shared source/support boundaries only when a paper benchmark actually consumes
  them.

## Subsections
- [x] 24.1 Mirror model and thermodynamic Bethe ansatz (p.573)
- [x] 24.2 Bethe strings of the mirror model (p.577)
- [x] 24.3 Mirror TBA (p.580)
- [x] 24.4 The $Y$-system (p.582)
- [x] 24.5 Excited states in finite volume and asymptotic conditions (p.585)
- [x] 24.6 The Konishi operator and wrapping corrections (p.588)
- [x] 24.7 The quantum spectral curve (p.591)
- [x] 24.8 Asymptotic conditions for the ${\bf P}\mu $-system (p.596)
- [x] 24.9 String spectrum from the quantum spectral curve (p.599)

## Subsubsections
- [x] 24.1.1 The case of one particle type (p.573)
- [x] 24.1.2 Excited states (p.575)
- [x] 24.1.3 TBA from Bethe-Yang equations (p.576)
- [x] 24.7.1 Hirota system in the ${\cal T}$-gauge (p.591)
- [x] 24.7.2 ${\bf T}$-gauge (p.592)
- [x] 24.7.3 ${\mathbb T}$-gauge (p.593)
- [x] 24.7.4 The ${\bf P}\mu $-system (p.594)
- [x] 24.9.1 Weak coupling limit (p.599)
- [x] 24.9.2 Small spin expansion (p.600)
- [x] 24.9.3 Konishi at strong coupling (p.602)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Source/support boundaries triaged for typed Lean migration
