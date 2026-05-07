# Physicist Quickstart

This is the local onboarding path for the external paper-shape and paper-content
test.  It is not a Lean tutorial; it is the shortest route from a paper claim to
a checked PhysicsLogic benchmark with its argument shape and content boundaries
kept separate.

There are two honest outcomes:

- **Argument-shape benchmark:** Lean records the objects, hypotheses,
  dependencies, derivation theorem, and open source/support boundaries.  The
  paper's computation is not claimed as proved.
- **Content-bearing benchmark:** Lean actually proves or imports theorem content
  for the paper's computation, and the relevant `contentBoundaries` entries are
  classified as `derivedInLean`.

## One Paper Claim

1. Pick one concrete claim from the paper, preferably a theorem, no-go result,
   or bridge step with named assumptions.
2. Locate the reusable substrate first: domain objects live under
   `PhysicsLogic/QFT`, `PhysicsLogic/QuantumInformation`,
   `PhysicsLogic/GeneralRelativity`, `PhysicsLogic/StringTheory`, or another
   physics lane; paper files should not own reusable physics definitions.
3. If the substrate exists, instantiate it with paper-specific data.  If it does
   not, decide whether this benchmark is only argument-shape work or whether the
   missing content will be proved now.  For shape work, add the smallest typed
   support boundary that states the missing map, equation, law, or limit
   clearly.
4. Add a `SupportHeader` for source or mathematical support, and a `ClaimHeader`
   for the paper claim.
5. Write the source theorem with named hypotheses.  Use `sorry` only during a
   draft; the final benchmark must either prove the theorem or expose the open
   step as a typed source/support boundary.
6. Add a top-level derivation theorem with a docstring, visible named
   hypotheses, and named `have` steps that follow the paper argument.
7. Register the result in `readerReconstruction`:
   `argumentChain`, typed `argumentLedger`, `mainConclusionTheorem`,
   `derivationTheorems`, `contentBoundaries`, `theoremInventory`,
   `blockingGaps`, `blockingGapCaptures`, and `requiredLedgers`.
8. In `contentBoundaries`, say which declarations are actually derived in Lean
   and which are supplied parameters, source boundaries, physics assumptions,
   external mathematics, or argument-shape-only compositions.  Do not let a
   theorem that only propagates a supplied paper input masquerade as the
   paper's computation.
9. In the paper coverage docs, classify the result as shape-only or
   content-bearing.  A green audit is not enough for content-bearing status.

## Minimal Pattern

```lean
/-- Paper Section N: visible claim, assumptions, and step correspondence. -/
theorem paperMainDerivation
    (setup : PaperSetup)
    (bridge : PaperBridge setup)
    (h_source : SourceClaimFor AssumptionId.somePaperInput (BridgeLaw bridge)) :
    PaperConclusion setup := by
  have setupStep := setup.someLaw
  have bridgeStep := bridge.toTypedLaw h_source
  have obstructionStep := libraryNoGoTheorem setupStep bridgeStep
  exact obstructionStep
```

## External Encoding Test Protocol

Give this file, `AGENTS.md`, `docs/indexes/papers.md`, and one mature paper
benchmark to a physicist who has not contributed to the repo.  Use
`docs/indexes/external-encoding-test.md` as the run worksheet.  The test
passes for argument-shape usability only if they can encode a new paper claim
and explain which assumptions remain source boundaries without relying on
private project memory.  It passes for content-bearing usability only if they
can also identify or add the theorem content that performs the paper's
computation.

Record:

- the selected paper and claim;
- time to find the relevant substrate;
- declarations added or blocked;
- which source assumptions became typed supports;
- whether the derivation theorem was readable without comments or note fields;
- whether the content-boundary classifications made supplied paper inputs
  visible;
- whether the result is argument-shape only or content-bearing;
- build and audit results.
