# Deprecated Material

This directory preserves earlier PhysicsLogic experiments that are not part of
the active library.

## Layout

- `legacy-lean/PhysicsLogic/`: the former broad domain hierarchy, including the
  global assumption registry, proof-carrying framework structures, and paper
  attempts that predate the paper-first acceptance criteria.
- `legacy-docs/`: plans, generated assumption reports, and string-book
  extraction notes tied to that hierarchy.
- `paper-formalizations/`: paper-first formalizations retired from the active
  benchmark lane, together with their source maps, coverage proofs, and target
  documents. These files preserve substantially developed work but are not
  active library commitments.
- `paper-controls/`: superseded controls that assigned residuals or outcomes
  without realizing the underlying physics. The Stanley scalar critical-limit
  readout is retained only as history; the active module now uses actual
  free-energy functions, derivatives, and limits.
- `paradigm-prototypes/`: neutral abstractions removed after paper-client and
  primary-source audits showed that their advertised generality was not yet
  earned. Narrow independently grounded fragments may continue under new
  active module names. Current examples include the retired generic
  coupling/saddle contexts and the ungrounded agent-level epistemic-position
  vocabulary. The horizon-observation prototype is retained here because no
  active primary paper earned its bounded-region/global-world contract. The
  former cross-domain `DomainAdapters` bundle is also here:
  its density and single-sky wrappers only renamed existing neutral contexts
  while coupling otherwise unrelated clients.

## Status

Deprecated files are archival source material:

- they are outside the `PhysicsLogic/` package tree;
- they are not imported by `PhysicsLogic.lean`;
- they are not active build or policy targets;
- their historical import paths are intentionally not maintained;
- they must not be imported back into active modules wholesale.

Ideas may be recovered only after comparison with original primary papers and
re-expression under the current rules: proposition-valued semantics, explicit
theorem hypotheses, no proof-carrying assumption wrappers, and reuse justified
by at least two independent paper formalizations.

The active source of truth is `PhysicsLogic/`, together with `docs/architecture/`
and `docs/targets/`.
