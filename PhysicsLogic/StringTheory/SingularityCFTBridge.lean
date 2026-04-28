import PhysicsLogic.StringTheory.GeometricSingularities
import PhysicsLogic.QFT.CFT.TwoDimensional.ConformalManifolds
import PhysicsLogic.QFT.CFT.TwoDimensional.DefectsOrbifolds
import PhysicsLogic.QFT.CFT.TwoDimensional.SigmaModels

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-!
The old Section 19 singularity/CFT bridge layer exported records whose fields
paired a string-theory package with a two-dimensional CFT package.  Those
records did not derive orbifold, DSLST, Liouville, or conifold content; they
only repackaged existing assumptions under bridge names.

The active Section 19 substrate remains in `GeometricSingularities.lean` and in
the shared two-dimensional CFT modules imported above.  This module intentionally
keeps the historical import path without exporting bridge structures or
theorem-shaped package delegations.  A future singularity/CFT dictionary should
land as concrete formulas or theorem-bearing functorial structure in the
underlying lanes.
-/

end PhysicsLogic.StringTheory
