import PhysicsLogic.StringTheory.AdS3CFT2
import PhysicsLogic.QFT.CFT.TwoDimensional.ConformalManifolds
import PhysicsLogic.QFT.CFT.TwoDimensional.CurrentAlgebras

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-!
Section 22 formerly carried a large cross-lane bridge layer here.  That layer
mostly restated string-side and CFT-side package predicates as new record
packages, so it made the declaration inventory look richer without proving new
AdS3/CFT2 content.

The active theorem/data substrate now lives in `AdS3CFT2.lean` and in the
shared two-dimensional CFT modules imported above.  This file is intentionally
only an import boundary for code that used the old module path.  New AdS3/CFT2
work must add formulas or theorems to the underlying lanes, not rebuild a
paper-flavored bridge vocabulary here.
-/

end PhysicsLogic.StringTheory
