-- ModularPhysics/Core/QFT/RG.lean
-- Re-exports all RG modules

import PhysicsLogic.QFT.RG.Basic
import PhysicsLogic.QFT.RG.WilsonianRG
import PhysicsLogic.QFT.RG.GellMannLow
import PhysicsLogic.QFT.RG.EffectiveAction
import PhysicsLogic.QFT.RG.TwoDimensionalFlows
import PhysicsLogic.QFT.RG.WilsonianEffectiveAction

namespace PhysicsLogic.QFT.RG

/-!
# Renormalization Group

This module collects the renormalization group formalism:

- `Basic`: Fundamental concepts (scales, operators, beta functions, fixed points)
- `WilsonianRG`: Wilsonian effective action, exact RG, Polchinski equation
- `GellMannLow`: Perturbative RG, Callan-Symanzik, running couplings
- `EffectiveAction`: 1PI effective action, effective potential, Coleman-Weinberg
- `WilsonianEffectiveAction`: nonperturbative Wilsonian effective actions
  derived from microscopic theories by coarse graining
-/

end PhysicsLogic.QFT.RG
