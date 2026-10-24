import PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting

open PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting

example (couplingOrder : Nat -> Int) (loopOrder : Int) (vertices : List Nat) :
    momentumOrder couplingOrder loopOrder vertices =
      (vertices.map (fun n => couplingOrder n + 2 * (n : Int))).sum +
        loopOrder * ((vertices.length - 1 : Nat) : Int) := rfl

example : momentumOrder (fun _ => 0) 1 [0, 0, 0] = 2 := by
  norm_num [momentumOrder]

example : momentumOrder (fun n => -((n : Int) + 1)) 1 [0, 0, 0] = -1 := by
  norm_num [momentumOrder]

example : momentumOrder (fun n => -((n : Int) + 1)) 1 [0, 1, 0] = 0 := by
  norm_num [momentumOrder]

example : momentumOrder (fun n => -((n : Int) + 1)) 1 [0, 2, 0] = 1 := by
  norm_num [momentumOrder]

-- Changing only the loop exponent destroys the leading bubble degeneracy.
example : momentumOrder (fun n => -((n : Int) + 1)) 2 [0] = -1 ∧
    momentumOrder (fun n => -((n : Int) + 1)) 2 [0, 0] = 0 := by
  norm_num [momentumOrder]
