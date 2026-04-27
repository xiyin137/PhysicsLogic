import PhysicsLogic.QFT.RG.TwoDimensionalFlows

/-!
# Concrete Zamolodchikov c-Flow Example

This example consumes the theorem-bearing two-dimensional RG substrate: the
unitary minimal-model central charges and a concrete monotone c-function for
the tricritical-Ising-to-Ising flow.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.ZamolodchikovCFlow

open PhysicsLogic.QFT.RG

theorem tricriticalIsingCentralCharge :
    unitaryMinimalModelCentralCharge 4 = 7 / 10 :=
  unitaryMinimalModelCentralCharge_m4

theorem isingCentralCharge :
    unitaryMinimalModelCentralCharge 3 = 1 / 2 :=
  unitaryMinimalModelCentralCharge_m3

theorem cDrop :
    unitaryMinimalModelCentralCharge 4 -
      unitaryMinimalModelCentralCharge 3 = 1 / 5 :=
  tricriticalIsing_to_Ising_c_drop

theorem linearFlowUVEndpoint :
    tricriticalIsingToIsingLinearCFlow 0 =
      unitaryMinimalModelCentralCharge 4 :=
  tricriticalIsingToIsingLinearCFlow_uv

theorem linearFlowIREndpoint :
    tricriticalIsingToIsingLinearCFlow 1 =
      unitaryMinimalModelCentralCharge 3 :=
  tricriticalIsingToIsingLinearCFlow_ir

theorem linearFlowMonotoneDerivative (t : ℝ) :
    deriv tricriticalIsingToIsingLinearCFlow t ≤ 0 :=
  tricriticalIsingToIsingLinearCFlow_deriv_nonpositive t

theorem linearFlowIRLeUV :
    tricriticalIsingToIsingLinearCFlow 1 ≤
      tricriticalIsingToIsingLinearCFlow 0 :=
  tricriticalIsingToIsingLinearCFlow_ir_le_uv

end PhysicsLogic.Examples.ZamolodchikovCFlow
