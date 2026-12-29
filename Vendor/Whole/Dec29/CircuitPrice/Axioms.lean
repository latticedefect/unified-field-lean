import Vendor.Whole.Dec29.CircuitPrice.Gates
import Vendor.Whole.Dec29.CircuitPrice.Pairs
import Vendor.Whole.Dec29.CircuitPrice.Swap
import Vendor.Whole.Dec29.CircuitPrice.UnitarySwap
import Vendor.Whole.Dec29.CircuitPrice.Teleport

#print axioms RH.CircuitPrice.code_eq_layer
#print axioms RH.CircuitPrice.layer_pure
#print axioms RH.CircuitPrice.price_layer_le
#print axioms RH.CircuitPrice.relay_pure
#print axioms RH.CircuitPrice.act_two_eq
#print axioms RH.CircuitPrice.price_two_le
#print axioms RH.CircuitPrice.price_two_le_width
#print axioms RH.CircuitPrice.price_gate_le
#print axioms RH.CircuitPrice.price_run_le
#print axioms RH.CircuitPrice.price_le_cost
#print axioms RH.CircuitPrice.cost_width_eq_length
#print axioms RH.CircuitPrice.cold_run_le
#print axioms RH.CircuitPrice.price_bell
#print axioms RH.CircuitPrice.price_bell_width
#print axioms RH.CircuitPrice.act_hadamardOn
#print axioms RH.CircuitPrice.act_two_apply
#print axioms RH.CircuitPrice.run_bell
#print axioms RH.CircuitPrice.bell_attains
#print axioms RH.CircuitPrice.bell_needs_length
#print axioms RH.CircuitPrice.exists_cold_bell
#print axioms RH.CircuitPrice.no_bell_from_layers
#print axioms RH.CircuitPrice.Pairs.price_bells
#print axioms RH.CircuitPrice.Pairs.price_bells_width
#print axioms RH.CircuitPrice.Pairs.bells_need_cost
#print axioms RH.CircuitPrice.Pairs.bells_need_length
#print axioms RH.CircuitPrice.Pairs.pairs_across
#print axioms RH.CircuitPrice.Pairs.exists_cold_bells
#print axioms RH.CircuitPrice.val_wire_self
#print axioms RH.CircuitPrice.swap_cost_zero
#print axioms RH.CircuitPrice.run_swap
#print axioms RH.CircuitPrice.price_swap
#print axioms RH.CircuitPrice.wire_triangle_of_swap
#print axioms RH.CircuitPrice.wire_triangle_openai
#print axioms RH.CircuitPrice.width_triangle_of_swap
#print axioms RH.CircuitPrice.act_hadamardOn_apply
#print axioms RH.CircuitPrice.step_cnot
#print axioms RH.CircuitPrice.step_hadamard
#print axioms RH.CircuitPrice.step_correct_x
#print axioms RH.CircuitPrice.step_correct_z
#print axioms RH.CircuitPrice.run_unitary_swap
#print axioms RH.CircuitPrice.unitary_swap_cost
#print axioms RH.CircuitPrice.unitary_swap_cost_site
#print axioms RH.CircuitPrice.price_long_pair
#print axioms RH.CircuitPrice.price_unitary_swap
#print axioms RH.CircuitPrice.val_mul_le
#print axioms RH.CircuitPrice.price_bellInd
#print axioms RH.CircuitPrice.tele_step_cnot
#print axioms RH.CircuitPrice.tele_step_hadamard
#print axioms RH.CircuitPrice.tele_step_x
#print axioms RH.CircuitPrice.tele_step_z
#print axioms RH.CircuitPrice.run_teleport
#print axioms RH.CircuitPrice.price_teleport
#print axioms RH.CircuitPrice.price_teleport_three
