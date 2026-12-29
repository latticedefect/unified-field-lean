import Vendor.Whole.Dec28.HopfLink.LightLink
import Vendor.Whole.Dec28.HopfLink.WholeNumber
import Vendor.Whole.Dec28.HopfLink.Rings
import Vendor.Whole.Dec28.HopfLink.Frames
import Vendor.Whole.Dec28.HopfLink.CountRings

/-! The axioms of the linking of Hopf's circles (`RH.HopfLink`). -/

#print axioms RH.HopfLink.hopf_linked
#print axioms RH.HopfLink.disc_edge
#print axioms RH.HopfLink.hopf_disc_once
#print axioms RH.HopfLink.flux_div
#print axioms RH.HopfLink.deform
#print axioms RH.HopfLink.G_le
#print axioms RH.HopfLink.pf_identity
#print axioms RH.HopfLink.pf_sq
#print axioms RH.HopfLink.line_integral
#print axioms RH.HopfLink.family
#print axioms RH.HopfLink.hopf_gauss
#print axioms RH.HopfLink.hopf_linked_once
#print axioms RH.HopfLink.light_hand_is_linking
#print axioms RH.HopfLink.handM_link
#print axioms RH.HopfLink.curl_Apot
#print axioms RH.HopfLink.normSq_Gs
#print axioms RH.HopfLink.string_moves
#print axioms RH.HopfLink.winding
#print axioms RH.HopfLink.exists_free
#print axioms RH.HopfLink.dirac_string
#print axioms RH.HopfLink.circ_deriv
#print axioms RH.HopfLink.gauss_whole
#print axioms RH.HopfLink.gaussLink_symm
#print axioms RH.HopfLink.wires_exact
#print axioms RH.HopfLink.two_wires
#print axioms RH.HopfLink.near
#print axioms RH.HopfLink.link_const
#print axioms RH.HopfLink.Crossing.value
#print axioms RH.HopfLink.Crossing.rest_limit
#print axioms RH.HopfLink.Crossing.jump
#print axioms RH.HopfLink.Crossing.jump_one
#print axioms RH.HopfLink.rings_cross
#print axioms RH.HopfLink.rings_apart
#print axioms RH.HopfLink.rings_linked
#print axioms RH.HopfLink.LPair.link_avg
#print axioms RH.HopfLink.LPair.gauss_whole_corners
#print axioms RH.HopfLink.link_close
#print axioms RH.HopfLink.link_homotopy
#print axioms RH.HopfLink.rounded_smooth
#print axioms RH.HopfLink.CornerCrossing.corner_jump
#print axioms RH.HopfLink.CornerCrossing.corner_jump_one
#print axioms RH.HopfLink.arm
#print axioms RH.HopfLink.CornerPass.jump_agree
#print axioms RH.HopfLink.CornerPass.jump_differ
#print axioms RH.HopfLink.CornerPass.corner_half
#print axioms RH.HopfLink.shapes_linked
#print axioms RH.HopfLink.shapes_apart
#print axioms RH.HopfLink.squares_cross
#print axioms RH.HopfLink.squares_jump
#print axioms RH.HopfLink.tip_through
#print axioms RH.HopfLink.tip_jump
#print axioms RH.HopfLink.tip_brush
#print axioms RH.HopfLink.brush_jump
#print axioms RH.HopfLink.link_press
#print axioms RH.HopfLink.crossing_half
#print axioms RH.HopfLink.count_in
#print axioms RH.HopfLink.Drawing.crossing_count
#print axioms RH.HopfLink.lifted
#print axioms RH.HopfLink.Drawing.signs_cancel
#print axioms RH.HopfLink.Drawing.over_count
#print axioms RH.HopfLink.Drawing.even_crossings
#print axioms RH.HopfLink.rings_count
#print axioms RH.HopfLink.squares_count
