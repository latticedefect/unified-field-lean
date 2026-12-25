import Vendor.Whole.Dec25.PictureJoins.InnerHorizon
import Vendor.Whole.Dec25.PictureJoins.EpochCurve
import Vendor.Whole.Dec25.PictureJoins.PlaneWidth
import Vendor.Whole.Dec25.PictureJoins.PriceMap
import Vendor.Whole.Dec25.PictureJoins.WalkRatio

/-! Axioms of `Vendor/Whole/Dec25/PictureJoins`: the inner horizon and the Wilson factor; the epoch's curve; the width of
OpenAI's price and of Alpöge's; the Brandt walk's gap in the transfer operator's definition; the map from
OpenAI's price to Alpöge's. -/

#print axioms RH.PictureJoins.inner_omega_eq_mul_outer
#print axioms RH.PictureJoins.inner_omega_eq_spin
#print axioms RH.PictureJoins.inner_omega_eq_wilson
#print axioms RH.PictureJoins.tension_eq_neg_log_inner_omega
#print axioms RH.PictureJoins.outer_omega_eq_wilson_div
#print axioms RH.PictureJoins.freyAB_self_eq_cn
#print axioms RH.PictureJoins.schwarzschild_frey_eq_cn_one
#print axioms RH.PictureJoins.schwarzschild_epoch_eq_cn_one
#print axioms RH.PictureJoins.aux_weier_eq_cn_one
#print axioms RH.PictureJoins.schwarzschild_epoch_rank_zero
#print axioms RH.PictureJoins.schwarzschild_epoch_order_zero
#print axioms RH.PictureJoins.epoch_isElliptic
#print axioms RH.PictureJoins.epoch_order_eq_rank
#print axioms RH.PictureJoins.angular_eq_map_circlePt
#print axioms RH.PictureJoins.integral_angular_eq
#print axioms RH.PictureJoins.width_eq_w844658
#print axioms RH.PictureJoins.width_eq_w844658_of_fintype
#print axioms RH.PictureJoins.w830936_shared_eq_label_cost
#print axioms RH.PictureJoins.halfStep_hasRatio
#print axioms RH.PictureJoins.halfStep_cluster
#print axioms RH.PictureJoins.brandt_hasRatio_every_level
#print axioms RH.PictureJoins.brandt_cluster_every_level
#print axioms RH.PictureJoins.brandt_hasRatio_every_level_supplied
#print axioms RH.PictureJoins.brandt_cluster_every_level_supplied
#print axioms RH.PictureJoins.toV412880
#print axioms RH.PictureJoins.toV412880_d
#print axioms RH.PictureJoins.toFlat
#print axioms RH.PictureJoins.toFlat_homogeneous
#print axioms RH.PictureJoins.toFlat_val_shared
#print axioms RH.PictureJoins.toFlat_val_shared_eq_w844658
#print axioms RH.PictureJoins.toFlatOf_homogeneous
#print axioms RH.PictureJoins.exists_flat_homogeneous_of_openai
#print axioms RH.PictureJoins.exists_coldPrice_productFormula_toFlat_homogeneous
#print axioms RH.PictureJoins.exists_flat_homogeneous_of_openai_over
