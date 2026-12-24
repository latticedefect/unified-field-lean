import Vendor.Whole.Dec23.RotorGap.TorusGap

/-! The axioms of every theorem of `Vendor/Whole/Dec23/RotorGap/`. -/

-- SignCone
#print axioms RH.RotorGap.sg_mul
#print axioms RH.RotorGap.sg_cases
#print axioms RH.RotorGap.sg_mul_self
#print axioms RH.RotorGap.chi_mul
#print axioms RH.RotorGap.sum_chi_nonneg
#print axioms RH.RotorGap.Pos.sum_nonneg
#print axioms RH.RotorGap.Pos.congr
#print axioms RH.RotorGap.pos_const
#print axioms RH.RotorGap.pos_sg
#print axioms RH.RotorGap.Pos.add
#print axioms RH.RotorGap.Pos.mul
#print axioms RH.RotorGap.pos_sum
#print axioms RH.RotorGap.pos_prod
#print axioms RH.RotorGap.exp_sign
#print axioms RH.RotorGap.pos_exp
#print axioms RH.RotorGap.pos_exp_sub_one
#print axioms RH.RotorGap.pos_exp_signE
#print axioms RH.RotorGap.pos_crossE
#print axioms RH.RotorGap.signE_split
#print axioms RH.RotorGap.pos_pairW
#print axioms RH.RotorGap.two_copies
#print axioms RH.RotorGap.mul_mem_Cst
#print axioms RH.RotorGap.sum_Cst
#print axioms RH.RotorGap.two_copies_sum
#print axioms RH.RotorGap.cutA_nonneg
#print axioms RH.RotorGap.sign_mono
#print axioms RH.RotorGap.pos_exp_crossE
#print axioms RH.RotorGap.exp_tangent
#print axioms RH.RotorGap.tied_bound
#print axioms RH.RotorGap.sign_lieb
#print axioms RH.RotorGap.sign_nonneg
#print axioms RH.RotorGap.Zs_one_pos
-- Splice
#print axioms RH.RotorGap.continuous_splice
#print axioms RH.RotorGap.continuous_splice_right
#print axioms RH.RotorGap.splice_splice
#print axioms RH.RotorGap.map_splice
#print axioms RH.RotorGap.integral_splice
#print axioms RH.RotorGap.continuous_integral_splice
#print axioms RH.RotorGap.comp_turn
#print axioms RH.RotorGap.measurePreserving_turn
#print axioms RH.RotorGap.rotor_ext
#print axioms RH.RotorGap.continuous_turn
#print axioms RH.RotorGap.turn_zero
#print axioms RH.RotorGap.twist_zero
#print axioms RH.RotorGap.continuous_twist
#print axioms RH.RotorGap.measurePreserving_twist
#print axioms RH.RotorGap.integral_twist
#print axioms RH.RotorGap.splice_twist
#print axioms RH.RotorGap.hasDerivAt_comp_turn
#print axioms RH.RotorGap.ibp
-- Ward
#print axioms RH.RotorGap.continuous_spin_at
#print axioms RH.RotorGap.continuous_bf
#print axioms RH.RotorGap.continuous_cur
#print axioms RH.RotorGap.cur_add_left
#print axioms RH.RotorGap.cur_smul_left
#print axioms RH.RotorGap.cur_neg_left
#print axioms RH.RotorGap.cur_sub_left
#print axioms RH.RotorGap.cur_sum_left
#print axioms RH.RotorGap.cur_add_right
#print axioms RH.RotorGap.cur_smul_right
#print axioms RH.RotorGap.cur_sub_right
#print axioms RH.RotorGap.cur_zero_right
#print axioms RH.RotorGap.gen_transpose
#print axioms RH.RotorGap.gen_mulVec
#print axioms RH.RotorGap.hasDerivAt_form
#print axioms RH.RotorGap.hasDerivAt_spin_turn
#print axioms RH.RotorGap.form_dw
#print axioms RH.RotorGap.hasDerivAt_bf
#print axioms RH.RotorGap.continuous_pairE
#print axioms RH.RotorGap.continuous_wt
#print axioms RH.RotorGap.bf_one
#print axioms RH.RotorGap.wt_eq
#print axioms RH.RotorGap.integrable_mI
#print axioms RH.RotorGap.mI_add
#print axioms RH.RotorGap.mI_sub
#print axioms RH.RotorGap.mI_smul
#print axioms RH.RotorGap.mI_sum
#print axioms RH.RotorGap.CDer.cont
#print axioms RH.RotorGap.CDer.cont'
#print axioms RH.RotorGap.CDer.congr
#print axioms RH.RotorGap.CDer.add
#print axioms RH.RotorGap.CDer.mul
#print axioms RH.RotorGap.cder_bf
#print axioms RH.RotorGap.dirDer_cur
#print axioms RH.RotorGap.ward
#print axioms RH.RotorGap.ne12
#print axioms RH.RotorGap.ne20
#print axioms RH.RotorGap.ne01
#print axioms RH.RotorGap.comm_AB
#print axioms RH.RotorGap.comm_AC
#print axioms RH.RotorGap.continuous_third
#print axioms RH.RotorGap.continuous_quart
#print axioms RH.RotorGap.ac_self
#print axioms RH.RotorGap.comm_ac
#print axioms RH.RotorGap.comm_self
#print axioms RH.RotorGap.ac_neg_left
#print axioms RH.RotorGap.ac_comm
#print axioms RH.RotorGap.ac_zero_left
#print axioms RH.RotorGap.ac_zero_right
#print axioms RH.RotorGap.ac_add_right
#print axioms RH.RotorGap.ward_step_one
#print axioms RH.RotorGap.ward_step_two
#print axioms RH.RotorGap.ward_four
-- Stiffness
#print axioms RH.RotorGap.cur_eq
#print axioms RH.RotorGap.wS_mono
#print axioms RH.RotorGap.wS_nonneg
#print axioms RH.RotorGap.wS_add
#print axioms RH.RotorGap.wS_mul_left
#print axioms RH.RotorGap.wS_sum
#print axioms RH.RotorGap.norm_cur_le
#print axioms RH.RotorGap.sum_cur_mul
#print axioms RH.RotorGap.norm_gen_le
#print axioms RH.RotorGap.norm_ac_le
#print axioms RH.RotorGap.norm_mul_le_one
#print axioms RH.RotorGap.norm_spin_sq
#print axioms RH.RotorGap.norm_ent_le
#print axioms RH.RotorGap.isR_gen
#print axioms RH.RotorGap.isR_gA
#print axioms RH.RotorGap.isR_gB
#print axioms RH.RotorGap.isR_gC
#print axioms RH.RotorGap.IsR.mul
#print axioms RH.RotorGap.IsR.ac
#print axioms RH.RotorGap.star_ent
#print axioms RH.RotorGap.star_cur
#print axioms RH.RotorGap.mI_ofReal
#print axioms RH.RotorGap.integrable_mR
#print axioms RH.RotorGap.mR_mono
#print axioms RH.RotorGap.mR_add
#print axioms RH.RotorGap.mR_mul_left
#print axioms RH.RotorGap.mR_const
#print axioms RH.RotorGap.mR_sum
#print axioms RH.RotorGap.mR_wS
#print axioms RH.RotorGap.mR_one_pos
#print axioms RH.RotorGap.norm_mI_le
#print axioms RH.RotorGap.mI_re
#print axioms RH.RotorGap.star_grd
#print axioms RH.RotorGap.star_mid
#print axioms RH.RotorGap.mul_star_eq
#print axioms RH.RotorGap.wS_norm_mul_star
#print axioms RH.RotorGap.mean_sq_grd_le
#print axioms RH.RotorGap.resp_comm
#print axioms RH.RotorGap.resp_add_left
#print axioms RH.RotorGap.resp_smul_left
#print axioms RH.RotorGap.resp_neg_left
#print axioms RH.RotorGap.resp_sum_left
#print axioms RH.RotorGap.resp_sum_right
#print axioms RH.RotorGap.resp_grd
#print axioms RH.RotorGap.resp_add_grd
#print axioms RH.RotorGap.norm_gC_le
#print axioms RH.RotorGap.norm_gA_le
#print axioms RH.RotorGap.norm_gB_le
#print axioms RH.RotorGap.resp_self_eq
#print axioms RH.RotorGap.abs_mI_cur_le
#print axioms RH.RotorGap.resp_self_le
#print axioms RH.RotorGap.star_Qf
#print axioms RH.RotorGap.grd_mul
#print axioms RH.RotorGap.resp_exchange
#print axioms RH.RotorGap.sum_quart
#print axioms RH.RotorGap.cur_Tf
#print axioms RH.RotorGap.quart_lower
#print axioms RH.RotorGap.Tf_eq_grd
#print axioms RH.RotorGap.mR_locB
#print axioms RH.RotorGap.family_bound
-- Window
#print axioms RH.RotorGap.win_eq_zero
#print axioms RH.RotorGap.abs_win_le
#print axioms RH.RotorGap.abs_win_sub_le
#print axioms RH.RotorGap.win_support
#print axioms RH.RotorGap.win_pair
#print axioms RH.RotorGap.sum_win_sq_le
#print axioms RH.RotorGap.sum_win_sq
#print axioms RH.RotorGap.sum_win_diff
#print axioms RH.RotorGap.sum_two_pow_sq
#print axioms RH.RotorGap.sum_four_pow_le
-- Cells
#print axioms RH.RotorGap.Ann.beta_nonneg
#print axioms RH.RotorGap.Ann.near'
#print axioms RH.RotorGap.rad_sub_le
#print axioms RH.RotorGap.Ann.rad_le
#print axioms RH.RotorGap.card_line_le
#print axioms RH.RotorGap.card_boxAt_le
#print axioms RH.RotorGap.Ann.wS_le
#print axioms RH.RotorGap.card_disc_le
#print axioms RH.RotorGap.Lnk.mem_disc
#print axioms RH.RotorGap.Ann.wS_le_all
#print axioms RH.RotorGap.clamp_sub_le
#print axioms RH.RotorGap.rad_div_sub_le
#print axioms RH.RotorGap.ang_sub_le
#print axioms RH.RotorGap.cut_sub_le
#print axioms RH.RotorGap.cut_nonneg
#print axioms RH.RotorGap.cut_le_one
#print axioms RH.RotorGap.cut_eq_zero
#print axioms RH.RotorGap.ang_eq_one
#print axioms RH.RotorGap.ang_eq_zero
#print axioms RH.RotorGap.cut_eq_one
#print axioms RH.RotorGap.fam_eq_zero
#print axioms RH.RotorGap.sum_cell_sq_le
#print axioms RH.RotorGap.abs_scaled_le
#print axioms RH.RotorGap.sum_cell_sq
#print axioms RH.RotorGap.scaled_sub_le
#print axioms RH.RotorGap.sum_cell_diff
#print axioms RH.RotorGap.norm_fam_sq
#print axioms RH.RotorGap.sum_fam_sq
#print axioms RH.RotorGap.sum_grd_fam_sq
-- Cost
#print axioms RH.RotorGap.wS_mono'
#print axioms RH.RotorGap.cell_near
#print axioms RH.RotorGap.grd_fam_ne
#print axioms RH.RotorGap.near_of_cell
#print axioms RH.RotorGap.norm_Tf_le
#print axioms RH.RotorGap.norm_Tf_sq_le
#print axioms RH.RotorGap.grd_fam_zero
#print axioms RH.RotorGap.Tf_zero_right
#print axioms RH.RotorGap.row_le
#print axioms RH.RotorGap.cost_fam
#print axioms RH.RotorGap.sum_ratio_le
#print axioms RH.RotorGap.resp_cross_le
#print axioms RH.RotorGap.cross_fam
#print axioms RH.RotorGap.fam_bound
-- Annulus
#print axioms RH.RotorGap.fam_cross
#print axioms RH.RotorGap.Qf_split
#print axioms RH.RotorGap.abs_sin_sub_le
#print axioms RH.RotorGap.ovl_sub_le
#print axioms RH.RotorGap.errK_eq_zero
#print axioms RH.RotorGap.sinK_sub_le
#print axioms RH.RotorGap.star_rk
#print axioms RH.RotorGap.rk_dang
#print axioms RH.RotorGap.rk_sinK
#print axioms RH.RotorGap.dang_eq_zero
#print axioms RH.RotorGap.norm_mI_le_mR
#print axioms RH.RotorGap.ang_resp
#print axioms RH.RotorGap.ang_resp_le
-- HalfTurn
#print axioms RH.RotorGap.ratio_of_curvature
#print axioms RH.RotorGap.hasDerivAt_twist_int
#print axioms RH.RotorGap.splice_twist_out
#print axioms RH.RotorGap.mI_twist
#print axioms RH.RotorGap.bf_dw_one
#print axioms RH.RotorGap.rder_cur
#print axioms RH.RotorGap.rder_wt
#print axioms RH.RotorGap.turn_two_pi
#print axioms RH.RotorGap.half_turn
-- Contraction
#print axioms RH.RotorGap.mem_ball
#print axioms RH.RotorGap.integral_part
#print axioms RH.RotorGap.pairE_add
#print axioms RH.RotorGap.pairE_congr
#print axioms RH.RotorGap.dotR_turn
#print axioms RH.RotorGap.comp_zero_turn_pi
#print axioms RH.RotorGap.pairE_cut
#print axioms RH.RotorGap.mean_step
#print axioms RH.RotorGap.mean_le_pow
-- SimonLieb
#print axioms RH.RotorGap.comp_flip1
#print axioms RH.RotorGap.measurePreserving_flip1
#print axioms RH.RotorGap.continuous_flip1
#print axioms RH.RotorGap.continuous_flipS
#print axioms RH.RotorGap.integral_flipS
#print axioms RH.RotorGap.flipS_mul
#print axioms RH.RotorGap.flip_avg
#print axioms RH.RotorGap.sgnOf_mul
#print axioms RH.RotorGap.amp_nonneg
#print axioms RH.RotorGap.amp_le_one
#print axioms RH.RotorGap.amp_flipS
#print axioms RH.RotorGap.continuous_amp
#print axioms RH.RotorGap.ampK_nonneg
#print axioms RH.RotorGap.comp_flip_sgn
#print axioms RH.RotorGap.pairE_flip
#print axioms RH.RotorGap.sum_flip
#print axioms RH.RotorGap.ev_eq
#print axioms RH.RotorGap.ev_mono
#print axioms RH.RotorGap.ev_const_mul
#print axioms RH.RotorGap.ev_sum
#print axioms RH.RotorGap.ev_le_of_flip
#print axioms RH.RotorGap.continuous_Zs_amp
#print axioms RH.RotorGap.continuous_farG
#print axioms RH.RotorGap.farG_nonneg
#print axioms RH.RotorGap.farG_flipS
#print axioms RH.RotorGap.farG_congr
#print axioms RH.RotorGap.continuous_prod0
#print axioms RH.RotorGap.sum_flip_prod
#print axioms RH.RotorGap.sum_flip_one
#print axioms RH.RotorGap.farG_le
#print axioms RH.RotorGap.simon_lieb_cond
#print axioms RH.RotorGap.ev_splice
#print axioms RH.RotorGap.simon_lieb
#print axioms RH.RotorGap.ev_prod_nonneg
-- SmallBox
#print axioms RH.RotorGap.twoPt_comm
#print axioms RH.RotorGap.ev_twist
#print axioms RH.RotorGap.continuous_prod
#print axioms RH.RotorGap.ev_comp_eq
#print axioms RH.RotorGap.ev_dotR
#print axioms RH.RotorGap.ev_comp
#print axioms RH.RotorGap.twoPt_nonneg
#print axioms RH.RotorGap.abs_ev_le
#print axioms RH.RotorGap.abs_twoPt_le_one
#print axioms RH.RotorGap.half_step
#print axioms RH.RotorGap.decay_of_smallBox
#print axioms RH.RotorGap.mean_le_one
#print axioms RH.RotorGap.smallBox_high
#print axioms RH.RotorGap.smallBox
-- TorusGap
#print axioms RH.RotorGap.TorusAdj.symm
#print axioms RH.RotorGap.torusJ_nonneg
#print axioms RH.RotorGap.torusJ_symm
#print axioms RH.RotorGap.valMinAbs_step
#print axioms RH.RotorGap.torus_loc
#print axioms RH.RotorGap.torus_tri
#print axioms RH.RotorGap.torusDist_le
#print axioms RH.RotorGap.rotorDecayAt_of_smallBox
#print axioms RH.RotorGap.rotorDecayAt_high
#print axioms RH.RotorGap.rotorGap2D
#print axioms RH.RotorGap.ev_comp_ne
#print axioms RH.RotorGap.norm_ddlogZ_le
#print axioms RH.RotorGap.rotorGap2D_ddlogZ
#print axioms RH.RotorGap.plane_decay

/-! ## The statements written out -/

open MeasureTheory RH.RotorLeeYang RH.RotorGap

/-- `rotorGap2D` with none of the definitions of `RH.RotorGap`: spins on the unit sphere of `ℝ^{k+3}` with its uniform probability measure,
weight `exp (½ ∑_{u ≠ v} J u v (s u · s v))`, `J = β` between nearest neighbours of `(ℤ/L)²` and `0` otherwise, no field. -/
example (k : ℕ) (β : ℝ) (hβ : 0 ≤ β) : ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (L : ℕ) [NeZero L] (x y : ZMod L × ZMod L),
    |(∫ s : (ZMod L × ZMod L) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1 + 2))) 1,
          (∑ i, (s x : EuclideanSpace ℝ (Fin (k + 1 + 2))) i * (s y : EuclideanSpace ℝ (Fin (k + 1 + 2))) i)
            * Real.exp ((∑ u, ∑ v, if u = v then 0 else
                (if (v.1 = u.1 ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1)) ∨ (v.2 = u.2 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1)) then β else 0) / 2
                  * ∑ i, (s u : EuclideanSpace ℝ (Fin (k + 1 + 2))) i * (s v : EuclideanSpace ℝ (Fin (k + 1 + 2))) i)
              + 0 * ∑ u, (s u : EuclideanSpace ℝ (Fin (k + 1 + 2))) 0)
          ∂(Measure.pi fun _ => ((volume : Measure (EuclideanSpace ℝ (Fin (k + 1 + 2)))).toSphere Set.univ)⁻¹ •
            (volume : Measure (EuclideanSpace ℝ (Fin (k + 1 + 2)))).toSphere))
      / (∫ s : (ZMod L × ZMod L) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1 + 2))) 1,
          1 * Real.exp ((∑ u, ∑ v, if u = v then 0 else
                (if (v.1 = u.1 ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1)) ∨ (v.2 = u.2 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1)) then β else 0) / 2
                  * ∑ i, (s u : EuclideanSpace ℝ (Fin (k + 1 + 2))) i * (s v : EuclideanSpace ℝ (Fin (k + 1 + 2))) i)
              + 0 * ∑ u, (s u : EuclideanSpace ℝ (Fin (k + 1 + 2))) 0)
          ∂(Measure.pi fun _ => ((volume : Measure (EuclideanSpace ℝ (Fin (k + 1 + 2)))).toSphere Set.univ)⁻¹ •
            (volume : Measure (EuclideanSpace ℝ (Fin (k + 1 + 2)))).toSphere))|
      ≤ A * Real.exp (-μ * ((|(y.1 - x.1).valMinAbs| + |(y.2 - x.2).valMinAbs| : ℤ) : ℝ)) := by
  obtain ⟨A, μ, hA, hμ, h⟩ := rotorGap2D k β hβ
  refine ⟨A, μ, hA, hμ, fun L _ x y => ?_⟩
  have h1 := h L x y
  unfold twoPt ev totE pairE dotR fst spins rotorMeasure torusJ TorusAdj torusDist at h1
  convert h1

/-- The truncated correlation at zero field is a second derivative of `log rotorZ`, and `rotorGap2D_ddlogZ` bounds it. -/
example (k : ℕ) (β : ℝ) (hβ : 0 ≤ β) : ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (L : ℕ) [NeZero L] (x y : ZMod L × ZMod L) (i j : Fin (k + 1 + 2)),
    ‖ddlogZ (torusJ L β) (fun _ _ => 0) x i y j‖ ≤ A * Real.exp (-μ * torusDist L x y) := rotorGap2D_ddlogZ k hβ

#check @rotorGap2D
#check @plane_decay
#check @decay_of_smallBox
#check @smallBox
