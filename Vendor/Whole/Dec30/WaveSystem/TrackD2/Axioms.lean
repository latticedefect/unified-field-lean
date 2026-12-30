import Vendor.Whole.Dec30.WaveSystem.TrackD2.LineForm

/-!
# Track D2: the axioms of every theorem

`#print axioms` on every theorem of `Vendor/Whole/Dec30/WaveSystem/TrackD2/`. Proved means only `propext`,
`Classical.choice`, `Quot.sound`.
-/

-- Transform.lean
#print axioms RH.WaveSystem.TrackD2.hhat_eq_paperFT
#print axioms RH.WaveSystem.TrackD2.exists_abs_le
#print axioms RH.WaveSystem.TrackD2.contDiff_k
#print axioms RH.WaveSystem.TrackD2.continuous_k
#print axioms RH.WaveSystem.TrackD2.integrable_k
#print axioms RH.WaveSystem.TrackD2.differentiable_hhat
#print axioms RH.WaveSystem.TrackD2.hhat_deriv
#print axioms RH.WaveSystem.TrackD2.hhat_lap
#print axioms RH.WaveSystem.TrackD2.norm_hhat_le
#print axioms RH.WaveSystem.TrackD2.integrable_hhat_line
#print axioms RH.WaveSystem.TrackD2.tilt_smooth
#print axioms RH.WaveSystem.TrackD2.tilt_compact
#print axioms RH.WaveSystem.TrackD2.integrable_fourier_tilt
#print axioms RH.WaveSystem.TrackD2.paperFT_tilt
#print axioms RH.WaveSystem.TrackD2.hhat_inversion

-- Parseval.lean
#print axioms RH.WaveSystem.TrackD2.fourier_tilt
#print axioms RH.WaveSystem.TrackD2.conj_tilt_mul_tilt
#print axioms RH.WaveSystem.TrackD2.parseval_half

-- PhiStrip.lean
#print axioms RH.WaveSystem.TrackD2.eisensteinScattering_eq_phi
#print axioms RH.WaveSystem.TrackD2.phiT_of_ne
#print axioms RH.WaveSystem.TrackD2.phiT_half
#print axioms RH.WaveSystem.TrackD2.phiT_eventuallyEq
#print axioms RH.WaveSystem.TrackD2.phi_differentiableAt_strip
#print axioms RH.WaveSystem.TrackD2.completedZeta_two_mul_ne_near_half
#print axioms RH.WaveSystem.TrackD2.eventually_differentiableAt_phi_half
#print axioms RH.WaveSystem.TrackD2.phiT_differentiableAt_half
#print axioms RH.WaveSystem.TrackD2.phiT_differentiableAt
#print axioms RH.WaveSystem.TrackD2.norm_phiT_line
#print axioms RH.WaveSystem.TrackD2.norm_phiT_le
#print axioms RH.WaveSystem.TrackD2.psiOne_differentiableAt
#print axioms RH.WaveSystem.TrackD2.phi_mul_sub_pole
#print axioms RH.WaveSystem.TrackD2.phiT_mul_sub_pole

-- Contour.lean
#print axioms RH.WaveSystem.TrackD2.hhat_conjP
#print axioms RH.WaveSystem.TrackD2.conj_hhat_sub
#print axioms RH.WaveSystem.TrackD2.differentiable_Gf
#print axioms RH.WaveSystem.TrackD2.Gf_one
#print axioms RH.WaveSystem.TrackD2.Ff_differentiableAt
#print axioms RH.WaveSystem.TrackD2.norm_Gf_le
#print axioms RH.WaveSystem.TrackD2.integrable_Ff_line
#print axioms RH.WaveSystem.TrackD2.phiT_bdd_line
#print axioms RH.WaveSystem.TrackD2.re_line
#print axioms RH.WaveSystem.TrackD2.im_line
#print axioms RH.WaveSystem.TrackD2.rect_identity
#print axioms RH.WaveSystem.TrackD2.contour

-- LineForm.lean
#print axioms RH.WaveSystem.TrackD2.eisT_mul_conj
#print axioms RH.WaveSystem.TrackD2.integrable_P1
#print axioms RH.WaveSystem.TrackD2.P2_ae_eq
#print axioms RH.WaveSystem.TrackD2.integrable_P2
#print axioms RH.WaveSystem.TrackD2.ipLine_eq
#print axioms RH.WaveSystem.TrackD2.ipLine_self
#print axioms RH.WaveSystem.TrackD2.ipLine_self_im
#print axioms RH.WaveSystem.TrackD2.ipLine_self_re_nonneg
