import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.GraphSpectrum

set_option autoImplicit false

namespace R35

open scoped InnerProductSpace

noncomputable section

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  (K L : Submodule 𝕜 H) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]

/-- K retains the in side and L the out side. Both retain the corner.
Apply the L splitting first and then the K splitting. -/
def projectionMass (x : H) : Quad :=
  ⟨‖K.starProjection (L.starProjection x)‖ ^ 2,
    ‖Kᗮ.starProjection (L.starProjection x)‖ ^ 2,
    ‖K.starProjection (Lᗮ.starProjection x)‖ ^ 2,
    ‖Kᗮ.starProjection (Lᗮ.starProjection x)‖ ^ 2⟩

theorem projectionMass_nonneg (x : H) : (projectionMass K L x).Nonneg :=
  ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _⟩

/-- A Pythagorean identity for the complete Hilbert vector, with no
commutation assumption. -/
theorem projectionMass_total (x : H) :
    (projectionMass K L x).a + (projectionMass K L x).b +
      (projectionMass K L x).c + (projectionMass K L x).d = ‖x‖ ^ 2 := by
  unfold projectionMass
  linarith only [Submodule.norm_sq_eq_add_norm_sq_starProjection x L,
    Submodule.norm_sq_eq_add_norm_sq_starProjection (L.starProjection x) K,
    Submodule.norm_sq_eq_add_norm_sq_starProjection (Lᗮ.starProjection x) K]

/-- Raw projections, including the same vacuum contribution at all four nodes. -/
def projectionReadings (x : H) (v : ℝ) : GraphSlice :=
  ⟨v + ‖x‖ ^ 2, v + ‖K.starProjection (L.starProjection x)‖ ^ 2,
    v + ‖K.starProjection x‖ ^ 2, v + ‖L.starProjection x‖ ^ 2⟩

theorem projectionReadings_eq (x : H) (v : ℝ)
    (hc : K.starProjection (L.starProjection x) = L.starProjection (K.starProjection x)) :
    projectionReadings K L x v = (projectionMass K L x).readings v := by
  have hc' : K.starProjection (Lᗮ.starProjection x) = Lᗮ.starProjection (K.starProjection x) := by
    rw [Submodule.starProjection_orthogonal_val, map_sub, hc,
      Submodule.starProjection_orthogonal_val]
  have hi := Submodule.norm_sq_eq_add_norm_sq_starProjection (K.starProjection x) L
  rw [← hc, ← hc'] at hi
  have ho := Submodule.norm_sq_eq_add_norm_sq_starProjection (L.starProjection x) K
  have ht := projectionMass_total K L x
  unfold projectionMass at ht
  unfold projectionReadings Quad.readings projectionMass
  congr 1 <;> linarith only [hi, ho, ht]

/-- Hilbert coefficients of the vacuum-subtracted transfer. Commutation is
needed only on these coefficients. The spin-zero corner must vanish.
The only series hypothesis is the full weighted energy. -/
structure ProjectedSpectrum (s : ℝ) where
  coeff : ℕ → H
  commute : ∀ k, K.starProjection (L.starProjection (coeff k)) =
    L.starProjection (K.starProjection (coeff k))
  centered : K.starProjection (L.starProjection (coeff 0)) = 0
  finite : Summable (fun k => grossWeight s k * ‖coeff k‖ ^ 2)

namespace ProjectedSpectrum

variable {K L} {s : ℝ} (x : ProjectedSpectrum K L s)

def mass (k : ℕ) : Quad := projectionMass K L (x.coeff k)

theorem summable (f : Quad → ℝ) (hf : f = Quad.a ∨ f = Quad.b ∨ f = Quad.c ∨ f = Quad.d) :
    Summable (fun k => grossWeight s k * f (x.mass k)) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.exp_pos _).le ?_)
    (fun k => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) x.finite
  · obtain ⟨ha, hb, hc, hd⟩ : (x.mass k).Nonneg := projectionMass_nonneg K L (x.coeff k)
    rcases hf with rfl | rfl | rfl | rfl <;> assumption
  · have ht : (x.mass k).a + (x.mass k).b + (x.mass k).c + (x.mass k).d =
        ‖x.coeff k‖ ^ 2 := projectionMass_total K L (x.coeff k)
    obtain ⟨ha, hb, hc, hd⟩ : (x.mass k).Nonneg := projectionMass_nonneg K L (x.coeff k)
    rcases hf with rfl | rfl | rfl | rfl <;> linarith only [ht, ha, hb, hc, hd]

def weighted : Quad :=
  ⟨∑' k, grossWeight s k * (x.mass k).a, ∑' k, grossWeight s k * (x.mass k).b,
    ∑' k, grossWeight s k * (x.mass k).c, ∑' k, grossWeight s k * (x.mass k).d⟩

def readings : GraphReadings :=
  ⟨projectionReadings K L (x.coeff 0) 1, projectionReadings K L (x.coeff 1) 0,
    projectionReadings K L (x.coeff 2) 0, x.weighted.readings 1⟩

def spectrum : GraphSpectrum x.readings s where
  mass := x.mass
  nonneg := fun k => projectionMass_nonneg K L (x.coeff k)
  zero_corner := by simp [mass, projectionMass, x.centered]
  zero_eq := projectionReadings_eq K L _ _ (x.commute 0)
  half_eq := projectionReadings_eq K L _ _ (x.commute 1)
  one_eq := projectionReadings_eq K L _ _ (x.commute 2)
  weighted := x.weighted
  gross_eq := rfl
  sumA := (x.summable _ (Or.inl rfl)).hasSum
  sumB := (x.summable _ (Or.inr (Or.inl rfl))).hasSum
  sumC := (x.summable _ (Or.inr (Or.inr (Or.inl rfl)))).hasSum
  sumD := (x.summable _ (Or.inr (Or.inr (Or.inr rfl)))).hasSum

/-- The constructed gross reading agrees with the four raw weighted
projection norms, including all twice-spins. -/
theorem gross_readings :
    x.readings.gross =
      ⟨1 + ∑' k, grossWeight s k * ‖x.coeff k‖ ^ 2,
       1 + ∑' k, grossWeight s k * ‖K.starProjection (L.starProjection (x.coeff k))‖ ^ 2,
       1 + ∑' k, grossWeight s k * ‖K.starProjection (x.coeff k)‖ ^ 2,
       1 + ∑' k, grossWeight s k * ‖L.starProjection (x.coeff k)‖ ^ 2⟩ := by
  have ht (k) : ‖x.coeff k‖ ^ 2 =
      (x.mass k).a + (x.mass k).b + (x.mass k).c + (x.mass k).d :=
    (projectionMass_total K L (x.coeff k)).symm
  have hi (k) : ‖K.starProjection (x.coeff k)‖ ^ 2 = (x.mass k).a + (x.mass k).c := by
    simpa only [projectionReadings, Quad.readings, zero_add, mass] using
      congrArg GraphSlice.eIn (projectionReadings_eq K L _ 0 (x.commute k))
  have ho (k) : ‖L.starProjection (x.coeff k)‖ ^ 2 = (x.mass k).a + (x.mass k).b :=
    Submodule.norm_sq_eq_add_norm_sq_starProjection _ K
  have sa := x.summable Quad.a (by simp)
  have sb := x.summable Quad.b (by simp)
  have sc := x.summable Quad.c (by simp)
  have sd := x.summable Quad.d (by simp)
  simp only [readings, Quad.readings, weighted, ht, hi, ho, mul_add, sa.tsum_add sb,
    sa.tsum_add sc, (((sa.hasSum.add sb.hasSum).add sc.hasSum).add sd.hasSum).tsum_eq]
  simp only [add_assoc]
  rfl

end ProjectedSpectrum

end

end R35
