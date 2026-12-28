import Vendor.Whole.Dec28.Hysteresis.FluxAverage
import Vendor.Whole.Dec28.Hysteresis.DoubleWell
import Definitions.Def_RH_Thesis_Framework_Brandt

/-!
# Heilmann–Lieb, and the flux-averaged network on the band

Tom, 2026-12-28: "Prove both and join", "Lean for the flux average and Heilmann–Lieb, joined to DoubleWell's band".

`FluxAverage.lean` shows that a network averaged over every `ℤ₂` flux is its matching polynomial `μ` (`flux_average`). Here, for
real symmetric weights:

**The roots are real** (Heilmann and Lieb's half-plane theorem, the Lee–Yang theorem of the monomer–dimer gas).
* **`halfPlane`**: for `Im z > 0`, `μ(L, z) ≠ 0` and `Im(μ(L, z)/μ(L − v, z)) > 0` at every vertex. By the deletion recursion
  (`mu_erase`) the ratio is `z − Σ_u a(u, v)² /(μ(L − v)/μ(L − v − u))`, and each subtracted term has `Im ≤ 0`.
* **`real_roots`**: every complex root of `μ` is real (the other half-plane by complex conjugation, `map_mu`).

**The roots are inside Ramanujan's interval** (Heilmann and Lieb's bound).
* **`bound`**: for `0/1` weights with every vertex of degree at most `k + 1`, `k ≥ 1`, and `x > 2√k`: `μ(L, x) > 0` for every `L`,
  and at a vertex with at most `k` neighbours in `L` the ratio `μ(L)/μ(L − v)` is at least `√k`.
* **`root_bound`**: every real root has `|x| ≤ 2√k` (with `mu_neg` for the negative side).

**Joined to the band of `DoubleWell.lean`.** For a network of degree at most `q + 1`, `q = d/(d − 2)`:
* **`no_hole`**: every complex root `z` of the flux average `Σ_t det(z − signed a t)` is real, lies in `[−2√q, 2√q]`, and the
  hole's free energy at that temperature has one well (`RH.Hysteresis.ramanujan_one_well`): averaged over every flux, the network
  holds no metastable hole.
* **`pos_above_edge`**, **`band_free`**, `no_condensate`: above Ramanujan's bound the flux average is positive, so it has no root in
  the hysteresis band `(2√q, q + 1)` and none at the vacuum `q + 1`.
* **`brandt167_no_hole`**: the instance on Tom's receipt-317 object, the simple graph under the Brandt matrix `B₂(167)`
  (`brandt167`, degree at most `3 = q + 1` at `q = 2`, by `decide`): every root of its flux average is real, inside `[−2√2, 2√2]`,
  with one well in `AdS₅`.

**What it teaches.** Strong coupling, every flux averaged, is the monomer–dimer gas, and Heilmann and Lieb's Lee–Yang theorem for
its monomer chemical potential puts every root inside the band edge with no arithmetic input: no condensate and no metastable hole.
The condensate and anything in the band can only come from the cycles, the zero-flux sector. Tom's receipts 316–317 found the
first half numerically on the Brandt networks; on the gauge-coupling path from this average to the network (bias `w` on every
link, real-rooted at levels 167, 197, 263 where his uniform cycle activity is not), only the condensate left the band.

**Triviality check.** `halfPlane` and `bound` are Heilmann and Lieb's induction, and `no_hole` is the composition. What is not put
in: that the strong-coupling average of a network over its fluxes is exactly this polynomial (`flux_average`), and that its root
bound is the edge of the band.

What is not here: real-rootedness along the gauge-coupling path (Marcus, Spielman and Srivastava's interlacing families, observed
numerically); weighted multigraphs, where Heilmann and Lieb's bound needs the weighted degree; the zero-flux network itself, whose
second root is Ramanujan's bound and needs Eichler and Deligne.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FluxAverage

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The roots are real -/

/-- **The half-plane** (Heilmann–Lieb): with real symmetric weights and `Im z > 0`, the matching polynomial does not vanish, and
the ratio at every vertex lies in the upper half-plane. -/
theorem halfPlane (a : V → V → ℝ) (hsym : ∀ i j, a i j = a j i) (L : Finset V) (z : ℂ) (hz : 0 < z.im) :
    mu (fun i j => (a i j : ℂ)) L z ≠ 0 ∧
      ∀ v ∈ L, 0 < (mu (fun i j => (a i j : ℂ)) L z / mu (fun i j => (a i j : ℂ)) (L.erase v) z).im := by
  induction L using Finset.strongInduction with
  | H L ih =>
    have ratio : ∀ v ∈ L, 0 < (mu (fun i j => (a i j : ℂ)) L z / mu (fun i j => (a i j : ℂ)) (L.erase v) z).im := by
      intro v hv
      obtain ⟨hM, hR⟩ := ih (L.erase v) (erase_ssubset hv)
      rw [mu_erase _ hv, sub_div, mul_div_assoc, div_self hM, mul_one, sum_div, Complex.sub_im, Complex.im_sum]
      have key : ∀ u ∈ L.erase v, ((a u v : ℂ) * (a v u : ℂ) * mu (fun i j => (a i j : ℂ)) ((L.erase v).erase u) z /
          mu (fun i j => (a i j : ℂ)) (L.erase v) z).im ≤ 0 := by
        intro u hu
        have hm := (ih _ ((erase_ssubset hu).trans (erase_ssubset hv))).1
        have hr := hR u hu
        set M := mu (fun i j => (a i j : ℂ)) (L.erase v) z
        set m := mu (fun i j => (a i j : ℂ)) ((L.erase v).erase u) z
        have e : (a u v : ℂ) * (a v u : ℂ) * m / M = ((a u v * a v u : ℝ) : ℂ) * (M / m)⁻¹ := by
          rw [inv_div]
          push_cast
          ring
        rw [e, Complex.im_ofReal_mul, Complex.inv_im]
        have hc : 0 ≤ a u v * a v u := by rw [hsym u v]; exact mul_self_nonneg _
        have hn : 0 < Complex.normSq (M / m) := Complex.normSq_pos.2 (div_ne_zero hM hm)
        exact mul_nonpos_of_nonneg_of_nonpos hc (div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le)
      linarith [sum_nonpos key]
    refine ⟨?_, ratio⟩
    rcases L.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · rw [mu_empty]
      exact one_ne_zero
    · intro h0
      have hr := ratio v hv
      rw [h0, zero_div, Complex.zero_im] at hr
      exact lt_irrefl 0 hr

/-- **The roots are real** (Heilmann–Lieb). -/
theorem real_roots (a : V → V → ℝ) (hsym : ∀ i j, a i j = a j i) (L : Finset V) {z : ℂ}
    (h : mu (fun i j => (a i j : ℂ)) L z = 0) : z.im = 0 := by
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · exfalso
    have hc : 0 < (starRingEnd ℂ z).im := by rw [Complex.conj_im]; linarith
    apply (halfPlane a hsym L _ hc).1
    have e := map_mu (starRingEnd ℂ) (fun i j => (a i j : ℂ)) L z
    rw [h, map_zero] at e
    simpa [Complex.conj_ofReal] using e.symm
  · exact hz
  · exact absurd h (halfPlane a hsym L z hz).1

/-! ## The roots are inside Ramanujan's interval -/

/-- **The bound** (Heilmann–Lieb): `0/1` weights, every vertex of degree at most `k + 1`, `k ≥ 1`, and `x > 2√k`. -/
theorem bound (a : V → V → ℝ) (hsym : ∀ i j, a i j = a j i) (h01 : ∀ i j, a i j = 0 ∨ a i j = 1) {k : ℝ} (hk : 1 ≤ k)
    (hdeg : ∀ v, ∑ u, a v u ≤ k + 1) {x : ℝ} (hx : 2 * √k < x) (L : Finset V) :
    0 < mu a L x ∧ ∀ v ∈ L, ∑ u ∈ L.erase v, a v u ≤ k → √k ≤ mu a L x / mu a (L.erase v) x := by
  have hs : 0 < √k := Real.sqrt_pos.2 (by linarith)
  have hsq : √k * √k = k := Real.mul_self_sqrt (by linarith)
  have nonneg : ∀ i j, 0 ≤ a i j := fun i j => by rcases h01 i j with h | h <;> simp [h]
  induction L using Finset.strongInduction with
  | H L ih =>
    have est : ∀ v ∈ L, 0 < mu a (L.erase v) x →
        x - (∑ u ∈ L.erase v, a v u) / √k ≤ mu a L x / mu a (L.erase v) x := by
      intro v hv hM
      have IH := ih (L.erase v) (erase_ssubset hv)
      rw [mu_erase a hv, sub_div, mul_div_assoc, div_self hM.ne', mul_one, sum_div]
      have each : ∀ u ∈ L.erase v,
          a u v * a v u * mu a ((L.erase v).erase u) x / mu a (L.erase v) x ≤ a v u / √k := by
        intro u hu
        rcases h01 v u with h0 | h1
        · rw [h0, mul_zero, zero_mul, zero_div, zero_div]
        · have huv1 : a u v = 1 := by rw [hsym]; exact h1
          rw [huv1, h1, one_mul, one_mul]
          have hdef : ∑ w ∈ (L.erase v).erase u, a u w ≤ k := by
            have hsub : ∑ w ∈ (L.erase v).erase u, a u w ≤ ∑ w ∈ univ.erase v, a u w :=
              sum_le_sum_of_subset_of_nonneg (fun w hw => by
                  simp only [mem_erase, mem_univ, and_true] at hw ⊢
                  exact hw.2.1)
                (fun w _ _ => nonneg u w)
            have hsplit : ∑ w ∈ univ.erase v, a u w + a u v = ∑ w, a u w := sum_erase_add _ _ (mem_univ v)
            linarith [hdeg u]
          have hm : 0 < mu a ((L.erase v).erase u) x := (ih _ ((erase_ssubset hu).trans (erase_ssubset hv))).1
          have r := IH.2 u hu hdef
          rw [le_div_iff₀ hm] at r
          rw [div_le_div_iff₀ hM hs]
          nlinarith
      have := sum_le_sum each
      rw [← sum_div] at this
      linarith
    refine ⟨?_, fun v hv hdef => ?_⟩
    · rcases L.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · rw [mu_empty]
        exact one_pos
      · have hM := (ih (L.erase v) (erase_ssubset hv)).1
        have e := est v hv hM
        have hsum : ∑ u ∈ L.erase v, a v u ≤ k + 1 :=
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => nonneg v u).trans (hdeg v)
        have h1 : (∑ u ∈ L.erase v, a v u) / √k ≤ (k + 1) / √k := div_le_div_of_nonneg_right hsum hs.le
        have h2 : (k + 1) / √k ≤ 2 * √k := by
          rw [div_le_iff₀ hs]
          nlinarith
        have hpos : 0 < mu a L x / mu a (L.erase v) x := by linarith
        exact (div_pos_iff_of_pos_right hM).1 hpos
    · have hM := (ih (L.erase v) (erase_ssubset hv)).1
      have e := est v hv hM
      have h1 : (∑ u ∈ L.erase v, a v u) / √k ≤ k / √k := div_le_div_of_nonneg_right hdef hs.le
      have h2 : k / √k = √k := by rw [div_eq_iff hs.ne', hsq]
      linarith

/-- **Every real root lies in `[−2√k, 2√k]`.** -/
theorem root_bound (a : V → V → ℝ) (hsym : ∀ i j, a i j = a j i) (h01 : ∀ i j, a i j = 0 ∨ a i j = 1) {k : ℝ}
    (hk : 1 ≤ k) (hdeg : ∀ v, ∑ u, a v u ≤ k + 1) {x : ℝ} (h : mu a univ x = 0) : |x| ≤ 2 * √k := by
  by_contra hc
  push Not at hc
  rcases lt_abs.1 hc with h1 | h1
  · exact (bound a hsym h01 hk hdeg h1 univ).1.ne' h
  · have := (bound a hsym h01 hk hdeg h1 univ).1
    rw [mu_neg, h, mul_zero] at this
    exact lt_irrefl 0 this

/-! ## Joined to the band -/

open RH.HorizonHecke RH.HorizonFreeEnergy RH.Hysteresis

/-- **The flux-averaged network holds no metastable hole**: for a network of degree at most `q + 1`, every complex root of
`Σ_t det(z − signed a t)` is real, lies in `[−2√q, 2√q]`, and the hole's free energy at that temperature has one well. -/
theorem no_hole {d : ℝ} (hd : 2 < d) (a : V → V → ℝ) (hsym : ∀ i j, a i j = a j i) (h01 : ∀ i j, a i j = 0 ∨ a i j = 1)
    (hdiag : ∀ i, a i i = 0) (hdeg : ∀ v, ∑ u, a v u ≤ degree d + 1) {z : ℂ}
    (h0 : ∑ t : Sym2 V → Bool, (z • (1 : Matrix V V ℂ) - signed (fun i j => (a i j : ℂ)) t).det = 0) :
    z.im = 0 ∧ |z.re| ≤ 2 * √(degree d) ∧ ¬∃ ρ, 0 < ρ ∧ IsLocalMin (offShell d z.re) ρ := by
  have hk : 1 ≤ degree d := (one_lt_degree hd).le
  rw [flux_average _ (fun i => by simp [hdiag i]) z] at h0
  have hc : (Fintype.card (Sym2 V → Bool) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hmu : mu (fun i j => (a i j : ℂ)) univ z = 0 := (mul_eq_zero.1 h0).resolve_left hc
  have him := real_roots a hsym univ hmu
  have hz : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
  have hre : mu a univ z.re = 0 := by
    have e := map_mu Complex.ofRealHom a univ z.re
    simp only [Complex.ofRealHom_eq_coe] at e
    rw [hz, hmu] at e
    exact_mod_cast e
  have hb := root_bound a hsym h01 hk hdeg hre
  exact ⟨him, hb, ramanujan_one_well hd hb⟩

/-- **Above Ramanujan's bound the flux average is positive.** -/
theorem pos_above_edge {d : ℝ} (hd : 2 < d) (a : V → V → ℝ) (hsym : ∀ i j, a i j = a j i)
    (h01 : ∀ i j, a i j = 0 ∨ a i j = 1) (hdiag : ∀ i, a i i = 0) (hdeg : ∀ v, ∑ u, a v u ≤ degree d + 1) {lam : ℝ}
    (hl : 2 * √(degree d) < lam) : 0 < ∑ t : Sym2 V → Bool, (lam • (1 : Matrix V V ℝ) - signed a t).det := by
  rw [flux_average a hdiag lam]
  exact mul_pos (by exact_mod_cast Fintype.card_pos) (bound a hsym h01 (one_lt_degree hd).le hdeg hl univ).1

/-- **No root in the hysteresis band.** -/
theorem band_free {d : ℝ} (hd : 2 < d) (a : V → V → ℝ) (hsym : ∀ i j, a i j = a j i)
    (h01 : ∀ i j, a i j = 0 ∨ a i j = 1) (hdiag : ∀ i, a i i = 0) (hdeg : ∀ v, ∑ u, a v u ≤ degree d + 1) {lam : ℝ}
    (hl : lam ∈ {lam | (∃ ρ, 0 < ρ ∧ IsLocalMin (offShell d lam) ρ) ∧ 0 < offShell d lam (large d lam)}) :
    0 < ∑ t : Sym2 V → Bool, (lam • (1 : Matrix V V ℝ) - signed a t).det := by
  rw [band_eq hd] at hl
  exact pos_above_edge hd a hsym h01 hdiag hdeg hl.1

/-- **No condensate**: at the vacuum `q + 1` the flux average is positive. -/
theorem no_condensate {d : ℝ} (hd : 2 < d) (a : V → V → ℝ) (hsym : ∀ i j, a i j = a j i)
    (h01 : ∀ i j, a i j = 0 ∨ a i j = 1) (hdiag : ∀ i, a i i = 0) (hdeg : ∀ v, ∑ u, a v u ≤ degree d + 1) :
    0 < ∑ t : Sym2 V → Bool, ((degree d + 1) • (1 : Matrix V V ℝ) - signed a t).det :=
  pos_above_edge hd a hsym h01 hdiag hdeg (edge_lt_photon hd)

/-! ## Level 167 -/

open RH.Thesis.Framework.Brandt (B167)

/-- The simple graph under the Brandt matrix `B₂(167)`, the object of Tom's receipt 317: an edge wherever `B₂(167)` connects two
different classes. -/
def brandt167 (i j : Fin 15) : ℝ := if i ≠ j ∧ (B167 i j ≠ 0 ∨ B167 j i ≠ 0) then 1 else 0

theorem brandt167_symm (i j : Fin 15) : brandt167 i j = brandt167 j i := by
  unfold brandt167
  have e : (i ≠ j ∧ (B167 i j ≠ 0 ∨ B167 j i ≠ 0)) ↔ (j ≠ i ∧ (B167 j i ≠ 0 ∨ B167 i j ≠ 0)) :=
    ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨Ne.symm h1, h2.symm⟩⟩
  simp only [e]

theorem brandt167_01 (i j : Fin 15) : brandt167 i j = 0 ∨ brandt167 i j = 1 := by
  unfold brandt167
  split_ifs <;> simp

theorem brandt167_diag (i : Fin 15) : brandt167 i i = 0 := by simp [brandt167]

/-- Every class of `B₂(167)` has at most three neighbours. -/
theorem brandt167_deg (v : Fin 15) : ∑ u, brandt167 v u ≤ degree 4 + 1 := by
  have h : (univ.filter fun u : Fin 15 => v ≠ u ∧ (B167 v u ≠ 0 ∨ B167 u v ≠ 0)).card ≤ 3 := by
    revert v
    decide
  rw [degree_four]
  simp only [brandt167]
  rw [sum_boole]
  have h3 : ((univ.filter fun u : Fin 15 => v ≠ u ∧ (B167 v u ≠ 0 ∨ B167 u v ≠ 0)).card : ℝ) ≤ 3 := by exact_mod_cast h
  linarith

/-- **At level 167 the flux-averaged network holds no metastable hole**: every root of the flux average of the graph under
`B₂(167)` is real, inside `[−2√2, 2√2]`, and the `AdS₅` hole at that temperature has one well. -/
theorem brandt167_no_hole {z : ℂ}
    (h0 : ∑ t : Sym2 (Fin 15) → Bool,
      (z • (1 : Matrix (Fin 15) (Fin 15) ℂ) - signed (fun i j => (brandt167 i j : ℂ)) t).det = 0) :
    z.im = 0 ∧ |z.re| ≤ 2 * √(degree 4) ∧ ¬∃ ρ, 0 < ρ ∧ IsLocalMin (offShell 4 z.re) ρ :=
  no_hole (by norm_num) brandt167 brandt167_symm brandt167_01 brandt167_diag brandt167_deg h0

end RH.FluxAverage
