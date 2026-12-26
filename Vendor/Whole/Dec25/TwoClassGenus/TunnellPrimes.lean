import Vendor.Whole.Dec25.TwoClassGenus.TunnellThree
import Vendor.Whole.Dec25.GaussianFrobenius.FrobeniusSign

/-!
# Tunnell's genus at every odd prime up to `17`: the neighbour classes, so `GenusHeckeEigen` holds there with nothing assumed

At `p = 3` (`TunnellThree.lean`) each neighbour was checked by two congruences over `(ℤ/9)³`. Here the check is made at any odd prime `p`
with integer identities only, so it costs the same at every prime.

* `inL_comb`, `comb_of_inL`: with a lift `v̂` of `v` with `p² ∣ Q(v̂)`, the vectors of `p L_v` of norm `≡ 0 mod p²` are the `t v̂ + p y`
  with `p ∣ B(v̂, y)` (Kneser's description of the neighbour, proved).
* `count_of_certP`: an isometry `M` with `Q(M w) = p² Q'(w)`, `N = p² M⁻¹`, `M = v̂ ⊗ T + p Y` with `p ∣ B(v̂, Y ·)`, `N v̂ ≡ 0 mod p²`
  and `N ≡ C ⊗ B(v̂, ·) mod p` makes the neighbour count of `v` the count of `Q'`.
* `nbrCount_smul`: the neighbour depends only on the line of `v`.
* `iso_rep`, `card_lines`, `normed_eq`: every isotropic vector is a nonzero multiple of a normalized `(1, y, z)` or `(0, 1, z)`, and
  distinct normalized lines are disjoint, so the conic is checked over `p²` points and a union of `k` lines has `k (p − 1)` vectors.
* At `p = 5, 7, 11, 13, 17`: one certificate per line of each conic (found by search, each checked here), `tunnellNeighbours_*`
  (`TunnellNeighbours p S`), `tunnell_eigen_*` (the eigenvalue `(|S| − |iso \ S|)/(p − 1)`) and `genusHeckeEigen_*`: that eigenvalue is
  `p + 1 − #E(𝔽_p)` of `y² = x³ − x`, `0` for `p ≡ 3 mod 4` (`trace_eq_zero_of_mod_four`) and `2A` for `p = A² + B²` with
  `2A ≡ p + 1 mod 8` (`trace_zmod`). Eigenvalues: `−2, 0, 0, 6, 2`.
* **`genusHeckeEigen_le_seventeen`**: `GenusHeckeEigen` (`TunnellOrders.lean`) for every odd prime `p ≤ 17`.

In every case the number of lines of `Λ`'s conic whose neighbour is `Λ'` is `#E(𝔽_p)/2`, so the eigenvalue
`(p + 1 − #E/2) − #E/2` is the trace.
-/

set_option autoImplicit false

-- an import makes the classical instances global; the checks below need the computable ones
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.TwoClassGenus

open Finset RH.CongruentNumber

section General

variable {p : ℕ} [hpr : Fact p.Prime] {a b c : ℕ}

/-- `B(u, y)`. -/
def Bint (a b c : ℕ) (u y : ℤ × ℤ × ℤ) : ℤ := (a : ℤ) * u.1 * y.1 + b * u.2.1 * y.2.1 + c * u.2.2 * y.2.2

/-- `t u + p y`. -/
def comb (p : ℕ) (t : ℤ) (u y : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (t * u.1 + (p : ℤ) * y.1, t * u.2.1 + (p : ℤ) * y.2.1, t * u.2.2 + (p : ℤ) * y.2.2)

omit hpr in
theorem Qf_comb (t : ℤ) (u y : ℤ × ℤ × ℤ) :
    Qf a b c (comb p t u y) = t ^ 2 * Qf a b c u + 2 * t * p * Bint a b c u y + (p : ℤ) ^ 2 * Qf a b c y := by
  unfold Qf comb Bint; ring

omit hpr in
theorem Bint_self (u : ℤ × ℤ × ℤ) : Bint a b c u u = Qf a b c u := by unfold Bint Qf; ring

theorem Bint_cast {v : ZMod p × ZMod p × ZMod p} {u : ℤ × ℤ × ℤ} (hu : redp p u = v) (y : ℤ × ℤ × ℤ) :
    ((Bint a b c u y : ℤ) : ZMod p) = bbar p a b c v (redp p y) := by
  subst hu
  unfold Bint bbar redp
  push_cast
  ring

theorem cast_dvd_iff (z : ℤ) : ((z : ℤ) : ZMod p) = 0 ↔ (p : ℤ) ∣ z := ZMod.intCast_zmod_eq_zero_iff_dvd z p

omit hpr in
/-- `divp q (smulp q x) = x` for any `q ≠ 0` (used at `q = p²`). -/
theorem divq_smulq {q : ℕ} (hq : q ≠ 0) (x : ℤ × ℤ × ℤ) : divp q (smulp q x) = x := by
  have h : (q : ℤ) ≠ 0 := by exact_mod_cast hq
  unfold smulp divp
  rw [Int.mul_ediv_cancel_left _ h, Int.mul_ediv_cancel_left _ h, Int.mul_ediv_cancel_left _ h]

/-- **A combination `t v̂ + p y` with `p ∣ B(v̂, y)` is in `p L_v`.** -/
theorem inL_comb {v : ZMod p × ZMod p × ZMod p} (hv : v ≠ 0) {u : ℤ × ℤ × ℤ} (hu : redp p u = v) (hQ : (p : ℤ) ^ 2 ∣ Qf a b c u)
    (t : ℤ) {y : ℤ × ℤ × ℤ} (hB : (p : ℤ) ∣ Bint a b c u y) : InL p a b c v (comb p t u y) := by
  have hp0 : ((p : ℤ) : ZMod p) = 0 := by simp
  have hred : redp p (comb p t u y) = (t : ZMod p) • v := by
    rw [← hu]; unfold redp comb; simp only [Prod.smul_mk, smul_eq_mul]; push_cast; simp
  by_cases ht : (t : ZMod p) = 0
  · right
    obtain ⟨s, hs⟩ := (cast_dvd_iff t).1 ht
    refine ⟨by rw [hred, ht, zero_smul], ?_⟩
    set z : ℤ × ℤ × ℤ := (s * u.1 + y.1, s * u.2.1 + y.2.1, s * u.2.2 + y.2.2) with hz
    have hx : comb p t u y = smulp p z := by unfold comb smulp; rw [hs, hz]; ext <;> simp <;> ring
    rw [hx, Sv_smulp, sq_cast_zero_iff, Sv_cast, ← Bint_cast hu, cast_dvd_iff]
    have e : Bint a b c u z = s * Qf a b c u + Bint a b c u y := by rw [hz]; unfold Bint Qf; ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ((dvd_pow_self (p : ℤ) two_ne_zero).trans hQ) s) hB
  · left
    exact ⟨by rw [hred]; exact smul_ne_zero ht hv, (t : ZMod p), ht, hred⟩

/-- **Every vector of `p L_v` of norm `≡ 0 mod p²` is such a combination.** -/
theorem comb_of_inL (hp2 : p ≠ 2) {v : ZMod p × ZMod p × ZMod p} {u : ℤ × ℤ × ℤ} (hu : redp p u = v)
    (hQ : (p : ℤ) ^ 2 ∣ Qf a b c u) {x : ℤ × ℤ × ℤ} (hx : InL p a b c v x) (hq : (p : ℤ) ^ 2 ∣ Qf a b c x) :
    ∃ t : ℤ, ∃ y : ℤ × ℤ × ℤ, x = comb p t u y ∧ (p : ℤ) ∣ Bint a b c u y := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hpr.out
  rcases hx with ⟨_, s, hs0, hs⟩ | ⟨h0, hS⟩
  · set t : ℤ := (s.val : ℤ) with ht
    have hts : (t : ZMod p) = s := by rw [ht]; simp
    have hd : ∀ (xi ui : ℤ), (xi : ZMod p) = s * (ui : ZMod p) → (p : ℤ) ∣ xi - t * ui := fun xi ui h => by
      rw [← cast_dvd_iff]; push_cast; rw [h, hts]; ring
    rw [← hu] at hs
    unfold redp at hs
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hs
    obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩, ⟨k3, hk3⟩⟩ := And.intro (hd _ _ hs.1) (And.intro (hd _ _ hs.2.1) (hd _ _ hs.2.2))
    refine ⟨t, (k1, k2, k3), by unfold comb; ext <;> simp <;> linarith, ?_⟩
    have hxe : x = comb p t u (k1, k2, k3) := by unfold comb; ext <;> simp <;> linarith
    rw [hxe, Qf_comb] at hq
    have h1 : (p : ℤ) ^ 2 ∣ t ^ 2 * Qf a b c u := dvd_mul_of_dvd_right hQ _
    have h2 : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * Qf a b c (k1, k2, k3) := dvd_mul_right _ _
    have h3 : (p : ℤ) ^ 2 ∣ 2 * t * p * Bint a b c u (k1, k2, k3) := by
      have h := dvd_sub (dvd_sub hq h1) h2
      have e : t ^ 2 * Qf a b c u + 2 * t * p * Bint a b c u (k1, k2, k3) + (p : ℤ) ^ 2 * Qf a b c (k1, k2, k3) -
          t ^ 2 * Qf a b c u - (p : ℤ) ^ 2 * Qf a b c (k1, k2, k3) = 2 * t * p * Bint a b c u (k1, k2, k3) := by ring
      rwa [e] at h
    have h4 : (p : ℤ) ∣ 2 * t * Bint a b c u (k1, k2, k3) := by
      rw [sq, show 2 * t * (p : ℤ) * Bint a b c u (k1, k2, k3) = (p : ℤ) * (2 * t * Bint a b c u (k1, k2, k3)) by ring] at h3
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hpr.out.ne_zero)).1 h3
    rcases hpz.dvd_or_dvd h4 with h5 | h5
    · rcases hpz.dvd_or_dvd h5 with h6 | h6
      · exfalso
        have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h6
        have h7 := hpr.out.two_le
        omega
      · exact absurd (by rw [← hts]; exact (cast_dvd_iff t).2 h6) hs0
    · exact h5
  · refine ⟨0, divp p x, ?_, ?_⟩
    · calc x = smulp p (divp p x) := (smulp_divp h0).symm
        _ = comb p 0 u (divp p x) := by unfold smulp comb; simp
    · rw [← cast_dvd_iff, Bint_cast hu, ← Sv_cast, ← sq_cast_zero_iff, ← Sv_smulp, smulp_divp h0]
      exact hS

/-- **A certificate at any odd prime.** -/
theorem count_of_certP (hp2 : p ≠ 2) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) {v : ZMod p × ZMod p × ZMod p} (hv : v ≠ 0)
    (Qt : ℤ × ℤ × ℤ → ℤ) (hbox : ∀ (w : ℤ × ℤ × ℤ) (m : ℕ), Qt w = m → w ∈ tripleBox m)
    (u : ℤ × ℤ × ℤ) (hu : redp p u = v) (hQu : (p : ℤ) ^ 2 ∣ Qf a b c u) (M N Y D : Matrix (Fin 3) (Fin 3) ℤ)
    (T C β : ℤ × ℤ × ℤ) (γ : ℤ × ℤ × ℤ)
    (hQ : ∀ w, Qf a b c (lin M w) = (p : ℤ) ^ 2 * Qt w)
    (hNM : ∀ w, lin N (lin M w) = smulp (p ^ 2) w) (hMN : ∀ x, lin M (lin N x) = smulp (p ^ 2) x)
    (hcol : ∀ w, lin M w = comb p (T.1 * w.1 + T.2.1 * w.2.1 + T.2.2 * w.2.2) u (lin Y w))
    (hBY : ∀ w, Bint a b c u (lin Y w) = (p : ℤ) * (β.1 * w.1 + β.2.1 * w.2.1 + β.2.2 * w.2.2))
    (hNu : lin N u = smulp (p ^ 2) γ)
    (hrow : ∀ y, lin N y = (C.1 * Bint a b c u y + (p : ℤ) * (lin D y).1, C.2.1 * Bint a b c u y + (p : ℤ) * (lin D y).2.1,
      C.2.2 * Bint a b c u y + (p : ℤ) * (lin D y).2.2)) (n : ℕ) :
    (nbrSet p a b c v n).card = ((tripleBox n).filter fun w => Qt w = n).card := by
  symm
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpr.out.ne_zero
  have hp20 : ((p ^ 2 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hpr.out.ne_zero
  have hp2n : p ^ 2 ≠ 0 := pow_ne_zero 2 hpr.out.ne_zero
  have hlin : ∀ (t : ℤ) (y : ℤ × ℤ × ℤ), lin N (comb p t u y) =
      (t * (lin N u).1 + (p : ℤ) * (lin N y).1, t * (lin N u).2.1 + (p : ℤ) * (lin N y).2.1,
        t * (lin N u).2.2 + (p : ℤ) * (lin N y).2.2) := fun t y => by
    unfold lin comb; ext <;> simp <;> ring
  -- `N` carries `p L_v` into `p² ℤ³`
  have hdiv : ∀ x, InL p a b c v x → (p : ℤ) ^ 2 ∣ Qf a b c x →
      lin M (divp (p ^ 2) (lin N x)) = x ∧ lin N x = smulp (p ^ 2) (divp (p ^ 2) (lin N x)) := fun x hx hq => by
    obtain ⟨t, y, rfl, hB⟩ := comb_of_inL hp2 hu hQu hx hq
    obtain ⟨k, hk⟩ := hB
    have e : lin N (comb p t u y) = smulp (p ^ 2) ((t * γ.1 + C.1 * k + (lin D y).1), (t * γ.2.1 + C.2.1 * k + (lin D y).2.1),
        (t * γ.2.2 + C.2.2 * k + (lin D y).2.2)) := by
      rw [hlin, hNu, hrow y, hk]; unfold smulp; push_cast; ext <;> simp <;> ring
    have e2 : divp (p ^ 2) (lin N (comb p t u y)) = ((t * γ.1 + C.1 * k + (lin D y).1), (t * γ.2.1 + C.2.1 * k + (lin D y).2.1),
        (t * γ.2.2 + C.2.2 * k + (lin D y).2.2)) := by rw [e]; exact divq_smulq hp2n _
    refine ⟨?_, by rw [e2]; exact e⟩
    have h3 := hMN (comb p t u y)
    rw [e] at h3
    have h4 : ∀ z, lin M (smulp (p ^ 2) z) = smulp (p ^ 2) (lin M z) := fun z => by
      simp only [lin, smulp, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
    rw [h4] at h3
    unfold smulp at h3
    simp only [Prod.mk.injEq] at h3
    obtain ⟨f1, f2, f3⟩ := h3
    rw [e2]
    ext
    · exact mul_left_cancel₀ hp20 f1
    · exact mul_left_cancel₀ hp20 f2
    · exact mul_left_cancel₀ hp20 f3
  have hmem : ∀ w, InL p a b c v (lin M w) := fun w => by
    rw [hcol]
    exact inL_comb hv hu hQu _ ⟨_, hBY w⟩
  refine card_nbij' (lin M) (fun x => divp (p ^ 2) (lin N x)) (fun w hw => ?_) (fun x hx => ?_) (fun w _ => ?_) (fun x hx => ?_)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, nbrSet] at hw ⊢
    have hq : Qf a b c (lin M w) = ((p ^ 2 * n : ℕ) : ℤ) := by rw [hQ, hw.2]; push_cast; ring
    exact ⟨mem_tripleBox_diag ha hb hc hq, hq, hmem w⟩
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, nbrSet] at hx ⊢
    obtain ⟨-, hq, hl⟩ := hx
    have hq2 : (p : ℤ) ^ 2 ∣ Qf a b c x := by rw [hq]; push_cast; exact Dvd.intro _ rfl
    obtain ⟨e1, -⟩ := hdiv x hl hq2
    have hqt : Qt (divp (p ^ 2) (lin N x)) = n := by
      have h := hQ (divp (p ^ 2) (lin N x))
      rw [e1, hq] at h
      push_cast at h
      exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h.symm
    exact ⟨hbox _ _ hqt, hqt⟩
  · show divp (p ^ 2) (lin N (lin M w)) = w
    rw [hNM w]; exact divq_smulq hp2n w
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_coe, nbrSet] at hx
    obtain ⟨-, hq, hl⟩ := hx
    have hq2 : (p : ℤ) ^ 2 ∣ Qf a b c x := by rw [hq]; push_cast; exact Dvd.intro _ rfl
    exact (hdiv x hl hq2).1

/-- **The neighbour depends only on the line of `v`.** -/
theorem nbrCount_smul {t : ZMod p} (ht : t ≠ 0) (v : ZMod p × ZMod p × ZMod p) (n : ℕ) :
    nbrCount p a b c (t • v) n = nbrCount p a b c v n := by
  unfold nbrCount
  congr 1
  · congr 1
    apply filter_congr
    intro x _
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    constructor
    · rintro ⟨s, hs, h⟩; exact ⟨s * t, mul_ne_zero hs ht, by rw [h, smul_smul]⟩
    · rintro ⟨s, hs, h⟩
      exact ⟨s * t⁻¹, mul_ne_zero hs (inv_ne_zero ht), by rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ ht, mul_one]⟩
  · congr 1
    apply filter_congr
    intro x _
    apply and_congr_right; intro _
    have e : bbar p a b c (t • v) (redp p x) = t * bbar p a b c v (redp p x) := by
      unfold bbar; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e, mul_eq_zero, or_iff_right ht]

/-! ### Lines of the conic -/

theorem iso_mem_iffP (v : ZMod p × ZMod p × ZMod p) : v ∈ isoStar p a b c ↔ v ≠ 0 ∧ qbar p a b c v = 0 := by
  unfold isoStar; rw [mem_filter]; simp

theorem qbar_smul (t : ZMod p) (v : ZMod p × ZMod p × ZMod p) : qbar p a b c (t • v) = t ^ 2 * qbar p a b c v := by
  unfold qbar; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem smul_inj {r : ZMod p × ZMod p × ZMod p} (hr : r ≠ 0) {t s : ZMod p} (h : t • r = s • r) : t = s := by
  obtain ⟨x, y, z⟩ := r
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · have hz : z ≠ 0 := fun hz => hr (by simp [hx, hy, hz])
      exact mul_right_cancel₀ hz h.2.2
    · exact mul_right_cancel₀ hy h.2.1
  · exact mul_right_cancel₀ hx h.1

theorem smul_iso {t : ZMod p} (ht : t ≠ 0) {r : ZMod p × ZMod p × ZMod p} (hr : r ≠ 0 ∧ qbar p a b c r = 0) :
    t • r ≠ 0 ∧ qbar p a b c (t • r) = 0 := by
  refine ⟨fun h => ht (smul_inj hr.1 (by rw [h, zero_smul])), by rw [qbar_smul, hr.2, mul_zero]⟩

/-- **Every isotropic vector is a multiple of a normalized one**, `(1, y, z)` or `(0, 1, z)`: so a list of normalized
representatives is checked over `p²` points, not `p³`. -/
theorem iso_rep (R : Finset (ZMod p × ZMod p × ZMod p)) (hc : (c : ZMod p) ≠ 0)
    (h1 : ∀ y z : ZMod p, qbar p a b c ((1 : ZMod p), y, z) = 0 → ((1 : ZMod p), y, z) ∈ R)
    (h0 : ∀ z : ZMod p, qbar p a b c ((0 : ZMod p), (1 : ZMod p), z) = 0 → ((0 : ZMod p), (1 : ZMod p), z) ∈ R)
    (v : ZMod p × ZMod p × ZMod p) (hv : v ≠ 0 ∧ qbar p a b c v = 0) : ∃ t : ZMod p, t ≠ 0 ∧ ∃ r ∈ R, v = t • r := by
  obtain ⟨x, y, z⟩ := v
  obtain ⟨hv0, hq⟩ := hv
  by_cases hx : x = 0
  · subst hx
    by_cases hy : y = 0
    · subst hy
      exfalso; apply hv0
      have h : (c : ZMod p) * z ^ 2 = 0 := by unfold qbar at hq; simpa using hq
      have hz : z = 0 := by
        rcases mul_eq_zero.1 h with h | h
        · exact absurd h hc
        · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
      simp [hz]
    · refine ⟨y, hy, ((0 : ZMod p), (1 : ZMod p), y⁻¹ * z), h0 _ ?_, ?_⟩
      · have e : ((0 : ZMod p), (1 : ZMod p), y⁻¹ * z) = y⁻¹ • ((0 : ZMod p), y, z) := by
          simp [inv_mul_cancel₀ hy]
        rw [e, qbar_smul, hq, mul_zero]
      · simp [← mul_assoc, mul_inv_cancel₀ hy]
  · refine ⟨x, hx, ((1 : ZMod p), x⁻¹ * y, x⁻¹ * z), h1 _ _ ?_, ?_⟩
    · have e : ((1 : ZMod p), x⁻¹ * y, x⁻¹ * z) = x⁻¹ • (x, y, z) := by simp [inv_mul_cancel₀ hx]
      rw [e, qbar_smul, hq, mul_zero]
    · simp [← mul_assoc, mul_inv_cancel₀ hx]

/-- The nonzero multiples of `r`. -/
def lineOf (r : ZMod p × ZMod p × ZMod p) : Finset (ZMod p × ZMod p × ZMod p) := (univ.erase (0 : ZMod p)).image fun t => t • r

theorem mem_lineOf {r : ZMod p × ZMod p × ZMod p} {t : ZMod p} (ht : t ≠ 0) : t • r ∈ lineOf r :=
  mem_image.2 ⟨t, mem_erase.2 ⟨ht, mem_univ _⟩, rfl⟩

theorem card_lineOf {r : ZMod p × ZMod p × ZMod p} (hr : r ≠ 0) : (lineOf r).card = p - 1 := by
  unfold lineOf
  rw [card_image_of_injective _ (fun t s h => smul_inj hr h), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]

/-- **Distinct lines are disjoint, so a union of `k` lines has `k (p − 1)` vectors.** -/
theorem card_lines (R : Finset (ZMod p × ZMod p × ZMod p)) (hR : ∀ r ∈ R, r ≠ 0)
    (hd : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∀ t : ZMod p, t • r ≠ r') : (R.biUnion lineOf).card = R.card * (p - 1) := by
  rw [card_biUnion]
  · rw [sum_congr rfl (fun r hr => card_lineOf (hR r hr)), sum_const, smul_eq_mul]
  · intro r hr r' hr' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    simp only [lineOf, mem_image, mem_erase] at hw hw'
    obtain ⟨t, ⟨ht, -⟩, rfl⟩ := hw
    obtain ⟨s, ⟨hs, -⟩, he⟩ := hw'
    apply hd r (mem_coe.1 hr) r' (mem_coe.1 hr') hne (s⁻¹ * t)
    rw [mul_smul, ← he, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- A normalized representative: first nonzero coordinate `1`. -/
def Normed (r : ZMod p × ZMod p × ZMod p) : Prop := r.1 = 1 ∨ (r.1 = 0 ∧ r.2.1 = 1)

/-- **Two normalized representatives of one line are equal.** -/
theorem normed_eq {r r' : ZMod p × ZMod p × ZMod p} (hr : Normed r) (hr' : Normed r') {t : ZMod p} (h : t • r = r') :
    r = r' := by
  have ht : t = 1 := by
    obtain ⟨x, y, z⟩ := r
    obtain ⟨x', y', z'⟩ := r'
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
    simp only [Normed] at hr hr'
    rcases hr with rfl | ⟨rfl, rfl⟩ <;> rcases hr' with rfl | ⟨rfl, rfl⟩
    · simpa using h.1
    · have h0 : t = 0 := by simpa using h.1
      subst h0; simp at h
    · simp at h
    · simpa using h.2.1
  rw [← h, ht, one_smul]

theorem disj_of_normed (R : Finset (ZMod p × ZMod p × ZMod p)) (hN : ∀ r ∈ R, Normed r) :
    ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∀ t : ZMod p, t • r ≠ r' :=
  fun r hr r' hr' hne _ h => hne (normed_eq (hN r hr) (hN r' hr') h)

end General


/-! ## The prime `5` -/

section P5

instance fact_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ### The 12 certificates, one per line of each conic (found by search, each checked here) -/

theorem cnt5_L0_0_1_1 (n : ℕ) : nbrCount 5 1 2 8 ((0 : ZMod 5), (1 : ZMod 5), (1 : ZMod 5)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((0 : ℤ), (1 : ℤ), (16 : ℤ)) (by decide) (by decide) !![-5, 0, 0; 0, -3, -8; 0, 2, -3] !![-5, 0, 0; 0, -3, 8; 0, -2, -3] !![-1, 0, 0; 0, -1, -2; 0, -6, -7] !![-1, 0, 0; 0, -1, -24; 0, -2, -103] ((0 : ℤ), (2 : ℤ), (2 : ℤ)) ((0 : ℤ), (1 : ℤ), (4 : ℤ)) ((0 : ℤ), (-154 : ℤ), (-180 : ℤ)) ((0 : ℤ), (5 : ℤ), (-2 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt5_L0_0_1_4 (n : ℕ) : nbrCount 5 1 2 8 ((0 : ZMod 5), (1 : ZMod 5), (4 : ZMod 5)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((0 : ℤ), (1 : ℤ), (9 : ℤ)) (by decide) (by decide) !![-5, 0, 0; 0, -3, -8; 0, -2, 3] !![-5, 0, 0; 0, -3, -8; 0, -2, 3] !![-1, 0, 0; 0, -1, -2; 0, -4, -3] !![-1, 0, 0; 0, -1, -16; 0, -2, -57] ((0 : ℤ), (2 : ℤ), (2 : ℤ)) ((0 : ℤ), (1 : ℤ), (4 : ℤ)) ((0 : ℤ), (-58 : ℤ), (-44 : ℤ)) ((0 : ℤ), (-3 : ℤ), (1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt5_L0_1_1_2 (n : ℕ) : nbrCount 5 1 2 8 ((1 : ZMod 5), (1 : ZMod 5), (2 : ZMod 5)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (1 : ℤ), (22 : ℤ)) (by decide) (by decide) !![-3, -4, -8; 2, 1, -8; -1, 2, -1] !![-3, 4, -8; -2, 1, 8; -1, -2, -1] !![-1, -1, -2; 0, 0, -2; -9, -4, -9] !![-1, 0, -72; -1, -1, -104; -1, -2, -141] ((2 : ℤ), (1 : ℤ), (2 : ℤ)) ((2 : ℤ), (3 : ℤ), (4 : ℤ)) ((-317 : ℤ), (-141 : ℤ), (-318 : ℤ)) ((-7 : ℤ), (7 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt5_L0_1_1_3 (n : ℕ) : nbrCount 5 1 2 8 ((1 : ZMod 5), (1 : ZMod 5), (3 : ZMod 5)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (1 : ℤ), (3 : ℤ)) (by decide) (by decide) !![-3, -4, -8; 2, 1, -8; 1, -2, 1] !![-3, 4, 8; -2, 1, -8; -1, -2, 1] !![-1, -1, -2; 0, 0, -2; -1, -1, -1] !![-1, 0, -8; -1, -1, -16; -1, -2, -19] ((2 : ℤ), (1 : ℤ), (2 : ℤ)) ((2 : ℤ), (3 : ℤ), (4 : ℤ)) ((-5 : ℤ), (-5 : ℤ), (-6 : ℤ)) ((1 : ℤ), (-1 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt5_L0_1_4_2 (n : ℕ) : nbrCount 5 1 2 8 ((1 : ZMod 5), (4 : ZMod 5), (2 : ZMod 5)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (4 : ℤ), (7 : ℤ)) (by decide) (by decide) !![-3, -4, -8; -2, -1, 8; -1, 2, -1] !![-3, -4, -8; -2, -1, 8; -1, 2, -1] !![-1, -1, -2; -2, -1, 0; -3, -1, -3] !![-1, -4, -24; -1, -5, -32; -1, -6, -45] ((2 : ℤ), (1 : ℤ), (2 : ℤ)) ((2 : ℤ), (3 : ℤ), (4 : ℤ)) ((-37 : ℤ), (-13 : ℤ), (-34 : ℤ)) ((-3 : ℤ), (2 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt5_L0_1_4_3 (n : ℕ) : nbrCount 5 1 2 8 ((1 : ZMod 5), (4 : ZMod 5), (3 : ZMod 5)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (4 : ℤ), (18 : ℤ)) (by decide) (by decide) !![-3, -4, -8; -2, -1, 8; 1, -2, 1] !![-3, -4, 8; -2, -1, -8; -1, 2, 1] !![-1, -1, -2; -2, -1, 0; -7, -4, -7] !![-1, -4, -56; -1, -5, -88; -1, -6, -115] ((2 : ℤ), (1 : ℤ), (2 : ℤ)) ((2 : ℤ), (3 : ℤ), (4 : ℤ)) ((-205 : ℤ), (-117 : ℤ), (-202 : ℤ)) ((5 : ℤ), (-6 : ℤ), (1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt5_L_0_1_2 (n : ℕ) : nbrCount 5 1 2 32 ((0 : ZMod 5), (1 : ZMod 5), (2 : ZMod 5)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((0 : ℤ), (1 : ℤ), (17 : ℤ)) (by decide) (by decide) !![-5, 0, 0; 0, -3, -16; 0, -1, 3] !![-5, 0, 0; 0, -3, -16; 0, -1, 3] !![-1, 0, 0; 0, -1, -4; 0, -7, -13] !![-1, 0, 0; 0, -1, -112; 0, -1, -217] ((0 : ℤ), (2 : ℤ), (4 : ℤ)) ((0 : ℤ), (1 : ℤ), (2 : ℤ)) ((0 : ℤ), (-762 : ℤ), (-1416 : ℤ)) ((0 : ℤ), (-11 : ℤ), (2 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt5_L_0_1_3 (n : ℕ) : nbrCount 5 1 2 32 ((0 : ZMod 5), (1 : ZMod 5), (3 : ZMod 5)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((0 : ℤ), (1 : ℤ), (8 : ℤ)) (by decide) (by decide) !![-5, 0, 0; 0, -3, -16; 0, 1, -3] !![-5, 0, 0; 0, -3, 16; 0, -1, -3] !![-1, 0, 0; 0, -1, -4; 0, -3, -7] !![-1, 0, 0; 0, -1, -48; 0, -1, -103] ((0 : ℤ), (2 : ℤ), (4 : ℤ)) ((0 : ℤ), (1 : ℤ), (2 : ℤ)) ((0 : ℤ), (-154 : ℤ), (-360 : ℤ)) ((0 : ℤ), (5 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt5_L_1_1_1 (n : ℕ) : nbrCount 5 1 2 32 ((1 : ZMod 5), (1 : ZMod 5), (1 : ZMod 5)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (1 : ℤ), (11 : ℤ)) (by decide) (by decide) !![-4, -6, -5; 1, 4, -10; 1, -1, 0] !![-2, 1, 16; -2, 1, -9; -1, -2, -2] !![-1, -2, -1; 0, 0, -2; -2, -9, 0] !![-1, -1, -208; -1, -1, -213; -1, -2, -282] ((1 : ℤ), (4 : ℤ), (0 : ℤ)) ((3 : ℤ), (3 : ℤ), (4 : ℤ)) ((-141 : ℤ), (-634 : ℤ), (-1 : ℤ)) ((7 : ℤ), (-4 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt5_L_1_1_4 (n : ℕ) : nbrCount 5 1 2 32 ((1 : ZMod 5), (1 : ZMod 5), (4 : ZMod 5)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (1 : ℤ), (14 : ℤ)) (by decide) (by decide) !![-4, -6, -5; 1, 4, -10; -1, 1, 0] !![-2, 1, -16; -2, 1, 9; -1, -2, 2] !![-1, -2, -1; 0, 0, -2; -3, -11, 0] !![-1, -1, -272; -1, -1, -267; -1, -2, -358] ((1 : ℤ), (4 : ℤ), (0 : ℤ)) ((3 : ℤ), (3 : ℤ), (4 : ℤ)) ((-269 : ℤ), (-986 : ℤ), (-1 : ℤ)) ((-9 : ℤ), (5 : ℤ), (1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt5_L_1_4_1 (n : ℕ) : nbrCount 5 1 2 32 ((1 : ZMod 5), (4 : ZMod 5), (1 : ZMod 5)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (4 : ℤ), (16 : ℤ)) (by decide) (by decide) !![-4, -6, -5; -1, -4, 10; 1, -1, 0] !![-2, -1, 16; -2, -1, -9; -1, 2, -2] !![-1, -2, -1; -1, -4, 2; -3, -13, 0] !![-1, -5, -304; -1, -5, -309; -1, -6, -410] ((1 : ℤ), (4 : ℤ), (0 : ℤ)) ((3 : ℤ), (3 : ℤ), (4 : ℤ)) ((-309 : ℤ), (-1338 : ℤ), (3 : ℤ)) ((10 : ℤ), (-6 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt5_L_1_4_4 (n : ℕ) : nbrCount 5 1 2 32 ((1 : ZMod 5), (4 : ZMod 5), (4 : ZMod 5)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (4 : ℤ), (9 : ℤ)) (by decide) (by decide) !![-4, -6, -5; -1, -4, 10; -1, 1, 0] !![-2, -1, -16; -2, -1, 9; -1, 2, 2] !![-1, -2, -1; -1, -4, 2; -2, -7, 0] !![-1, -5, -176; -1, -5, -171; -1, -6, -230] ((1 : ℤ), (4 : ℤ), (0 : ℤ)) ((3 : ℤ), (3 : ℤ), (4 : ℤ)) ((-117 : ℤ), (-410 : ℤ), (3 : ℤ)) ((-6 : ℤ), (3 : ℤ), (1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n


/-! ### The neighbour classes at `5` -/

/-- The 6 lines of the conic of `Λ₀` mod `5`, by normalized representatives. -/
def R0_5 : Finset (ZMod 5 × ZMod 5 × ZMod 5) := {((0 : ZMod 5), (1 : ZMod 5), (1 : ZMod 5)), ((0 : ZMod 5), (1 : ZMod 5), (4 : ZMod 5)), ((1 : ZMod 5), (1 : ZMod 5), (2 : ZMod 5)), ((1 : ZMod 5), (1 : ZMod 5), (3 : ZMod 5)), ((1 : ZMod 5), (4 : ZMod 5), (2 : ZMod 5)), ((1 : ZMod 5), (4 : ZMod 5), (3 : ZMod 5))}

/-- The 2 lines of the conic of `Λ` mod `5` whose neighbour is `Λ`. -/
def RS_5 : Finset (ZMod 5 × ZMod 5 × ZMod 5) := {((0 : ZMod 5), (1 : ZMod 5), (2 : ZMod 5)), ((0 : ZMod 5), (1 : ZMod 5), (3 : ZMod 5))}

/-- The 4 lines of the conic of `Λ` mod `5` whose neighbour is `Λ'`. -/
def RP_5 : Finset (ZMod 5 × ZMod 5 × ZMod 5) := {((1 : ZMod 5), (1 : ZMod 5), (1 : ZMod 5)), ((1 : ZMod 5), (1 : ZMod 5), (4 : ZMod 5)), ((1 : ZMod 5), (4 : ZMod 5), (1 : ZMod 5)), ((1 : ZMod 5), (4 : ZMod 5), (4 : ZMod 5))}

/-- The vectors on the lines `RS_5`. -/
def S5 : Finset (ZMod 5 × ZMod 5 × ZMod 5) := RS_5.biUnion lineOf

theorem iso8_five (v : ZMod 5 × ZMod 5 × ZMod 5) (hv : v ∈ isoStar 5 1 2 8) : ∃ t : ZMod 5, t ≠ 0 ∧ ∃ r ∈ R0_5, v = t • r :=
  iso_rep R0_5 (by decide) (by unfold R0_5; decide +kernel) (by unfold R0_5; decide +kernel) v ((iso_mem_iffP v).1 hv)

theorem iso32_five (v : ZMod 5 × ZMod 5 × ZMod 5) (hv : v ∈ isoStar 5 1 2 32) :
    ∃ t : ZMod 5, t ≠ 0 ∧ ∃ r ∈ RS_5 ∪ RP_5, v = t • r :=
  iso_rep (RS_5 ∪ RP_5) (by decide) (by unfold RS_5 RP_5; decide +kernel) (by unfold RS_5 RP_5; decide +kernel) v
    ((iso_mem_iffP v).1 hv)

theorem RS5_ok : ∀ r ∈ RS_5, (r ≠ 0 ∧ qbar 5 1 2 32 r = 0) ∧ Normed r := by
  intro r hr
  simp only [RS_5, mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl <;> exact ⟨⟨by decide, by decide⟩, by unfold Normed; decide⟩

theorem RS5_iso : ∀ r ∈ RS_5, r ≠ 0 ∧ qbar 5 1 2 32 r = 0 := fun r hr => (RS5_ok r hr).1

/-- **The neighbour classes of Tunnell's genus at `5`**, with nothing assumed: every neighbour of `Λ₀` is `Λ₀`; of the 6
lines of `Λ`, 2 give `Λ` and 4 give `Λ'`. -/
theorem tunnellNeighbours_five : TunnellNeighbours 5 S5 := by
  refine ⟨fun v hv n _ => ?_, fun v hv => ?_, fun v hv n _ => ?_, fun v hv n _ => ?_⟩
  · obtain ⟨t, ht, r, hr, rfl⟩ := iso8_five v hv
    rw [nbrCount_smul ht]
    simp only [R0_5, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cnt5_L0_0_1_1 n
    · exact cnt5_L0_0_1_4 n
    · exact cnt5_L0_1_1_2 n
    · exact cnt5_L0_1_1_3 n
    · exact cnt5_L0_1_4_2 n
    · exact cnt5_L0_1_4_3 n
  · simp only [S5, lineOf, mem_biUnion, mem_image, mem_erase] at hv
    obtain ⟨r, hr, t, ⟨ht, -⟩, rfl⟩ := hv
    exact (iso_mem_iffP _).2 (smul_iso ht (RS5_iso r hr))
  · simp only [S5, lineOf, mem_biUnion, mem_image, mem_erase] at hv
    obtain ⟨r, hr, t, ⟨ht, -⟩, rfl⟩ := hv
    rw [nbrCount_smul ht]
    simp only [RS_5, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact cnt5_L_0_1_2 n
    · exact cnt5_L_0_1_3 n
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    obtain ⟨t, ht, r, hr, rfl⟩ := iso32_five v h1
    rcases mem_union.1 hr with hr | hr
    · exact absurd (mem_biUnion.2 ⟨r, hr, mem_lineOf ht⟩) h2
    · rw [nbrCount_smul ht]
      simp only [RP_5, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact cnt5_L_1_1_1 n
      · exact cnt5_L_1_1_4 n
      · exact cnt5_L_1_4_1 n
      · exact cnt5_L_1_4_4 n

theorem card_S5 : S5.card = 8 := by
  rw [S5, card_lines RS_5 (fun r hr => (RS5_iso r hr).1) (disj_of_normed RS_5 (fun r hr => (RS5_ok r hr).2))]
  rfl

theorem card_iso_sdiff5 : (isoStar 5 1 2 32 \ S5).card = 16 := by
  have h1 := card_sdiff_add_card_eq_card tunnellNeighbours_five.2.1
  have h2 := card_isoStar (p := 5) (a := 1) (b := 2) (c := 32) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  rw [card_S5] at h1
  have h1' : (((isoStar 5 1 2 32 \ S5).card : ℕ) : ℤ) + 8 = ((isoStar 5 1 2 32).card : ℤ) := by exact_mod_cast h1
  have h2' : ((isoStar 5 1 2 32).card : ℤ) = 24 := by rw [h2]; norm_num
  omega

/-- **`T(25)` has eigenvalue `-2` on Tunnell's class difference**, with nothing assumed:
`(8 − 16)/(5 − 1) = -2`. -/
theorem tunnell_eigen_five {n : ℕ} (hn : n % 2 = 1) :
    (((repCount 2 32 (5 ^ 2 * n) : ℤ) - repCount' 2 (5 ^ 2 * n)) +
        quadraticChar (ZMod 5) (-(n : ZMod 5)) * ((repCount 2 32 n : ℤ) - repCount' 2 n) +
        if 5 ^ 2 ∣ n then (5 : ℤ) * ((repCount 2 32 (n / 5 ^ 2) : ℤ) - repCount' 2 (n / 5 ^ 2)) else 0) =
      (-2 : ℤ) * ((repCount 2 32 n : ℤ) - repCount' 2 n) := by
  have h := tunnell_difference_at (p := 5) (by norm_num) tunnellNeighbours_five hn
  rw [card_S5, card_iso_sdiff5] at h
  push_cast at h ⊢
  linarith

/-- **`GenusHeckeEigen` at `p = 5`**: the eigenvalue read off the neighbours is `5 + 1 − #E(𝔽_5)`; the trace of `y² = x³ − x` is `2A` for `5 = (-1)² + 2²`, the sign fixed by `8 ∣ #E` (`trace_zmod`). -/
theorem genusHeckeEigen_five : ∀ n : ℕ, n % 2 = 1 →
    let C : ℕ → ℤ := fun k => (repCount 2 32 k : ℤ) - repCount' 2 k
    C (5 ^ 2 * n) + jacobiSym (-(n : ℤ)) 5 * C n + (if 5 ^ 2 ∣ n then (5 : ℤ) * C (n / 5 ^ 2) else 0) =
      ((5 : ℤ) + 1 - Nat.card (curveMod 5 1).toAffine.Point) * C n := by
  intro n hn
  simp only
  have ht := RH.GaussianFrobenius.trace_zmod (p := 5) (A := -1) (B := 2) (by norm_num) (by norm_num) (by decide) (by norm_num)
  have hc : curveMod 5 1 = shortCurve (-1 : ZMod 5) 0 := by simp [curveMod]
  have he : (((5 : ℤ) + 1 - Nat.card (curveMod 5 1).toAffine.Point) = -2) := by
    rw [hc]; unfold trace at ht; rw [ZMod.card] at ht; push_cast at ht; linarith
  have hj : jacobiSym (-(n : ℤ)) 5 = quadraticChar (ZMod 5) (-(n : ZMod 5)) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]; unfold legendreSym; push_cast; rfl
  rw [he, hj]
  exact tunnell_eigen_five hn

end P5


/-! ## The prime `7` -/

section P7

instance fact_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-! ### The 16 certificates, one per line of each conic (found by search, each checked here) -/

theorem cnt7_L0_1_1_2 (n : ℕ) : nbrCount 7 1 2 8 ((1 : ZMod 7), (1 : ZMod 7), (2 : ZMod 7)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (1 : ℤ), (30 : ℤ)) (by decide) (by decide) !![-3, -8, -8; 4, -1, -8; 1, -2, 5] !![-3, 8, 8; -4, -1, -8; -1, -2, 5] !![-1, -2, -2; 0, -1, -2; -17, -26, -25] !![-1, 0, -136; -1, -1, -104; -1, -2, -205] ((4 : ℤ), (6 : ℤ), (6 : ℤ)) ((4 : ℤ), (3 : ℤ), (6 : ℤ)) ((-583 : ℤ), (-892 : ℤ), (-858 : ℤ)) ((5 : ℤ), (-5 : ℤ), (3 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt7_L0_1_1_5 (n : ℕ) : nbrCount 7 1 2 8 ((1 : ZMod 7), (1 : ZMod 7), (5 : ZMod 7)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (1 : ℤ), (19 : ℤ)) (by decide) (by decide) !![-3, -8, -8; 4, -1, -8; -1, 2, -5] !![-3, 8, -8; -4, -1, 8; -1, -2, -5] !![-1, -2, -2; 0, -1, -2; -11, -16, -17] !![-1, 0, -88; -1, -1, -64; -1, -2, -131] ((4 : ℤ), (6 : ℤ), (6 : ℤ)) ((4 : ℤ), (3 : ℤ), (6 : ℤ)) ((-239 : ℤ), (-348 : ℤ), (-370 : ℤ)) ((-3 : ℤ), (3 : ℤ), (-2 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt7_L0_1_3_3 (n : ℕ) : nbrCount 7 1 2 8 ((1 : ZMod 7), (3 : ZMod 7), (3 : ZMod 7)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (3 : ℤ), (45 : ℤ)) (by decide) (by decide) !![-3, -4, -16; -2, -5, 8; -2, 2, 1] !![-3, -4, -16; -2, -5, 8; -2, 2, 1] !![-1, -1, -3; -2, -2, -1; -26, -19, -32] !![-1, -4, -208; -1, -5, -256; -1, -4, -257] ((4 : ℤ), (3 : ℤ), (5 : ℤ)) ((4 : ℤ), (5 : ℤ), (5 : ℤ)) ((-1339 : ℤ), (-979 : ℤ), (-1647 : ℤ)) ((-15 : ℤ), (7 : ℤ), (1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt7_L0_1_3_4 (n : ℕ) : nbrCount 7 1 2 8 ((1 : ZMod 7), (3 : ZMod 7), (4 : ZMod 7)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (3 : ℤ), (4 : ℤ)) (by decide) (by decide) !![-3, -4, -16; -2, -5, 8; 2, -2, -1] !![-3, -4, 16; -2, -5, -8; -2, 2, -1] !![-1, -1, -3; -2, -2, -1; -2, -2, -3] !![-1, -4, -16; -1, -5, -24; -1, -4, -23] ((4 : ℤ), (3 : ℤ), (5 : ℤ)) ((4 : ℤ), (5 : ℤ), (5 : ℤ)) ((-11 : ℤ), (-11 : ℤ), (-15 : ℤ)) ((1 : ℤ), (-1 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt7_L0_1_4_3 (n : ℕ) : nbrCount 7 1 2 8 ((1 : ZMod 7), (4 : ZMod 7), (3 : ZMod 7)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (4 : ℤ), (10 : ℤ)) (by decide) (by decide) !![-3, -4, -16; 2, 5, -8; -2, 2, 1] !![-3, 4, -16; -2, 5, 8; -2, -2, 1] !![-1, -1, -3; -2, -1, -4; -6, -4, -7] !![-1, -4, -48; -1, -5, -56; -1, -6, -57] ((4 : ℤ), (3 : ℤ), (5 : ℤ)) ((4 : ℤ), (5 : ℤ), (5 : ℤ)) ((-71 : ℤ), (-47 : ℤ), (-85 : ℤ)) ((-3 : ℤ), (2 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt7_L0_1_4_4 (n : ℕ) : nbrCount 7 1 2 8 ((1 : ZMod 7), (4 : ZMod 7), (4 : ZMod 7)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (4 : ℤ), (39 : ℤ)) (by decide) (by decide) !![-3, -4, -16; 2, 5, -8; 2, -2, -1] !![-3, 4, 16; -2, 5, -8; -2, -2, -1] !![-1, -1, -3; -2, -1, -4; -22, -17, -28] !![-1, -4, -176; -1, -5, -224; -1, -6, -223] ((4 : ℤ), (3 : ℤ), (5 : ℤ)) ((4 : ℤ), (5 : ℤ), (5 : ℤ)) ((-983 : ℤ), (-759 : ℤ), (-1253 : ℤ)) ((13 : ℤ), (-6 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt7_L0_1_6_2 (n : ℕ) : nbrCount 7 1 2 8 ((1 : ZMod 7), (6 : ZMod 7), (2 : ZMod 7)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (6 : ℤ), (37 : ℤ)) (by decide) (by decide) !![-3, -8, -8; -4, 1, 8; 1, -2, 5] !![-3, -8, 8; -4, 1, -8; -1, 2, 5] !![-1, -2, -2; -4, -5, -4; -21, -32, -31] !![-1, -8, -168; -1, -5, -128; -1, -10, -253] ((4 : ℤ), (6 : ℤ), (6 : ℤ)) ((4 : ℤ), (3 : ℤ), (6 : ℤ)) ((-895 : ℤ), (-1362 : ℤ), (-1318 : ℤ)) ((5 : ℤ), (-6 : ℤ), (4 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt7_L0_1_6_5 (n : ℕ) : nbrCount 7 1 2 8 ((1 : ZMod 7), (6 : ZMod 7), (5 : ZMod 7)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (6 : ℤ), (12 : ℤ)) (by decide) (by decide) !![-3, -8, -8; -4, 1, 8; -1, 2, -5] !![-3, -8, -8; -4, 1, 8; -1, 2, -5] !![-1, -2, -2; -4, -5, -4; -7, -10, -11] !![-1, -8, -56; -1, -5, -40; -1, -10, -83] ((4 : ℤ), (6 : ℤ), (6 : ℤ)) ((4 : ℤ), (3 : ℤ), (6 : ℤ)) ((-103 : ℤ), (-146 : ℤ), (-158 : ℤ)) ((-3 : ℤ), (2 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt7_L_1_1_1 (n : ℕ) : nbrCount 7 1 2 32 ((1 : ZMod 7), (1 : ZMod 7), (1 : ZMod 7)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (1 : ℤ), (15 : ℤ)) (by decide) (by decide) !![-8, -6, -5; -1, 8, -12; -1, 1, 2] !![-4, -1, -16; -2, 3, 13; -1, -2, 10] !![-2, -1, -1; -1, 1, -2; -13, -2, -4] !![-1, -1, -208; -1, -1, -341; -1, -2, -410] ((6 : ℤ), (1 : ℤ), (2 : ℤ)) ((3 : ℤ), (5 : ℤ), (6 : ℤ)) ((-892 : ℤ), (-137 : ℤ), (-275 : ℤ)) ((-5 : ℤ), (4 : ℤ), (3 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt7_L_1_1_6 (n : ℕ) : nbrCount 7 1 2 32 ((1 : ZMod 7), (1 : ZMod 7), (6 : ZMod 7)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (1 : ℤ), (34 : ℤ)) (by decide) (by decide) !![-8, -6, -5; -1, 8, -12; 1, -1, -2] !![-4, -1, 16; -2, 3, -13; -1, -2, -10] !![-2, -1, -1; -1, 1, -2; -29, -5, -10] !![-1, -1, -464; -1, -1, -779; -1, -2, -934] ((6 : ℤ), (1 : ℤ), (2 : ℤ)) ((3 : ℤ), (5 : ℤ), (6 : ℤ)) ((-4508 : ℤ), (-777 : ℤ), (-1555 : ℤ)) ((11 : ℤ), (-9 : ℤ), (-7 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt7_L_1_3_2 (n : ℕ) : nbrCount 7 1 2 32 ((1 : ZMod 7), (3 : ZMod 7), (2 : ZMod 7)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (3 : ℤ), (2 : ℤ)) (by decide) (by decide) !![-3, -4, -32; -2, -5, 16; 1, -1, -1] !![-3, -4, 32; -2, -5, -16; -1, 1, -1] !![-1, -1, -5; -2, -2, 1; -1, -1, -1] !![-1, -4, -32; -1, -5, -48; -1, -5, -55] ((4 : ℤ), (3 : ℤ), (3 : ℤ)) ((4 : ℤ), (5 : ℤ), (6 : ℤ)) ((-11 : ℤ), (-11 : ℤ), (-9 : ℤ)) ((1 : ℤ), (-1 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt7_L_1_3_5 (n : ℕ) : nbrCount 7 1 2 32 ((1 : ZMod 7), (3 : ZMod 7), (5 : ZMod 7)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (3 : ℤ), (47 : ℤ)) (by decide) (by decide) !![-3, -4, -32; -2, -5, 16; -1, 1, 1] !![-3, -4, -32; -2, -5, 16; -1, 1, 1] !![-1, -1, -5; -2, -2, 1; -27, -20, -20] !![-1, -4, -864; -1, -5, -1072; -1, -5, -1289] ((4 : ℤ), (3 : ℤ), (3 : ℤ)) ((4 : ℤ), (5 : ℤ), (6 : ℤ)) ((-5803 : ℤ), (-4299 : ℤ), (-4297 : ℤ)) ((-31 : ℤ), (15 : ℤ), (1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt7_L_1_4_2 (n : ℕ) : nbrCount 7 1 2 32 ((1 : ZMod 7), (4 : ZMod 7), (2 : ZMod 7)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (4 : ℤ), (44 : ℤ)) (by decide) (by decide) !![-3, -4, -32; 2, 5, -16; 1, -1, -1] !![-3, 4, 32; -2, 5, -16; -1, -1, -1] !![-1, -1, -5; -2, -1, -4; -25, -19, -19] !![-1, -4, -800; -1, -5, -1008; -1, -7, -1207] ((4 : ℤ), (3 : ℤ), (3 : ℤ)) ((4 : ℤ), (5 : ℤ), (6 : ℤ)) ((-5031 : ℤ), (-3823 : ℤ), (-3827 : ℤ)) ((29 : ℤ), (-14 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt7_L_1_4_5 (n : ℕ) : nbrCount 7 1 2 32 ((1 : ZMod 7), (4 : ZMod 7), (5 : ZMod 7)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (4 : ℤ), (5 : ℤ)) (by decide) (by decide) !![-3, -4, -32; 2, 5, -16; -1, 1, 1] !![-3, 4, -32; -2, 5, 16; -1, -1, 1] !![-1, -1, -5; -2, -1, -4; -3, -2, -2] !![-1, -4, -96; -1, -5, -112; -1, -7, -137] ((4 : ℤ), (3 : ℤ), (3 : ℤ)) ((4 : ℤ), (5 : ℤ), (6 : ℤ)) ((-71 : ℤ), (-47 : ℤ), (-51 : ℤ)) ((-3 : ℤ), (2 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt7_L_1_6_1 (n : ℕ) : nbrCount 7 1 2 32 ((1 : ZMod 7), (6 : ZMod 7), (1 : ZMod 7)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (6 : ℤ), (43 : ℤ)) (by decide) (by decide) !![-8, -6, -5; 1, -8, 12; -1, 1, 2] !![-4, 1, -16; -2, -3, 13; -1, 2, 10] !![-2, -1, -1; -5, -2, 0; -37, -6, -12] !![-1, -5, -592; -1, -9, -981; -1, -10, -1178] ((6 : ℤ), (1 : ℤ), (2 : ℤ)) ((3 : ℤ), (5 : ℤ), (6 : ℤ)) ((-7282 : ℤ), (-1183 : ℤ), (-2359 : ℤ)) ((-14 : ℤ), (11 : ℤ), (9 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt7_L_1_6_6 (n : ℕ) : nbrCount 7 1 2 32 ((1 : ZMod 7), (6 : ZMod 7), (6 : ZMod 7)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (6 : ℤ), (6 : ℤ)) (by decide) (by decide) !![-8, -6, -5; 1, -8, 12; 1, -1, -2] !![-4, 1, 16; -2, -3, -13; -1, 2, -10] !![-2, -1, -1; -5, -2, 0; -5, -1, -2] !![-1, -5, -80; -1, -9, -139; -1, -10, -166] ((6 : ℤ), (1 : ℤ), (2 : ℤ)) ((3 : ℤ), (5 : ℤ), (6 : ℤ)) ((-146 : ℤ), (-31 : ℤ), (-55 : ℤ)) ((2 : ℤ), (-2 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n


/-! ### The neighbour classes at `7` -/

/-- The 8 lines of the conic of `Λ₀` mod `7`, by normalized representatives. -/
def R0_7 : Finset (ZMod 7 × ZMod 7 × ZMod 7) := {((1 : ZMod 7), (1 : ZMod 7), (2 : ZMod 7)), ((1 : ZMod 7), (1 : ZMod 7), (5 : ZMod 7)), ((1 : ZMod 7), (3 : ZMod 7), (3 : ZMod 7)), ((1 : ZMod 7), (3 : ZMod 7), (4 : ZMod 7)), ((1 : ZMod 7), (4 : ZMod 7), (3 : ZMod 7)), ((1 : ZMod 7), (4 : ZMod 7), (4 : ZMod 7)), ((1 : ZMod 7), (6 : ZMod 7), (2 : ZMod 7)), ((1 : ZMod 7), (6 : ZMod 7), (5 : ZMod 7))}

/-- The 4 lines of the conic of `Λ` mod `7` whose neighbour is `Λ`. -/
def RS_7 : Finset (ZMod 7 × ZMod 7 × ZMod 7) := {((1 : ZMod 7), (3 : ZMod 7), (2 : ZMod 7)), ((1 : ZMod 7), (3 : ZMod 7), (5 : ZMod 7)), ((1 : ZMod 7), (4 : ZMod 7), (2 : ZMod 7)), ((1 : ZMod 7), (4 : ZMod 7), (5 : ZMod 7))}

/-- The 4 lines of the conic of `Λ` mod `7` whose neighbour is `Λ'`. -/
def RP_7 : Finset (ZMod 7 × ZMod 7 × ZMod 7) := {((1 : ZMod 7), (1 : ZMod 7), (1 : ZMod 7)), ((1 : ZMod 7), (1 : ZMod 7), (6 : ZMod 7)), ((1 : ZMod 7), (6 : ZMod 7), (1 : ZMod 7)), ((1 : ZMod 7), (6 : ZMod 7), (6 : ZMod 7))}

/-- The vectors on the lines `RS_7`. -/
def S7 : Finset (ZMod 7 × ZMod 7 × ZMod 7) := RS_7.biUnion lineOf

theorem iso8_seven (v : ZMod 7 × ZMod 7 × ZMod 7) (hv : v ∈ isoStar 7 1 2 8) : ∃ t : ZMod 7, t ≠ 0 ∧ ∃ r ∈ R0_7, v = t • r :=
  iso_rep R0_7 (by decide) (by unfold R0_7; decide +kernel) (by unfold R0_7; decide +kernel) v ((iso_mem_iffP v).1 hv)

theorem iso32_seven (v : ZMod 7 × ZMod 7 × ZMod 7) (hv : v ∈ isoStar 7 1 2 32) :
    ∃ t : ZMod 7, t ≠ 0 ∧ ∃ r ∈ RS_7 ∪ RP_7, v = t • r :=
  iso_rep (RS_7 ∪ RP_7) (by decide) (by unfold RS_7 RP_7; decide +kernel) (by unfold RS_7 RP_7; decide +kernel) v
    ((iso_mem_iffP v).1 hv)

theorem RS7_ok : ∀ r ∈ RS_7, (r ≠ 0 ∧ qbar 7 1 2 32 r = 0) ∧ Normed r := by
  intro r hr
  simp only [RS_7, mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨⟨by decide, by decide⟩, by unfold Normed; decide⟩

theorem RS7_iso : ∀ r ∈ RS_7, r ≠ 0 ∧ qbar 7 1 2 32 r = 0 := fun r hr => (RS7_ok r hr).1

/-- **The neighbour classes of Tunnell's genus at `7`**, with nothing assumed: every neighbour of `Λ₀` is `Λ₀`; of the 8
lines of `Λ`, 4 give `Λ` and 4 give `Λ'`. -/
theorem tunnellNeighbours_seven : TunnellNeighbours 7 S7 := by
  refine ⟨fun v hv n _ => ?_, fun v hv => ?_, fun v hv n _ => ?_, fun v hv n _ => ?_⟩
  · obtain ⟨t, ht, r, hr, rfl⟩ := iso8_seven v hv
    rw [nbrCount_smul ht]
    simp only [R0_7, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cnt7_L0_1_1_2 n
    · exact cnt7_L0_1_1_5 n
    · exact cnt7_L0_1_3_3 n
    · exact cnt7_L0_1_3_4 n
    · exact cnt7_L0_1_4_3 n
    · exact cnt7_L0_1_4_4 n
    · exact cnt7_L0_1_6_2 n
    · exact cnt7_L0_1_6_5 n
  · simp only [S7, lineOf, mem_biUnion, mem_image, mem_erase] at hv
    obtain ⟨r, hr, t, ⟨ht, -⟩, rfl⟩ := hv
    exact (iso_mem_iffP _).2 (smul_iso ht (RS7_iso r hr))
  · simp only [S7, lineOf, mem_biUnion, mem_image, mem_erase] at hv
    obtain ⟨r, hr, t, ⟨ht, -⟩, rfl⟩ := hv
    rw [nbrCount_smul ht]
    simp only [RS_7, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact cnt7_L_1_3_2 n
    · exact cnt7_L_1_3_5 n
    · exact cnt7_L_1_4_2 n
    · exact cnt7_L_1_4_5 n
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    obtain ⟨t, ht, r, hr, rfl⟩ := iso32_seven v h1
    rcases mem_union.1 hr with hr | hr
    · exact absurd (mem_biUnion.2 ⟨r, hr, mem_lineOf ht⟩) h2
    · rw [nbrCount_smul ht]
      simp only [RP_7, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact cnt7_L_1_1_1 n
      · exact cnt7_L_1_1_6 n
      · exact cnt7_L_1_6_1 n
      · exact cnt7_L_1_6_6 n

theorem card_S7 : S7.card = 24 := by
  rw [S7, card_lines RS_7 (fun r hr => (RS7_iso r hr).1) (disj_of_normed RS_7 (fun r hr => (RS7_ok r hr).2))]
  rfl

theorem card_iso_sdiff7 : (isoStar 7 1 2 32 \ S7).card = 24 := by
  have h1 := card_sdiff_add_card_eq_card tunnellNeighbours_seven.2.1
  have h2 := card_isoStar (p := 7) (a := 1) (b := 2) (c := 32) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  rw [card_S7] at h1
  have h1' : (((isoStar 7 1 2 32 \ S7).card : ℕ) : ℤ) + 24 = ((isoStar 7 1 2 32).card : ℤ) := by exact_mod_cast h1
  have h2' : ((isoStar 7 1 2 32).card : ℤ) = 48 := by rw [h2]; norm_num
  omega

/-- **`T(49)` has eigenvalue `0` on Tunnell's class difference**, with nothing assumed:
`(24 − 24)/(7 − 1) = 0`. -/
theorem tunnell_eigen_seven {n : ℕ} (hn : n % 2 = 1) :
    (((repCount 2 32 (7 ^ 2 * n) : ℤ) - repCount' 2 (7 ^ 2 * n)) +
        quadraticChar (ZMod 7) (-(n : ZMod 7)) * ((repCount 2 32 n : ℤ) - repCount' 2 n) +
        if 7 ^ 2 ∣ n then (7 : ℤ) * ((repCount 2 32 (n / 7 ^ 2) : ℤ) - repCount' 2 (n / 7 ^ 2)) else 0) =
      (0 : ℤ) * ((repCount 2 32 n : ℤ) - repCount' 2 n) := by
  have h := tunnell_difference_at (p := 7) (by norm_num) tunnellNeighbours_seven hn
  rw [card_S7, card_iso_sdiff7] at h
  push_cast at h ⊢
  linarith

/-- **`GenusHeckeEigen` at `p = 7`**: the eigenvalue read off the neighbours is `7 + 1 − #E(𝔽_7)`; `7 ≡ 3 mod 4`, so the trace of `y² = x³ − x` is `0` (`trace_eq_zero_of_mod_four`). -/
theorem genusHeckeEigen_seven : ∀ n : ℕ, n % 2 = 1 →
    let C : ℕ → ℤ := fun k => (repCount 2 32 k : ℤ) - repCount' 2 k
    C (7 ^ 2 * n) + jacobiSym (-(n : ℤ)) 7 * C n + (if 7 ^ 2 ∣ n then (7 : ℤ) * C (n / 7 ^ 2) else 0) =
      ((7 : ℤ) + 1 - Nat.card (curveMod 7 1).toAffine.Point) * C n := by
  intro n hn
  simp only
  haveI : Fact (ringChar (ZMod 7) ≠ 2) := ⟨by rw [ZMod.ringChar_zmod_n]; norm_num⟩
  have ht := RH.GaussianFrobenius.trace_eq_zero_of_mod_four (F := ZMod 7) (by rw [ZMod.card])
  have hc : curveMod 7 1 = shortCurve (-1 : ZMod 7) 0 := by simp [curveMod]
  have he : (((7 : ℤ) + 1 - Nat.card (curveMod 7 1).toAffine.Point) = 0) := by
    rw [hc]; unfold trace at ht; rw [ZMod.card] at ht; push_cast at ht; linarith
  have hj : jacobiSym (-(n : ℤ)) 7 = quadraticChar (ZMod 7) (-(n : ZMod 7)) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]; unfold legendreSym; push_cast; rfl
  rw [he, hj]
  exact tunnell_eigen_seven hn

end P7


/-! ## The prime `11` -/

section P11

instance fact_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-! ### The 24 certificates, one per line of each conic (found by search, each checked here) -/

theorem cnt11_L0_1_0_2 (n : ℕ) : nbrCount 11 1 2 8 ((1 : ZMod 11), (0 : ZMod 11), (2 : ZMod 11)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (0 : ℤ), (35 : ℤ)) (by decide) (by decide) !![-7, 0, -24; 0, -11, 0; -3, 0, 7] !![-7, 0, -24; 0, -11, 0; -3, 0, 7] !![-1, 0, -3; 0, -1, 0; -13, 0, -28] !![-1, 0, -104; 0, -1, 0; -1, 0, -203] ((4 : ℤ), (0 : ℤ), (9 : ℤ)) ((4 : ℤ), (0 : ℤ), (8 : ℤ)) ((-331 : ℤ), (0 : ℤ), (-713 : ℤ)) ((-7 : ℤ), (0 : ℤ), (2 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L0_1_0_9 (n : ℕ) : nbrCount 11 1 2 8 ((1 : ZMod 11), (0 : ZMod 11), (9 : ZMod 11)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (0 : ℤ), (86 : ℤ)) (by decide) (by decide) !![-7, 0, -24; 0, -11, 0; 3, 0, -7] !![-7, 0, 24; 0, -11, 0; -3, 0, -7] !![-1, 0, -3; 0, -1, 0; -31, 0, -71] !![-1, 0, -248; 0, -1, 0; -1, 0, -501] ((4 : ℤ), (0 : ℤ), (9 : ℤ)) ((4 : ℤ), (0 : ℤ), (8 : ℤ)) ((-1939 : ℤ), (0 : ℤ), (-4441 : ℤ)) ((17 : ℤ), (0 : ℤ), (-5 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L0_1_1_1 (n : ℕ) : nbrCount 11 1 2 8 ((1 : ZMod 11), (1 : ZMod 11), (1 : ZMod 11)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (1 : ℤ), (23 : ℤ)) (by decide) (by decide) !![-9, -4, -16; 2, 7, -16; 2, -4, -5] !![-9, 4, 16; -2, 7, -16; -2, -4, -5] !![-1, -1, -2; 0, 0, -2; -4, -15, -13] !![-1, 0, -32; -1, -1, -152; -1, -2, -151] ((2 : ℤ), (7 : ℤ), (6 : ℤ)) ((2 : ℤ), (9 : ℤ), (9 : ℤ)) ((-67 : ℤ), (-251 : ℤ), (-218 : ℤ)) ((3 : ℤ), (-3 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L0_1_1_10 (n : ℕ) : nbrCount 11 1 2 8 ((1 : ZMod 11), (1 : ZMod 11), (10 : ZMod 11)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (1 : ℤ), (98 : ℤ)) (by decide) (by decide) !![-9, -4, -16; 2, 7, -16; -2, 4, 5] !![-9, 4, -16; -2, 7, 16; -2, -4, 5] !![-1, -1, -2; 0, 0, -2; -18, -62, -53] !![-1, 0, -144; -1, -1, -640; -1, -2, -641] ((2 : ℤ), (7 : ℤ), (6 : ℤ)) ((2 : ℤ), (9 : ℤ), (9 : ℤ)) ((-1283 : ℤ), (-4419 : ℤ), (-3778 : ℤ)) ((-13 : ℤ), (13 : ℤ), (4 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L0_1_2_5 (n : ℕ) : nbrCount 11 1 2 8 ((1 : ZMod 11), (2 : ZMod 11), (5 : ZMod 11)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (2 : ℤ), (16 : ℤ)) (by decide) (by decide) !![-9, -8, -8; 4, -5, -16; -1, 4, -7] !![-9, 8, -8; -4, -5, 16; -1, -4, -7] !![-1, -1, -1; 0, -1, -2; -3, -4, -5] !![-1, 0, -24; -1, -3, -80; -1, -4, -117] ((2 : ℤ), (3 : ℤ), (3 : ℤ)) ((2 : ℤ), (7 : ℤ), (10 : ℤ)) ((-35 : ℤ), (-47 : ℤ), (-59 : ℤ)) ((-1 : ℤ), (2 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L0_1_2_6 (n : ℕ) : nbrCount 11 1 2 8 ((1 : ZMod 11), (2 : ZMod 11), (6 : ZMod 11)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (2 : ℤ), (105 : ℤ)) (by decide) (by decide) !![-9, -8, -8; 4, -5, -16; 1, -4, 7] !![-9, 8, 8; -4, -5, -16; -1, -4, 7] !![-1, -1, -1; 0, -1, -2; -19, -29, -28] !![-1, 0, -152; -1, -3, -536; -1, -4, -763] ((2 : ℤ), (3 : ℤ), (3 : ℤ)) ((2 : ℤ), (7 : ℤ), (10 : ℤ)) ((-1451 : ℤ), (-2215 : ℤ), (-2139 : ℤ)) ((7 : ℤ), (-14 : ℤ), (6 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L0_1_4_0 (n : ℕ) : nbrCount 11 1 2 8 ((1 : ZMod 11), (4 : ZMod 11), (0 : ZMod 11)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (70 : ℤ), (0 : ℤ)) (by decide) (by decide) !![-7, -12, 0; -6, 7, 0; 0, 0, -11] !![-7, -12, 0; -6, 7, 0; 0, 0, -11] !![-1, -2, 0; -26, -63, 0; 0, 0, -1] !![-1, -52, 0; -1, -63, 0; 0, 0, -1] ((4 : ℤ), (10 : ℤ), (0 : ℤ)) ((4 : ℤ), (5 : ℤ), (0 : ℤ)) ((-331 : ℤ), (-802 : ℤ), (0 : ℤ)) ((-7 : ℤ), (4 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L0_1_7_0 (n : ℕ) : nbrCount 11 1 2 8 ((1 : ZMod 11), (7 : ZMod 11), (0 : ZMod 11)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (51 : ℤ), (0 : ℤ)) (by decide) (by decide) !![-7, -12, 0; 6, -7, 0; 0, 0, -11] !![-7, 12, 0; -6, -7, 0; 0, 0, -11] !![-1, -2, 0; -18, -47, 0; 0, 0, -1] !![-1, -36, 0; -1, -47, 0; 0, 0, -1] ((4 : ℤ), (10 : ℤ), (0 : ℤ)) ((4 : ℤ), (5 : ℤ), (0 : ℤ)) ((-167 : ℤ), (-436 : ℤ), (0 : ℤ)) ((5 : ℤ), (-3 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L0_1_9_5 (n : ℕ) : nbrCount 11 1 2 8 ((1 : ZMod 11), (9 : ZMod 11), (5 : ZMod 11)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (9 : ℤ), (5 : ℤ)) (by decide) (by decide) !![-9, -8, -8; -4, 5, 16; -1, 4, -7] !![-9, -8, -8; -4, 5, 16; -1, 4, -7] !![-1, -1, -1; -2, -2, -1; -1, -1, -2] !![-1, -4, -8; -1, -11, -24; -1, -16, -37] ((2 : ℤ), (3 : ℤ), (3 : ℤ)) ((2 : ℤ), (7 : ℤ), (10 : ℤ)) ((-7 : ℤ), (-7 : ℤ), (-9 : ℤ)) ((-1 : ℤ), (1 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L0_1_9_6 (n : ℕ) : nbrCount 11 1 2 8 ((1 : ZMod 11), (9 : ZMod 11), (6 : ZMod 11)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (9 : ℤ), (116 : ℤ)) (by decide) (by decide) !![-9, -8, -8; -4, 5, 16; 1, -4, 7] !![-9, -8, 8; -4, 5, -16; -1, 4, 7] !![-1, -1, -1; -2, -2, -1; -21, -32, -31] !![-1, -4, -168; -1, -11, -592; -1, -16, -843] ((2 : ℤ), (3 : ℤ), (3 : ℤ)) ((2 : ℤ), (7 : ℤ), (10 : ℤ)) ((-1775 : ℤ), (-2703 : ℤ), (-2617 : ℤ)) ((7 : ℤ), (-15 : ℤ), (7 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L0_1_10_1 (n : ℕ) : nbrCount 11 1 2 8 ((1 : ZMod 11), (10 : ZMod 11), (1 : ZMod 11)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (10 : ℤ), (56 : ℤ)) (by decide) (by decide) !![-9, -4, -16; -2, -7, 16; 2, -4, -5] !![-9, -4, 16; -2, -7, -16; -2, 4, -5] !![-1, -1, -2; -2, -7, -4; -10, -36, -31] !![-1, -4, -80; -1, -17, -368; -1, -16, -367] ((2 : ℤ), (7 : ℤ), (6 : ℤ)) ((2 : ℤ), (9 : ℤ), (9 : ℤ)) ((-411 : ℤ), (-1479 : ℤ), (-1270 : ℤ)) ((7 : ℤ), (-8 : ℤ), (-2 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L0_1_10_10 (n : ℕ) : nbrCount 11 1 2 8 ((1 : ZMod 11), (10 : ZMod 11), (10 : ZMod 11)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (10 : ℤ), (65 : ℤ)) (by decide) (by decide) !![-9, -4, -16; -2, -7, 16; -2, 4, 5] !![-9, -4, -16; -2, -7, 16; -2, 4, 5] !![-1, -1, -2; -2, -7, -4; -12, -41, -35] !![-1, -4, -96; -1, -17, -424; -1, -16, -425] ((2 : ℤ), (7 : ℤ), (6 : ℤ)) ((2 : ℤ), (9 : ℤ), (9 : ℤ)) ((-571 : ℤ), (-1951 : ℤ), (-1662 : ℤ)) ((-9 : ℤ), (8 : ℤ), (3 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L_1_0_1 (n : ℕ) : nbrCount 11 1 2 32 ((1 : ZMod 11), (0 : ZMod 11), (1 : ZMod 11)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (0 : ℤ), (78 : ℤ)) (by decide) (by decide) !![0, -14, -17; -11, 0, 0; 0, -3, 5] !![0, -11, 0; -5, 0, -17; -3, 0, 14] !![0, -2, -2; -1, 0, 0; 0, -57, -35] !![0, -1, 0; -1, 0, -1363; -1, 0, -1814] ((0 : ℤ), (8 : ℤ), (5 : ℤ)) ((0 : ℤ), (6 : ℤ), (8 : ℤ)) ((0 : ℤ), (-12934 : ℤ), (-7942 : ℤ)) ((0 : ℤ), (-11 : ℤ), (9 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L_1_0_10 (n : ℕ) : nbrCount 11 1 2 32 ((1 : ZMod 11), (0 : ZMod 11), (10 : ZMod 11)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (0 : ℤ), (43 : ℤ)) (by decide) (by decide) !![0, -14, -17; -11, 0, 0; 0, 3, -5] !![0, -11, 0; -5, 0, 17; -3, 0, -14] !![0, -2, -2; -1, 0, 0; 0, -31, -20] !![0, -1, 0; -1, 0, -749; -1, 0, -1002] ((0 : ℤ), (8 : ℤ), (5 : ℤ)) ((0 : ℤ), (6 : ℤ), (8 : ℤ)) ((0 : ℤ), (-3878 : ℤ), (-2502 : ℤ)) ((0 : ℤ), (6 : ℤ), (-5 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L_1_1_5 (n : ℕ) : nbrCount 11 1 2 32 ((1 : ZMod 11), (1 : ZMod 11), (5 : ZMod 11)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (1 : ℤ), (49 : ℤ)) (by decide) (by decide) !![-9, -4, -32; 2, 7, -32; -1, 2, 5] !![-9, 4, -32; -2, 7, 32; -1, -2, 5] !![-1, -1, -3; 0, 0, -3; -9, -31, -4] !![-1, 0, -288; -1, -1, -1280; -1, -2, -1425] ((2 : ℤ), (7 : ℤ), (1 : ℤ)) ((2 : ℤ), (9 : ℤ), (10 : ℤ)) ((-1283 : ℤ), (-4419 : ℤ), (-571 : ℤ)) ((-13 : ℤ), (13 : ℤ), (2 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L_1_1_6 (n : ℕ) : nbrCount 11 1 2 32 ((1 : ZMod 11), (1 : ZMod 11), (6 : ZMod 11)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (1 : ℤ), (72 : ℤ)) (by decide) (by decide) !![-9, -4, -32; 2, 7, -32; 1, -2, -5] !![-9, 4, 32; -2, 7, -32; -1, -2, -5] !![-1, -1, -3; 0, 0, -3; -13, -46, -7] !![-1, 0, -416; -1, -1, -1888; -1, -2, -2095] ((2 : ℤ), (7 : ℤ), (1 : ℤ)) ((2 : ℤ), (9 : ℤ), (10 : ℤ)) ((-2723 : ℤ), (-9635 : ℤ), (-1467 : ℤ)) ((19 : ℤ), (-19 : ℤ), (-3 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L_1_2_3 (n : ℕ) : nbrCount 11 1 2 32 ((1 : ZMod 11), (2 : ZMod 11), (3 : ZMod 11)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (2 : ℤ), (113 : ℤ)) (by decide) (by decide) !![-8, -18, 1; -5, 8, -20; -2, 1, 3] !![-4, -5, -32; -5, 2, 15; -1, -4, 14] !![-1, -2, 0; -1, 0, -2; -31, -41, -10] !![-1, -3, -2304; -1, -2, -1971; -1, -4, -3286] ((3 : ℤ), (4 : ℤ), (1 : ℤ)) ((7 : ℤ), (6 : ℤ), (10 : ℤ)) ((-10191 : ℤ), (-13478 : ℤ), (-3288 : ℤ)) ((-30 : ℤ), (14 : ℤ), (13 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L_1_2_8 (n : ℕ) : nbrCount 11 1 2 32 ((1 : ZMod 11), (2 : ZMod 11), (8 : ZMod 11)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (2 : ℤ), (8 : ℤ)) (by decide) (by decide) !![-8, -18, 1; -5, 8, -20; 2, -1, -3] !![-4, -5, 32; -5, 2, -15; -1, -4, -14] !![-1, -2, 0; -1, 0, -2; -2, -3, -1] !![-1, -3, -160; -1, -2, -141; -1, -4, -234] ((3 : ℤ), (4 : ℤ), (1 : ℤ)) ((7 : ℤ), (6 : ℤ), (10 : ℤ)) ((-47 : ℤ), (-70 : ℤ), (-24 : ℤ)) ((2 : ℤ), (-1 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L_1_4_0 (n : ℕ) : nbrCount 11 1 2 32 ((1 : ZMod 11), (4 : ZMod 11), (0 : ZMod 11)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (70 : ℤ), (0 : ℤ)) (by decide) (by decide) !![-7, -12, 0; -6, 7, 0; 0, 0, -11] !![-7, -12, 0; -6, 7, 0; 0, 0, -11] !![-1, -2, 0; -26, -63, 0; 0, 0, -1] !![-1, -52, 0; -1, -63, 0; 0, 0, -1] ((4 : ℤ), (10 : ℤ), (0 : ℤ)) ((4 : ℤ), (5 : ℤ), (0 : ℤ)) ((-331 : ℤ), (-802 : ℤ), (0 : ℤ)) ((-7 : ℤ), (4 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L_1_7_0 (n : ℕ) : nbrCount 11 1 2 32 ((1 : ZMod 11), (7 : ZMod 11), (0 : ZMod 11)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (51 : ℤ), (0 : ℤ)) (by decide) (by decide) !![-7, -12, 0; 6, -7, 0; 0, 0, -11] !![-7, 12, 0; -6, -7, 0; 0, 0, -11] !![-1, -2, 0; -18, -47, 0; 0, 0, -1] !![-1, -36, 0; -1, -47, 0; 0, 0, -1] ((4 : ℤ), (10 : ℤ), (0 : ℤ)) ((4 : ℤ), (5 : ℤ), (0 : ℤ)) ((-167 : ℤ), (-436 : ℤ), (0 : ℤ)) ((5 : ℤ), (-3 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L_1_9_3 (n : ℕ) : nbrCount 11 1 2 32 ((1 : ZMod 11), (9 : ZMod 11), (3 : ZMod 11)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (9 : ℤ), (58 : ℤ)) (by decide) (by decide) !![-8, -18, 1; 5, -8, 20; -2, 1, 3] !![-4, 5, -32; -5, -2, 15; -1, 4, 14] !![-1, -2, 0; -2, -4, 1; -16, -21, -5] !![-1, -11, -1184; -1, -10, -1011; -1, -16, -1686] ((3 : ℤ), (4 : ℤ), (1 : ℤ)) ((7 : ℤ), (6 : ℤ), (10 : ℤ)) ((-2703 : ℤ), (-3550 : ℤ), (-842 : ℤ)) ((-15 : ℤ), (7 : ℤ), (7 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L_1_9_8 (n : ℕ) : nbrCount 11 1 2 32 ((1 : ZMod 11), (9 : ZMod 11), (8 : ZMod 11)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (9 : ℤ), (63 : ℤ)) (by decide) (by decide) !![-8, -18, 1; 5, -8, 20; 2, -1, -3] !![-4, 5, 32; -5, -2, -15; -1, 4, -14] !![-1, -2, 0; -2, -4, 1; -17, -23, -6] !![-1, -11, -1280; -1, -10, -1101; -1, -16, -1834] ((3 : ℤ), (4 : ℤ), (1 : ℤ)) ((7 : ℤ), (6 : ℤ), (10 : ℤ)) ((-3119 : ℤ), (-4222 : ℤ), (-1098 : ℤ)) ((17 : ℤ), (-8 : ℤ), (-7 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L_1_10_5 (n : ℕ) : nbrCount 11 1 2 32 ((1 : ZMod 11), (10 : ZMod 11), (5 : ZMod 11)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (10 : ℤ), (93 : ℤ)) (by decide) (by decide) !![-9, -4, -32; -2, -7, 32; -1, 2, 5] !![-9, -4, -32; -2, -7, 32; -1, 2, 5] !![-1, -1, -3; -2, -7, 2; -17, -59, -8] !![-1, -4, -544; -1, -17, -2432; -1, -18, -2705] ((2 : ℤ), (7 : ℤ), (1 : ℤ)) ((2 : ℤ), (9 : ℤ), (10 : ℤ)) ((-4603 : ℤ), (-15975 : ℤ), (-2161 : ℤ)) ((-25 : ℤ), (24 : ℤ), (4 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt11_L_1_10_6 (n : ℕ) : nbrCount 11 1 2 32 ((1 : ZMod 11), (10 : ZMod 11), (6 : ZMod 11)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (10 : ℤ), (28 : ℤ)) (by decide) (by decide) !![-9, -4, -32; -2, -7, 32; 1, -2, -5] !![-9, -4, 32; -2, -7, -32; -1, 2, -5] !![-1, -1, -3; -2, -7, 2; -5, -18, -3] !![-1, -4, -160; -1, -17, -736; -1, -18, -815] ((2 : ℤ), (7 : ℤ), (1 : ℤ)) ((2 : ℤ), (9 : ℤ), (10 : ℤ)) ((-411 : ℤ), (-1479 : ℤ), (-241 : ℤ)) ((7 : ℤ), (-8 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n


/-! ### The neighbour classes at `11` -/

/-- The 12 lines of the conic of `Λ₀` mod `11`, by normalized representatives. -/
def R0_11 : Finset (ZMod 11 × ZMod 11 × ZMod 11) := {((1 : ZMod 11), (0 : ZMod 11), (2 : ZMod 11)), ((1 : ZMod 11), (0 : ZMod 11), (9 : ZMod 11)), ((1 : ZMod 11), (1 : ZMod 11), (1 : ZMod 11)), ((1 : ZMod 11), (1 : ZMod 11), (10 : ZMod 11)), ((1 : ZMod 11), (2 : ZMod 11), (5 : ZMod 11)), ((1 : ZMod 11), (2 : ZMod 11), (6 : ZMod 11)), ((1 : ZMod 11), (4 : ZMod 11), (0 : ZMod 11)), ((1 : ZMod 11), (7 : ZMod 11), (0 : ZMod 11)), ((1 : ZMod 11), (9 : ZMod 11), (5 : ZMod 11)), ((1 : ZMod 11), (9 : ZMod 11), (6 : ZMod 11)), ((1 : ZMod 11), (10 : ZMod 11), (1 : ZMod 11)), ((1 : ZMod 11), (10 : ZMod 11), (10 : ZMod 11))}

/-- The 6 lines of the conic of `Λ` mod `11` whose neighbour is `Λ`. -/
def RS_11 : Finset (ZMod 11 × ZMod 11 × ZMod 11) := {((1 : ZMod 11), (1 : ZMod 11), (5 : ZMod 11)), ((1 : ZMod 11), (1 : ZMod 11), (6 : ZMod 11)), ((1 : ZMod 11), (4 : ZMod 11), (0 : ZMod 11)), ((1 : ZMod 11), (7 : ZMod 11), (0 : ZMod 11)), ((1 : ZMod 11), (10 : ZMod 11), (5 : ZMod 11)), ((1 : ZMod 11), (10 : ZMod 11), (6 : ZMod 11))}

/-- The 6 lines of the conic of `Λ` mod `11` whose neighbour is `Λ'`. -/
def RP_11 : Finset (ZMod 11 × ZMod 11 × ZMod 11) := {((1 : ZMod 11), (0 : ZMod 11), (1 : ZMod 11)), ((1 : ZMod 11), (0 : ZMod 11), (10 : ZMod 11)), ((1 : ZMod 11), (2 : ZMod 11), (3 : ZMod 11)), ((1 : ZMod 11), (2 : ZMod 11), (8 : ZMod 11)), ((1 : ZMod 11), (9 : ZMod 11), (3 : ZMod 11)), ((1 : ZMod 11), (9 : ZMod 11), (8 : ZMod 11))}

/-- The vectors on the lines `RS_11`. -/
def S11 : Finset (ZMod 11 × ZMod 11 × ZMod 11) := RS_11.biUnion lineOf

theorem iso8_eleven (v : ZMod 11 × ZMod 11 × ZMod 11) (hv : v ∈ isoStar 11 1 2 8) : ∃ t : ZMod 11, t ≠ 0 ∧ ∃ r ∈ R0_11, v = t • r :=
  iso_rep R0_11 (by decide) (by unfold R0_11; decide +kernel) (by unfold R0_11; decide +kernel) v ((iso_mem_iffP v).1 hv)

theorem iso32_eleven (v : ZMod 11 × ZMod 11 × ZMod 11) (hv : v ∈ isoStar 11 1 2 32) :
    ∃ t : ZMod 11, t ≠ 0 ∧ ∃ r ∈ RS_11 ∪ RP_11, v = t • r :=
  iso_rep (RS_11 ∪ RP_11) (by decide) (by unfold RS_11 RP_11; decide +kernel) (by unfold RS_11 RP_11; decide +kernel) v
    ((iso_mem_iffP v).1 hv)

theorem RS11_ok : ∀ r ∈ RS_11, (r ≠ 0 ∧ qbar 11 1 2 32 r = 0) ∧ Normed r := by
  intro r hr
  simp only [RS_11, mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨⟨by decide, by decide⟩, by unfold Normed; decide⟩

theorem RS11_iso : ∀ r ∈ RS_11, r ≠ 0 ∧ qbar 11 1 2 32 r = 0 := fun r hr => (RS11_ok r hr).1

/-- **The neighbour classes of Tunnell's genus at `11`**, with nothing assumed: every neighbour of `Λ₀` is `Λ₀`; of the 12
lines of `Λ`, 6 give `Λ` and 6 give `Λ'`. -/
theorem tunnellNeighbours_eleven : TunnellNeighbours 11 S11 := by
  refine ⟨fun v hv n _ => ?_, fun v hv => ?_, fun v hv n _ => ?_, fun v hv n _ => ?_⟩
  · obtain ⟨t, ht, r, hr, rfl⟩ := iso8_eleven v hv
    rw [nbrCount_smul ht]
    simp only [R0_11, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cnt11_L0_1_0_2 n
    · exact cnt11_L0_1_0_9 n
    · exact cnt11_L0_1_1_1 n
    · exact cnt11_L0_1_1_10 n
    · exact cnt11_L0_1_2_5 n
    · exact cnt11_L0_1_2_6 n
    · exact cnt11_L0_1_4_0 n
    · exact cnt11_L0_1_7_0 n
    · exact cnt11_L0_1_9_5 n
    · exact cnt11_L0_1_9_6 n
    · exact cnt11_L0_1_10_1 n
    · exact cnt11_L0_1_10_10 n
  · simp only [S11, lineOf, mem_biUnion, mem_image, mem_erase] at hv
    obtain ⟨r, hr, t, ⟨ht, -⟩, rfl⟩ := hv
    exact (iso_mem_iffP _).2 (smul_iso ht (RS11_iso r hr))
  · simp only [S11, lineOf, mem_biUnion, mem_image, mem_erase] at hv
    obtain ⟨r, hr, t, ⟨ht, -⟩, rfl⟩ := hv
    rw [nbrCount_smul ht]
    simp only [RS_11, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cnt11_L_1_1_5 n
    · exact cnt11_L_1_1_6 n
    · exact cnt11_L_1_4_0 n
    · exact cnt11_L_1_7_0 n
    · exact cnt11_L_1_10_5 n
    · exact cnt11_L_1_10_6 n
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    obtain ⟨t, ht, r, hr, rfl⟩ := iso32_eleven v h1
    rcases mem_union.1 hr with hr | hr
    · exact absurd (mem_biUnion.2 ⟨r, hr, mem_lineOf ht⟩) h2
    · rw [nbrCount_smul ht]
      simp only [RP_11, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact cnt11_L_1_0_1 n
      · exact cnt11_L_1_0_10 n
      · exact cnt11_L_1_2_3 n
      · exact cnt11_L_1_2_8 n
      · exact cnt11_L_1_9_3 n
      · exact cnt11_L_1_9_8 n

theorem card_S11 : S11.card = 60 := by
  rw [S11, card_lines RS_11 (fun r hr => (RS11_iso r hr).1) (disj_of_normed RS_11 (fun r hr => (RS11_ok r hr).2))]
  rfl

theorem card_iso_sdiff11 : (isoStar 11 1 2 32 \ S11).card = 60 := by
  have h1 := card_sdiff_add_card_eq_card tunnellNeighbours_eleven.2.1
  have h2 := card_isoStar (p := 11) (a := 1) (b := 2) (c := 32) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  rw [card_S11] at h1
  have h1' : (((isoStar 11 1 2 32 \ S11).card : ℕ) : ℤ) + 60 = ((isoStar 11 1 2 32).card : ℤ) := by exact_mod_cast h1
  have h2' : ((isoStar 11 1 2 32).card : ℤ) = 120 := by rw [h2]; norm_num
  omega

/-- **`T(121)` has eigenvalue `0` on Tunnell's class difference**, with nothing assumed:
`(60 − 60)/(11 − 1) = 0`. -/
theorem tunnell_eigen_eleven {n : ℕ} (hn : n % 2 = 1) :
    (((repCount 2 32 (11 ^ 2 * n) : ℤ) - repCount' 2 (11 ^ 2 * n)) +
        quadraticChar (ZMod 11) (-(n : ZMod 11)) * ((repCount 2 32 n : ℤ) - repCount' 2 n) +
        if 11 ^ 2 ∣ n then (11 : ℤ) * ((repCount 2 32 (n / 11 ^ 2) : ℤ) - repCount' 2 (n / 11 ^ 2)) else 0) =
      (0 : ℤ) * ((repCount 2 32 n : ℤ) - repCount' 2 n) := by
  have h := tunnell_difference_at (p := 11) (by norm_num) tunnellNeighbours_eleven hn
  rw [card_S11, card_iso_sdiff11] at h
  push_cast at h ⊢
  linarith

/-- **`GenusHeckeEigen` at `p = 11`**: the eigenvalue read off the neighbours is `11 + 1 − #E(𝔽_11)`; `11 ≡ 3 mod 4`, so the trace of `y² = x³ − x` is `0` (`trace_eq_zero_of_mod_four`). -/
theorem genusHeckeEigen_eleven : ∀ n : ℕ, n % 2 = 1 →
    let C : ℕ → ℤ := fun k => (repCount 2 32 k : ℤ) - repCount' 2 k
    C (11 ^ 2 * n) + jacobiSym (-(n : ℤ)) 11 * C n + (if 11 ^ 2 ∣ n then (11 : ℤ) * C (n / 11 ^ 2) else 0) =
      ((11 : ℤ) + 1 - Nat.card (curveMod 11 1).toAffine.Point) * C n := by
  intro n hn
  simp only
  haveI : Fact (ringChar (ZMod 11) ≠ 2) := ⟨by rw [ZMod.ringChar_zmod_n]; norm_num⟩
  have ht := RH.GaussianFrobenius.trace_eq_zero_of_mod_four (F := ZMod 11) (by rw [ZMod.card])
  have hc : curveMod 11 1 = shortCurve (-1 : ZMod 11) 0 := by simp [curveMod]
  have he : (((11 : ℤ) + 1 - Nat.card (curveMod 11 1).toAffine.Point) = 0) := by
    rw [hc]; unfold trace at ht; rw [ZMod.card] at ht; push_cast at ht; linarith
  have hj : jacobiSym (-(n : ℤ)) 11 = quadraticChar (ZMod 11) (-(n : ZMod 11)) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]; unfold legendreSym; push_cast; rfl
  rw [he, hj]
  exact tunnell_eigen_eleven hn

end P11


/-! ## The prime `13` -/

section P13

instance fact_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-! ### The 28 certificates, one per line of each conic (found by search, each checked here) -/

theorem cnt13_L0_0_1_4 (n : ℕ) : nbrCount 13 1 2 8 ((0 : ZMod 13), (1 : ZMod 13), (4 : ZMod 13)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((0 : ℤ), (1 : ℤ), (134 : ℤ)) (by decide) (by decide) !![-13, 0, 0; 0, -5, -24; 0, 6, -5] !![-13, 0, 0; 0, -5, 24; 0, -6, -5] !![-1, 0, 0; 0, -1, -2; 0, -82, -21] !![-1, 0, 0; 0, -1, -328; 0, -2, -825] ((0 : ℤ), (8 : ℤ), (2 : ℤ)) ((0 : ℤ), (4 : ℤ), (10 : ℤ)) ((0 : ℤ), (-6762 : ℤ), (-1732 : ℤ)) ((0 : ℤ), (19 : ℤ), (-4 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L0_0_1_9 (n : ℕ) : nbrCount 13 1 2 8 ((0 : ZMod 13), (1 : ZMod 13), (9 : ZMod 13)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((0 : ℤ), (1 : ℤ), (35 : ℤ)) (by decide) (by decide) !![-13, 0, 0; 0, -5, -24; 0, -6, 5] !![-13, 0, 0; 0, -5, -24; 0, -6, 5] !![-1, 0, 0; 0, -1, -2; 0, -22, -5] !![-1, 0, 0; 0, -1, -88; 0, -2, -215] ((0 : ℤ), (8 : ℤ), (2 : ℤ)) ((0 : ℤ), (4 : ℤ), (10 : ℤ)) ((0 : ℤ), (-474 : ℤ), (-108 : ℤ)) ((0 : ℤ), (-5 : ℤ), (1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L0_1_3_3 (n : ℕ) : nbrCount 13 1 2 8 ((1 : ZMod 13), (3 : ZMod 13), (3 : ZMod 13)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (3 : ℤ), (68 : ℤ)) (by decide) (by decide) !![-3, -8, -32; 4, -11, 8; 4, 2, -5] !![-3, 8, 32; -4, -11, 8; -4, 2, -5] !![-1, -1, -3; -2, -2, -1; -52, -26, -37] !![-1, -4, -416; -1, -5, -376; -1, -4, -377] ((10 : ℤ), (5 : ℤ), (7 : ℤ)) ((10 : ℤ), (9 : ℤ), (9 : ℤ)) ((-2177 : ℤ), (-1089 : ℤ), (-1549 : ℤ)) ((13 : ℤ), (3 : ℤ), (-2 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L0_1_3_10 (n : ℕ) : nbrCount 13 1 2 8 ((1 : ZMod 13), (3 : ZMod 13), (10 : ZMod 13)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (3 : ℤ), (101 : ℤ)) (by decide) (by decide) !![-3, -8, -32; 4, -11, 8; -4, -2, 5] !![-3, 8, -32; -4, -11, -8; -4, 2, 5] !![-1, -1, -3; -2, -2, -1; -78, -39, -54] !![-1, -4, -624; -1, -5, -560; -1, -4, -559] ((10 : ℤ), (5 : ℤ), (7 : ℤ)) ((10 : ℤ), (9 : ℤ), (9 : ℤ)) ((-4849 : ℤ), (-2425 : ℤ), (-3357 : ℤ)) ((-19 : ℤ), (-5 : ℤ), (3 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L0_1_4_2 (n : ℕ) : nbrCount 13 1 2 8 ((1 : ZMod 13), (4 : ZMod 13), (2 : ZMod 13)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (4 : ℤ), (132 : ℤ)) (by decide) (by decide) !![-5, -12, -24; 6, -9, 8; 3, 2, -9] !![-5, 12, 24; -6, -9, 8; -3, 2, -9] !![-1, -1, -2; -2, -1, 0; -81, -10, -21] !![-1, -4, -648; -1, -5, -568; -1, -6, -813] ((8 : ℤ), (1 : ℤ), (2 : ℤ)) ((8 : ℤ), (7 : ℤ), (10 : ℤ)) ((-6581 : ℤ), (-813 : ℤ), (-1706 : ℤ)) ((19 : ℤ), (6 : ℤ), (-7 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L0_1_4_11 (n : ℕ) : nbrCount 13 1 2 8 ((1 : ZMod 13), (4 : ZMod 13), (11 : ZMod 13)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (4 : ℤ), (37 : ℤ)) (by decide) (by decide) !![-5, -12, -24; 6, -9, 8; -3, -2, 9] !![-5, 12, -24; -6, -9, -8; -3, 2, 9] !![-1, -1, -2; -2, -1, 0; -23, -3, -5] !![-1, -4, -184; -1, -5, -160; -1, -6, -227] ((8 : ℤ), (1 : ℤ), (2 : ℤ)) ((8 : ℤ), (7 : ℤ), (10 : ℤ)) ((-525 : ℤ), (-69 : ℤ), (-114 : ℤ)) ((-5 : ℤ), (-2 : ℤ), (2 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L0_1_6_5 (n : ℕ) : nbrCount 13 1 2 8 ((1 : ZMod 13), (6 : ZMod 13), (5 : ZMod 13)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (6 : ℤ), (122 : ℤ)) (by decide) (by decide) !![-3, -16, -16; 8, -5, 8; -2, -2, 11] !![-3, 16, -16; -8, -5, -8; -2, 2, 11] !![-1, -2, -2; -4, -5, -4; -94, -94, -93] !![-1, -8, -752; -1, -5, -376; -1, -10, -825] ((10 : ℤ), (10 : ℤ), (10 : ℤ)) ((10 : ℤ), (5 : ℤ), (11 : ℤ)) ((-7061 : ℤ), (-7062 : ℤ), (-6986 : ℤ)) ((-11 : ℤ), (-6 : ℤ), (8 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L0_1_6_8 (n : ℕ) : nbrCount 13 1 2 8 ((1 : ZMod 13), (6 : ZMod 13), (8 : ZMod 13)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (6 : ℤ), (47 : ℤ)) (by decide) (by decide) !![-3, -16, -16; 8, -5, 8; 2, 2, -11] !![-3, 16, 16; -8, -5, 8; -2, 2, -11] !![-1, -2, -2; -4, -5, -4; -36, -36, -37] !![-1, -8, -288; -1, -5, -144; -1, -10, -319] ((10 : ℤ), (10 : ℤ), (10 : ℤ)) ((10 : ℤ), (5 : ℤ), (11 : ℤ)) ((-1045 : ℤ), (-1046 : ℤ), (-1074 : ℤ)) ((5 : ℤ), (2 : ℤ), (-3 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L0_1_7_5 (n : ℕ) : nbrCount 13 1 2 8 ((1 : ZMod 13), (7 : ZMod 13), (5 : ZMod 13)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (7 : ℤ), (109 : ℤ)) (by decide) (by decide) !![-3, -16, -16; -8, 5, -8; -2, -2, 11] !![-3, -16, -16; -8, 5, -8; -2, -2, 11] !![-1, -2, -2; -6, -5, -6; -84, -84, -83] !![-1, -12, -672; -1, -5, -336; -1, -12, -737] ((10 : ℤ), (10 : ℤ), (10 : ℤ)) ((10 : ℤ), (5 : ℤ), (11 : ℤ)) ((-5641 : ℤ), (-5640 : ℤ), (-5574 : ℤ)) ((-11 : ℤ), (-5 : ℤ), (7 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L0_1_7_8 (n : ℕ) : nbrCount 13 1 2 8 ((1 : ZMod 13), (7 : ZMod 13), (8 : ZMod 13)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (7 : ℤ), (60 : ℤ)) (by decide) (by decide) !![-3, -16, -16; -8, 5, -8; 2, 2, -11] !![-3, -16, 16; -8, 5, 8; -2, -2, -11] !![-1, -2, -2; -6, -5, -6; -46, -46, -47] !![-1, -12, -368; -1, -5, -184; -1, -12, -407] ((10 : ℤ), (10 : ℤ), (10 : ℤ)) ((10 : ℤ), (5 : ℤ), (11 : ℤ)) ((-1705 : ℤ), (-1704 : ℤ), (-1742 : ℤ)) ((5 : ℤ), (3 : ℤ), (-4 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L0_1_9_2 (n : ℕ) : nbrCount 13 1 2 8 ((1 : ZMod 13), (9 : ZMod 13), (2 : ZMod 13)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (9 : ℤ), (54 : ℤ)) (by decide) (by decide) !![-5, -12, -24; -6, 9, -8; 3, 2, -9] !![-5, -12, 24; -6, 9, 8; -3, -2, -9] !![-1, -1, -2; -6, 0, -2; -33, -4, -9] !![-1, -12, -264; -1, -9, -232; -1, -14, -333] ((8 : ℤ), (1 : ℤ), (2 : ℤ)) ((8 : ℤ), (7 : ℤ), (10 : ℤ)) ((-1105 : ℤ), (-133 : ℤ), (-302 : ℤ)) ((7 : ℤ), (3 : ℤ), (-3 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L0_1_9_11 (n : ℕ) : nbrCount 13 1 2 8 ((1 : ZMod 13), (9 : ZMod 13), (11 : ZMod 13)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (9 : ℤ), (115 : ℤ)) (by decide) (by decide) !![-5, -12, -24; -6, 9, -8; -3, -2, 9] !![-5, -12, -24; -6, 9, -8; -3, -2, 9] !![-1, -1, -2; -6, 0, -2; -71, -9, -17] !![-1, -12, -568; -1, -9, -496; -1, -14, -707] ((8 : ℤ), (1 : ℤ), (2 : ℤ)) ((8 : ℤ), (7 : ℤ), (10 : ℤ)) ((-5033 : ℤ), (-637 : ℤ), (-1206 : ℤ)) ((-17 : ℤ), (-5 : ℤ), (6 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L0_1_10_3 (n : ℕ) : nbrCount 13 1 2 8 ((1 : ZMod 13), (10 : ZMod 13), (3 : ZMod 13)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (10 : ℤ), (29 : ℤ)) (by decide) (by decide) !![-3, -8, -32; -4, 11, -8; 4, 2, -5] !![-3, -8, 32; -4, 11, 8; -4, -2, -5] !![-1, -1, -3; -8, -3, -6; -22, -11, -16] !![-1, -16, -176; -1, -13, -160; -1, -14, -161] ((10 : ℤ), (5 : ℤ), (7 : ℤ)) ((10 : ℤ), (9 : ℤ), (9 : ℤ)) ((-405 : ℤ), (-201 : ℤ), (-295 : ℤ)) ((5 : ℤ), (2 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L0_1_10_10 (n : ℕ) : nbrCount 13 1 2 8 ((1 : ZMod 13), (10 : ZMod 13), (10 : ZMod 13)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (10 : ℤ), (140 : ℤ)) (by decide) (by decide) !![-3, -8, -32; -4, 11, -8; -4, -2, 5] !![-3, -8, -32; -4, 11, -8; -4, -2, 5] !![-1, -1, -3; -8, -3, -6; -108, -54, -75] !![-1, -16, -864; -1, -13, -776; -1, -14, -775] ((10 : ℤ), (5 : ℤ), (7 : ℤ)) ((10 : ℤ), (9 : ℤ), (9 : ℤ)) ((-9317 : ℤ), (-4657 : ℤ), (-6471 : ℤ)) ((-27 : ℤ), (-6 : ℤ), (4 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L_0_1_2 (n : ℕ) : nbrCount 13 1 2 32 ((0 : ZMod 13), (1 : ZMod 13), (2 : ZMod 13)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((0 : ℤ), (1 : ℤ), (67 : ℤ)) (by decide) (by decide) !![-13, 0, 0; 0, -5, -48; 0, 3, -5] !![-13, 0, 0; 0, -5, 48; 0, -3, -5] !![-1, 0, 0; 0, -1, -4; 0, -41, -21] !![-1, 0, 0; 0, -1, -656; 0, -1, -825] ((0 : ℤ), (8 : ℤ), (4 : ℤ)) ((0 : ℤ), (4 : ℤ), (5 : ℤ)) ((0 : ℤ), (-6762 : ℤ), (-3464 : ℤ)) ((0 : ℤ), (19 : ℤ), (-2 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L_0_1_11 (n : ℕ) : nbrCount 13 1 2 32 ((0 : ZMod 13), (1 : ZMod 13), (11 : ZMod 13)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((0 : ℤ), (1 : ℤ), (102 : ℤ)) (by decide) (by decide) !![-13, 0, 0; 0, -5, -48; 0, -3, 5] !![-13, 0, 0; 0, -5, -48; 0, -3, 5] !![-1, 0, 0; 0, -1, -4; 0, -63, -31] !![-1, 0, 0; 0, -1, -1008; 0, -1, -1255] ((0 : ℤ), (8 : ℤ), (4 : ℤ)) ((0 : ℤ), (4 : ℤ), (5 : ℤ)) ((0 : ℤ), (-15818 : ℤ), (-7784 : ℤ)) ((0 : ℤ), (-29 : ℤ), (3 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L_1_3_5 (n : ℕ) : nbrCount 13 1 2 32 ((1 : ZMod 13), (3 : ZMod 13), (5 : ZMod 13)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (3 : ℤ), (135 : ℤ)) (by decide) (by decide) !![-3, -8, -64; 4, -11, 16; -2, -1, 5] !![-3, 8, -64; -4, -11, -16; -2, 1, 5] !![-1, -1, -5; -2, -2, 1; -104, -52, -10] !![-1, -4, -3328; -1, -5, -2992; -1, -5, -3655] ((10 : ℤ), (5 : ℤ), (1 : ℤ)) ((10 : ℤ), (9 : ℤ), (11 : ℤ)) ((-34561 : ℤ), (-17281 : ℤ), (-3323 : ℤ)) ((-51 : ℤ), (-13 : ℤ), (4 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L_1_3_8 (n : ℕ) : nbrCount 13 1 2 32 ((1 : ZMod 13), (3 : ZMod 13), (8 : ZMod 13)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (3 : ℤ), (34 : ℤ)) (by decide) (by decide) !![-3, -8, -64; 4, -11, 16; 2, 1, -5] !![-3, 8, 64; -4, -11, 16; -2, 1, -5] !![-1, -1, -5; -2, -2, 1; -26, -13, -3] !![-1, -4, -832; -1, -5, -752; -1, -5, -921] ((10 : ℤ), (5 : ℤ), (1 : ℤ)) ((10 : ℤ), (9 : ℤ), (11 : ℤ)) ((-2177 : ℤ), (-1089 : ℤ), (-251 : ℤ)) ((13 : ℤ), (3 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L_1_4_1 (n : ℕ) : nbrCount 13 1 2 32 ((1 : ZMod 13), (4 : ZMod 13), (1 : ZMod 13)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (4 : ℤ), (66 : ℤ)) (by decide) (by decide) !![-12, -10, -19; -9, 12, 2; 1, 3, -6] !![-6, -9, 16; -4, 7, 15; -3, 2, -18] !![-1, -1, -2; -1, 0, -2; -5, -15, -36] !![-1, -5, -1136; -1, -5, -1461; -1, -6, -1626] ((1 : ℤ), (3 : ℤ), (7 : ℤ)) ((7 : ℤ), (9 : ℤ), (10 : ℤ)) ((-813 : ℤ), (-2437 : ℤ), (-5850 : ℤ)) ((6 : ℤ), (6 : ℤ), (-7 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L_1_4_12 (n : ℕ) : nbrCount 13 1 2 32 ((1 : ZMod 13), (4 : ZMod 13), (12 : ZMod 13)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (4 : ℤ), (103 : ℤ)) (by decide) (by decide) !![-12, -10, -19; -9, 12, 2; -1, -3, 6] !![-6, -9, -16; -4, 7, -15; -3, 2, 18] !![-1, -1, -2; -1, 0, -2; -8, -24, -55] !![-1, -5, -1776; -1, -5, -2283; -1, -6, -2534] ((1 : ℤ), (3 : ℤ), (7 : ℤ)) ((7 : ℤ), (9 : ℤ), (10 : ℤ)) ((-2029 : ℤ), (-6085 : ℤ), (-13946 : ℤ)) ((-10 : ℤ), (-9 : ℤ), (11 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L_1_6_4 (n : ℕ) : nbrCount 13 1 2 32 ((1 : ZMod 13), (6 : ZMod 13), (4 : ZMod 13)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (6 : ℤ), (108 : ℤ)) (by decide) (by decide) !![-3, -16, -32; 8, -5, 16; 1, 1, -11] !![-3, 16, 32; -8, -5, 16; -1, 1, -11] !![-1, -2, -3; -4, -5, -2; -83, -83, -59] !![-1, -8, -2656; -1, -5, -1328; -1, -11, -3191] ((10 : ℤ), (10 : ℤ), (7 : ℤ)) ((10 : ℤ), (5 : ℤ), (12 : ℤ)) ((-22069 : ℤ), (-22070 : ℤ), (-15687 : ℤ)) ((21 : ℤ), (10 : ℤ), (-7 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L_1_6_9 (n : ℕ) : nbrCount 13 1 2 32 ((1 : ZMod 13), (6 : ZMod 13), (9 : ZMod 13)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (6 : ℤ), (61 : ℤ)) (by decide) (by decide) !![-3, -16, -32; 8, -5, 16; -1, -1, 11] !![-3, 16, -32; -8, -5, -16; -1, 1, 11] !![-1, -2, -3; -4, -5, -2; -47, -47, -32] !![-1, -8, -1504; -1, -5, -752; -1, -11, -1801] ((10 : ℤ), (10 : ℤ), (7 : ℤ)) ((10 : ℤ), (5 : ℤ), (12 : ℤ)) ((-7061 : ℤ), (-7062 : ℤ), (-4807 : ℤ)) ((-11 : ℤ), (-6 : ℤ), (4 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L_1_7_4 (n : ℕ) : nbrCount 13 1 2 32 ((1 : ZMod 13), (7 : ZMod 13), (4 : ZMod 13)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (7 : ℤ), (30 : ℤ)) (by decide) (by decide) !![-3, -16, -32; -8, 5, -16; 1, 1, -11] !![-3, -16, 32; -8, 5, 16; -1, -1, -11] !![-1, -2, -3; -6, -5, -5; -23, -23, -17] !![-1, -12, -736; -1, -5, -368; -1, -13, -887] ((10 : ℤ), (10 : ℤ), (7 : ℤ)) ((10 : ℤ), (5 : ℤ), (12 : ℤ)) ((-1705 : ℤ), (-1704 : ℤ), (-1261 : ℤ)) ((5 : ℤ), (3 : ℤ), (-2 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L_1_7_9 (n : ℕ) : nbrCount 13 1 2 32 ((1 : ZMod 13), (7 : ZMod 13), (9 : ZMod 13)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (7 : ℤ), (139 : ℤ)) (by decide) (by decide) !![-3, -16, -32; -8, 5, -16; -1, -1, 11] !![-3, -16, -32; -8, 5, -16; -1, -1, 11] !![-1, -2, -3; -6, -5, -5; -107, -107, -74] !![-1, -12, -3424; -1, -5, -1712; -1, -13, -4105] ((10 : ℤ), (10 : ℤ), (7 : ℤ)) ((10 : ℤ), (5 : ℤ), (12 : ℤ)) ((-36617 : ℤ), (-36616 : ℤ), (-25325 : ℤ)) ((-27 : ℤ), (-13 : ℤ), (9 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L_1_9_1 (n : ℕ) : nbrCount 13 1 2 32 ((1 : ZMod 13), (9 : ZMod 13), (1 : ZMod 13)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (9 : ℤ), (27 : ℤ)) (by decide) (by decide) !![-12, -10, -19; 9, -12, -2; 1, 3, -6] !![-6, 9, 16; -4, -7, 15; -3, -2, -18] !![-1, -1, -2; 0, -3, -5; -2, -6, -15] !![-1, -9, -464; -1, -13, -597; -1, -14, -666] ((1 : ℤ), (3 : ℤ), (7 : ℤ)) ((7 : ℤ), (9 : ℤ), (10 : ℤ)) ((-133 : ℤ), (-403 : ℤ), (-1004 : ℤ)) ((3 : ℤ), (2 : ℤ), (-3 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L_1_9_12 (n : ℕ) : nbrCount 13 1 2 32 ((1 : ZMod 13), (9 : ZMod 13), (12 : ZMod 13)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (9 : ℤ), (142 : ℤ)) (by decide) (by decide) !![-12, -10, -19; 9, -12, -2; -1, -3, 6] !![-6, 9, -16; -4, -7, -15; -3, -2, 18] !![-1, -1, -2; 0, -3, -5; -11, -33, -76] !![-1, -9, -2448; -1, -13, -3147; -1, -14, -3494] ((1 : ℤ), (3 : ℤ), (7 : ℤ)) ((7 : ℤ), (9 : ℤ), (10 : ℤ)) ((-3845 : ℤ), (-11539 : ℤ), (-26572 : ℤ)) ((-13 : ℤ), (-13 : ℤ), (15 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L_1_10_5 (n : ℕ) : nbrCount 13 1 2 32 ((1 : ZMod 13), (10 : ZMod 13), (5 : ZMod 13)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (10 : ℤ), (70 : ℤ)) (by decide) (by decide) !![-3, -8, -64; -4, 11, -16; -2, -1, 5] !![-3, -8, -64; -4, 11, -16; -2, -1, 5] !![-1, -1, -5; -8, -3, -2; -54, -27, -5] !![-1, -16, -1728; -1, -13, -1552; -1, -17, -1895] ((10 : ℤ), (5 : ℤ), (1 : ℤ)) ((10 : ℤ), (9 : ℤ), (11 : ℤ)) ((-9317 : ℤ), (-4657 : ℤ), (-865 : ℤ)) ((-27 : ℤ), (-6 : ℤ), (2 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt13_L_1_10_8 (n : ℕ) : nbrCount 13 1 2 32 ((1 : ZMod 13), (10 : ZMod 13), (8 : ZMod 13)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (10 : ℤ), (99 : ℤ)) (by decide) (by decide) !![-3, -8, -64; -4, 11, -16; 2, 1, -5] !![-3, -8, 64; -4, 11, 16; -2, -1, -5] !![-1, -1, -5; -8, -3, -2; -76, -38, -8] !![-1, -16, -2432; -1, -13, -2192; -1, -17, -2681] ((10 : ℤ), (5 : ℤ), (1 : ℤ)) ((10 : ℤ), (9 : ℤ), (11 : ℤ)) ((-18533 : ℤ), (-9265 : ℤ), (-1953 : ℤ)) ((37 : ℤ), (10 : ℤ), (-3 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n


/-! ### The neighbour classes at `13` -/

/-- The 14 lines of the conic of `Λ₀` mod `13`, by normalized representatives. -/
def R0_13 : Finset (ZMod 13 × ZMod 13 × ZMod 13) := {((0 : ZMod 13), (1 : ZMod 13), (4 : ZMod 13)), ((0 : ZMod 13), (1 : ZMod 13), (9 : ZMod 13)), ((1 : ZMod 13), (3 : ZMod 13), (3 : ZMod 13)), ((1 : ZMod 13), (3 : ZMod 13), (10 : ZMod 13)), ((1 : ZMod 13), (4 : ZMod 13), (2 : ZMod 13)), ((1 : ZMod 13), (4 : ZMod 13), (11 : ZMod 13)), ((1 : ZMod 13), (6 : ZMod 13), (5 : ZMod 13)), ((1 : ZMod 13), (6 : ZMod 13), (8 : ZMod 13)), ((1 : ZMod 13), (7 : ZMod 13), (5 : ZMod 13)), ((1 : ZMod 13), (7 : ZMod 13), (8 : ZMod 13)), ((1 : ZMod 13), (9 : ZMod 13), (2 : ZMod 13)), ((1 : ZMod 13), (9 : ZMod 13), (11 : ZMod 13)), ((1 : ZMod 13), (10 : ZMod 13), (3 : ZMod 13)), ((1 : ZMod 13), (10 : ZMod 13), (10 : ZMod 13))}

/-- The 10 lines of the conic of `Λ` mod `13` whose neighbour is `Λ`. -/
def RS_13 : Finset (ZMod 13 × ZMod 13 × ZMod 13) := {((0 : ZMod 13), (1 : ZMod 13), (2 : ZMod 13)), ((0 : ZMod 13), (1 : ZMod 13), (11 : ZMod 13)), ((1 : ZMod 13), (3 : ZMod 13), (5 : ZMod 13)), ((1 : ZMod 13), (3 : ZMod 13), (8 : ZMod 13)), ((1 : ZMod 13), (6 : ZMod 13), (4 : ZMod 13)), ((1 : ZMod 13), (6 : ZMod 13), (9 : ZMod 13)), ((1 : ZMod 13), (7 : ZMod 13), (4 : ZMod 13)), ((1 : ZMod 13), (7 : ZMod 13), (9 : ZMod 13)), ((1 : ZMod 13), (10 : ZMod 13), (5 : ZMod 13)), ((1 : ZMod 13), (10 : ZMod 13), (8 : ZMod 13))}

/-- The 4 lines of the conic of `Λ` mod `13` whose neighbour is `Λ'`. -/
def RP_13 : Finset (ZMod 13 × ZMod 13 × ZMod 13) := {((1 : ZMod 13), (4 : ZMod 13), (1 : ZMod 13)), ((1 : ZMod 13), (4 : ZMod 13), (12 : ZMod 13)), ((1 : ZMod 13), (9 : ZMod 13), (1 : ZMod 13)), ((1 : ZMod 13), (9 : ZMod 13), (12 : ZMod 13))}

/-- The vectors on the lines `RS_13`. -/
def S13 : Finset (ZMod 13 × ZMod 13 × ZMod 13) := RS_13.biUnion lineOf

theorem iso8_thirteen (v : ZMod 13 × ZMod 13 × ZMod 13) (hv : v ∈ isoStar 13 1 2 8) : ∃ t : ZMod 13, t ≠ 0 ∧ ∃ r ∈ R0_13, v = t • r :=
  iso_rep R0_13 (by decide) (by unfold R0_13; decide +kernel) (by unfold R0_13; decide +kernel) v ((iso_mem_iffP v).1 hv)

theorem iso32_thirteen (v : ZMod 13 × ZMod 13 × ZMod 13) (hv : v ∈ isoStar 13 1 2 32) :
    ∃ t : ZMod 13, t ≠ 0 ∧ ∃ r ∈ RS_13 ∪ RP_13, v = t • r :=
  iso_rep (RS_13 ∪ RP_13) (by decide) (by unfold RS_13 RP_13; decide +kernel) (by unfold RS_13 RP_13; decide +kernel) v
    ((iso_mem_iffP v).1 hv)

theorem RS13_ok : ∀ r ∈ RS_13, (r ≠ 0 ∧ qbar 13 1 2 32 r = 0) ∧ Normed r := by
  intro r hr
  simp only [RS_13, mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨⟨by decide, by decide⟩, by unfold Normed; decide⟩

theorem RS13_iso : ∀ r ∈ RS_13, r ≠ 0 ∧ qbar 13 1 2 32 r = 0 := fun r hr => (RS13_ok r hr).1

/-- **The neighbour classes of Tunnell's genus at `13`**, with nothing assumed: every neighbour of `Λ₀` is `Λ₀`; of the 14
lines of `Λ`, 10 give `Λ` and 4 give `Λ'`. -/
theorem tunnellNeighbours_thirteen : TunnellNeighbours 13 S13 := by
  refine ⟨fun v hv n _ => ?_, fun v hv => ?_, fun v hv n _ => ?_, fun v hv n _ => ?_⟩
  · obtain ⟨t, ht, r, hr, rfl⟩ := iso8_thirteen v hv
    rw [nbrCount_smul ht]
    simp only [R0_13, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cnt13_L0_0_1_4 n
    · exact cnt13_L0_0_1_9 n
    · exact cnt13_L0_1_3_3 n
    · exact cnt13_L0_1_3_10 n
    · exact cnt13_L0_1_4_2 n
    · exact cnt13_L0_1_4_11 n
    · exact cnt13_L0_1_6_5 n
    · exact cnt13_L0_1_6_8 n
    · exact cnt13_L0_1_7_5 n
    · exact cnt13_L0_1_7_8 n
    · exact cnt13_L0_1_9_2 n
    · exact cnt13_L0_1_9_11 n
    · exact cnt13_L0_1_10_3 n
    · exact cnt13_L0_1_10_10 n
  · simp only [S13, lineOf, mem_biUnion, mem_image, mem_erase] at hv
    obtain ⟨r, hr, t, ⟨ht, -⟩, rfl⟩ := hv
    exact (iso_mem_iffP _).2 (smul_iso ht (RS13_iso r hr))
  · simp only [S13, lineOf, mem_biUnion, mem_image, mem_erase] at hv
    obtain ⟨r, hr, t, ⟨ht, -⟩, rfl⟩ := hv
    rw [nbrCount_smul ht]
    simp only [RS_13, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cnt13_L_0_1_2 n
    · exact cnt13_L_0_1_11 n
    · exact cnt13_L_1_3_5 n
    · exact cnt13_L_1_3_8 n
    · exact cnt13_L_1_6_4 n
    · exact cnt13_L_1_6_9 n
    · exact cnt13_L_1_7_4 n
    · exact cnt13_L_1_7_9 n
    · exact cnt13_L_1_10_5 n
    · exact cnt13_L_1_10_8 n
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    obtain ⟨t, ht, r, hr, rfl⟩ := iso32_thirteen v h1
    rcases mem_union.1 hr with hr | hr
    · exact absurd (mem_biUnion.2 ⟨r, hr, mem_lineOf ht⟩) h2
    · rw [nbrCount_smul ht]
      simp only [RP_13, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact cnt13_L_1_4_1 n
      · exact cnt13_L_1_4_12 n
      · exact cnt13_L_1_9_1 n
      · exact cnt13_L_1_9_12 n

theorem card_S13 : S13.card = 120 := by
  rw [S13, card_lines RS_13 (fun r hr => (RS13_iso r hr).1) (disj_of_normed RS_13 (fun r hr => (RS13_ok r hr).2))]
  rfl

theorem card_iso_sdiff13 : (isoStar 13 1 2 32 \ S13).card = 48 := by
  have h1 := card_sdiff_add_card_eq_card tunnellNeighbours_thirteen.2.1
  have h2 := card_isoStar (p := 13) (a := 1) (b := 2) (c := 32) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  rw [card_S13] at h1
  have h1' : (((isoStar 13 1 2 32 \ S13).card : ℕ) : ℤ) + 120 = ((isoStar 13 1 2 32).card : ℤ) := by exact_mod_cast h1
  have h2' : ((isoStar 13 1 2 32).card : ℤ) = 168 := by rw [h2]; norm_num
  omega

/-- **`T(169)` has eigenvalue `6` on Tunnell's class difference**, with nothing assumed:
`(120 − 48)/(13 − 1) = 6`. -/
theorem tunnell_eigen_thirteen {n : ℕ} (hn : n % 2 = 1) :
    (((repCount 2 32 (13 ^ 2 * n) : ℤ) - repCount' 2 (13 ^ 2 * n)) +
        quadraticChar (ZMod 13) (-(n : ZMod 13)) * ((repCount 2 32 n : ℤ) - repCount' 2 n) +
        if 13 ^ 2 ∣ n then (13 : ℤ) * ((repCount 2 32 (n / 13 ^ 2) : ℤ) - repCount' 2 (n / 13 ^ 2)) else 0) =
      (6 : ℤ) * ((repCount 2 32 n : ℤ) - repCount' 2 n) := by
  have h := tunnell_difference_at (p := 13) (by norm_num) tunnellNeighbours_thirteen hn
  rw [card_S13, card_iso_sdiff13] at h
  push_cast at h ⊢
  linarith

/-- **`GenusHeckeEigen` at `p = 13`**: the eigenvalue read off the neighbours is `13 + 1 − #E(𝔽_13)`; the trace of `y² = x³ − x` is `2A` for `13 = (3)² + 2²`, the sign fixed by `8 ∣ #E` (`trace_zmod`). -/
theorem genusHeckeEigen_thirteen : ∀ n : ℕ, n % 2 = 1 →
    let C : ℕ → ℤ := fun k => (repCount 2 32 k : ℤ) - repCount' 2 k
    C (13 ^ 2 * n) + jacobiSym (-(n : ℤ)) 13 * C n + (if 13 ^ 2 ∣ n then (13 : ℤ) * C (n / 13 ^ 2) else 0) =
      ((13 : ℤ) + 1 - Nat.card (curveMod 13 1).toAffine.Point) * C n := by
  intro n hn
  simp only
  have ht := RH.GaussianFrobenius.trace_zmod (p := 13) (A := 3) (B := 2) (by norm_num) (by norm_num) (by decide) (by norm_num)
  have hc : curveMod 13 1 = shortCurve (-1 : ZMod 13) 0 := by simp [curveMod]
  have he : (((13 : ℤ) + 1 - Nat.card (curveMod 13 1).toAffine.Point) = 6) := by
    rw [hc]; unfold trace at ht; rw [ZMod.card] at ht; push_cast at ht; linarith
  have hj : jacobiSym (-(n : ℤ)) 13 = quadraticChar (ZMod 13) (-(n : ZMod 13)) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]; unfold legendreSym; push_cast; rfl
  rw [he, hj]
  exact tunnell_eigen_thirteen hn

end P13


/-! ## The prime `17` -/

section P17

instance fact_seventeen : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-! ### The 36 certificates, one per line of each conic (found by search, each checked here) -/

theorem cnt17_L0_0_1_2 (n : ℕ) : nbrCount 17 1 2 8 ((0 : ZMod 17), (1 : ZMod 17), (2 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((0 : ℤ), (1 : ℤ), (19 : ℤ)) (by decide) (by decide) !![-17, 0, 0; 0, -15, -16; 0, 4, -15] !![-17, 0, 0; 0, -15, 16; 0, -4, -15] !![-1, 0, 0; 0, -1, -1; 0, -2, -2] !![-1, 0, 0; 0, -1, -8; 0, -2, -135] ((0 : ℤ), (2 : ℤ), (1 : ℤ)) ((0 : ℤ), (1 : ℤ), (15 : ℤ)) ((0 : ℤ), (-18 : ℤ), (-18 : ℤ)) ((0 : ℤ), (1 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_0_1_15 (n : ℕ) : nbrCount 17 1 2 8 ((0 : ZMod 17), (1 : ZMod 17), (15 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((0 : ℤ), (1 : ℤ), (270 : ℤ)) (by decide) (by decide) !![-17, 0, 0; 0, -15, -16; 0, -4, 15] !![-17, 0, 0; 0, -15, -16; 0, -4, 15] !![-1, 0, 0; 0, -1, -1; 0, -32, -15] !![-1, 0, 0; 0, -1, -128; 0, -2, -1905] ((0 : ℤ), (2 : ℤ), (1 : ℤ)) ((0 : ℤ), (1 : ℤ), (15 : ℤ)) ((0 : ℤ), (-4066 : ℤ), (-1906 : ℤ)) ((0 : ℤ), (-15 : ℤ), (14 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_1_0_6 (n : ℕ) : nbrCount 17 1 2 8 ((1 : ZMod 17), (0 : ZMod 17), (6 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (0 : ℤ), (6 : ℤ)) (by decide) (by decide) !![-1, 0, -48; 0, -17, 0; -6, 0, 1] !![-1, 0, -48; 0, -17, 0; -6, 0, 1] !![-1, 0, -3; 0, -1, 0; -6, 0, -1] !![-1, 0, -48; 0, -1, 0; -1, 0, -31] ((16 : ℤ), (0 : ℤ), (3 : ℤ)) ((16 : ℤ), (0 : ℤ), (11 : ℤ)) ((-17 : ℤ), (0 : ℤ), (-3 : ℤ)) ((-1 : ℤ), (0 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_1_0_11 (n : ℕ) : nbrCount 17 1 2 8 ((1 : ZMod 17), (0 : ZMod 17), (11 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (0 : ℤ), (283 : ℤ)) (by decide) (by decide) !![-1, 0, -48; 0, -17, 0; 6, 0, -1] !![-1, 0, 48; 0, -17, 0; -6, 0, -1] !![-1, 0, -3; 0, -1, 0; -266, 0, -50] !![-1, 0, -2128; 0, -1, 0; -1, 0, -1465] ((16 : ℤ), (0 : ℤ), (3 : ℤ)) ((16 : ℤ), (0 : ℤ), (11 : ℤ)) ((-35425 : ℤ), (0 : ℤ), (-6659 : ℤ)) ((47 : ℤ), (0 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_1_2_1 (n : ℕ) : nbrCount 17 1 2 8 ((1 : ZMod 17), (2 : ZMod 17), (1 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (2 : ℤ), (18 : ℤ)) (by decide) (by decide) !![-15, -8, -16; 4, 1, -32; 2, -8, 1] !![-15, 8, 16; -4, 1, -32; -2, -8, 1] !![-1, -1, -1; 0, -1, -2; -2, -10, -1] !![-1, 0, -16; -1, -3, -112; -1, -4, -127] ((2 : ℤ), (9 : ℤ), (1 : ℤ)) ((2 : ℤ), (13 : ℤ), (15 : ℤ)) ((-17 : ℤ), (-85 : ℤ), (-9 : ℤ)) ((1 : ℤ), (-2 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_1_2_16 (n : ℕ) : nbrCount 17 1 2 8 ((1 : ZMod 17), (2 : ZMod 17), (16 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (2 : ℤ), (271 : ℤ)) (by decide) (by decide) !![-15, -8, -16; 4, 1, -32; -2, 8, -1] !![-15, 8, -16; -4, 1, 32; -2, -8, -1] !![-1, -1, -1; 0, -1, -2; -32, -143, -16] !![-1, 0, -256; -1, -3, -1656; -1, -4, -1913] ((2 : ℤ), (9 : ℤ), (1 : ℤ)) ((2 : ℤ), (13 : ℤ), (15 : ℤ)) ((-4081 : ℤ), (-18237 : ℤ), (-2041 : ℤ)) ((-15 : ℤ), (30 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_1_3_2 (n : ℕ) : nbrCount 17 1 2 8 ((1 : ZMod 17), (3 : ZMod 17), (2 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (3 : ℤ), (172 : ℤ)) (by decide) (by decide) !![-9, -4, -40; -10, 5, 16; -1, -8, 5] !![-9, -20, -8; -2, 5, -32; -5, 4, 5] !![-1, -1, -3; -2, -2, -1; -81, -132, -111] !![-1, -4, -648; -1, -5, -1216; -1, -4, -971] ((8 : ℤ), (13 : ℤ), (11 : ℤ)) ((8 : ℤ), (15 : ℤ), (12 : ℤ)) ((-6557 : ℤ), (-10685 : ℤ), (-8985 : ℤ)) ((-5 : ℤ), (-19 : ℤ), (3 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_1_3_15 (n : ℕ) : nbrCount 17 1 2 8 ((1 : ZMod 17), (3 : ZMod 17), (15 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (3 : ℤ), (117 : ℤ)) (by decide) (by decide) !![-9, -4, -40; -10, 5, 16; 1, 8, -5] !![-9, -20, 8; -2, 5, 32; -5, 4, -5] !![-1, -1, -3; -2, -2, -1; -55, -89, -76] !![-1, -4, -440; -1, -5, -824; -1, -4, -661] ((8 : ℤ), (13 : ℤ), (11 : ℤ)) ((8 : ℤ), (15 : ℤ), (12 : ℤ)) ((-3029 : ℤ), (-4901 : ℤ), (-4185 : ℤ)) ((3 : ℤ), (13 : ℤ), (-2 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_1_4_7 (n : ℕ) : nbrCount 17 1 2 8 ((1 : ZMod 17), (4 : ZMod 17), (7 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (4 : ℤ), (109 : ℤ)) (by decide) (by decide) !![-9, -20, -8; -2, 5, -32; 5, -4, -5] !![-9, -4, 40; -10, 5, -16; -1, -8, -5] !![-1, -2, -1; -2, -3, -4; -51, -90, -58] !![-1, -4, -408; -1, -3, -360; -1, -8, -821] ((8 : ℤ), (14 : ℤ), (9 : ℤ)) ((8 : ℤ), (7 : ℤ), (16 : ℤ)) ((-2617 : ℤ), (-4618 : ℤ), (-2977 : ℤ)) ((15 : ℤ), (-6 : ℤ), (-2 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_1_4_10 (n : ℕ) : nbrCount 17 1 2 8 ((1 : ZMod 17), (4 : ZMod 17), (10 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (4 : ℤ), (180 : ℤ)) (by decide) (by decide) !![-9, -20, -8; -2, 5, -32; -5, 4, 5] !![-9, -4, -40; -10, 5, 16; -1, -8, 5] !![-1, -2, -1; -2, -3, -4; -85, -148, -95] !![-1, -4, -680; -1, -3, -592; -1, -8, -1355] ((8 : ℤ), (14 : ℤ), (9 : ℤ)) ((8 : ℤ), (7 : ℤ), (16 : ℤ)) ((-7201 : ℤ), (-12538 : ℤ), (-8049 : ℤ)) ((-25 : ℤ), (10 : ℤ), (3 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_1_5_0 (n : ℕ) : nbrCount 17 1 2 8 ((1 : ZMod 17), (5 : ZMod 17), (0 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (277 : ℤ), (0 : ℤ)) (by decide) (by decide) !![-1, -24, 0; 12, -1, 0; 0, 0, -17] !![-1, 24, 0; -12, -1, 0; 0, 0, -17] !![-1, -2, 0; -260, -163, 0; 0, 0, -1] !![-1, -520, 0; -1, -163, 0; 0, 0, -1] ((16 : ℤ), (10 : ℤ), (0 : ℤ)) ((16 : ℤ), (5 : ℤ), (0 : ℤ)) ((-8473 : ℤ), (-5312 : ℤ), (0 : ℤ)) ((23 : ℤ), (-1 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_1_12_0 (n : ℕ) : nbrCount 17 1 2 8 ((1 : ZMod 17), (12 : ZMod 17), (0 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (12 : ℤ), (0 : ℤ)) (by decide) (by decide) !![-1, -24, 0; -12, 1, 0; 0, 0, -17] !![-1, -24, 0; -12, 1, 0; 0, 0, -17] !![-1, -2, 0; -12, -7, 0; 0, 0, -1] !![-1, -24, 0; -1, -7, 0; 0, 0, -1] ((16 : ℤ), (10 : ℤ), (0 : ℤ)) ((16 : ℤ), (5 : ℤ), (0 : ℤ)) ((-17 : ℤ), (-10 : ℤ), (0 : ℤ)) ((-1 : ℤ), (0 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_1_13_7 (n : ℕ) : nbrCount 17 1 2 8 ((1 : ZMod 17), (13 : ZMod 17), (7 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (13 : ℤ), (194 : ℤ)) (by decide) (by decide) !![-9, -20, -8; 2, -5, 32; 5, -4, -5] !![-9, 4, 40; -10, -5, -16; -1, 8, -5] !![-1, -2, -1; -6, -11, -5; -91, -160, -103] !![-1, -12, -728; -1, -11, -640; -1, -24, -1461] ((8 : ℤ), (14 : ℤ), (9 : ℤ)) ((8 : ℤ), (7 : ℤ), (16 : ℤ)) ((-8317 : ℤ), (-14624 : ℤ), (-9411 : ℤ)) ((27 : ℤ), (-11 : ℤ), (-3 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_1_13_10 (n : ℕ) : nbrCount 17 1 2 8 ((1 : ZMod 17), (13 : ZMod 17), (10 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (13 : ℤ), (95 : ℤ)) (by decide) (by decide) !![-9, -20, -8; 2, -5, 32; -5, 4, 5] !![-9, 4, -40; -10, -5, 16; -1, 8, 5] !![-1, -2, -1; -6, -11, -5; -45, -78, -50] !![-1, -12, -360; -1, -11, -312; -1, -24, -715] ((8 : ℤ), (14 : ℤ), (9 : ℤ)) ((8 : ℤ), (7 : ℤ), (16 : ℤ)) ((-2021 : ℤ), (-3504 : ℤ), (-2243 : ℤ)) ((-13 : ℤ), (5 : ℤ), (2 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_1_14_2 (n : ℕ) : nbrCount 17 1 2 8 ((1 : ZMod 17), (14 : ZMod 17), (2 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (14 : ℤ), (70 : ℤ)) (by decide) (by decide) !![-9, -4, -40; 10, -5, -16; -1, -8, 5] !![-9, 20, -8; -2, -5, -32; -5, -4, 5] !![-1, -1, -3; -6, -11, -10; -33, -54, -45] !![-1, -12, -264; -1, -25, -496; -1, -20, -395] ((8 : ℤ), (13 : ℤ), (11 : ℤ)) ((8 : ℤ), (15 : ℤ), (12 : ℤ)) ((-1097 : ℤ), (-1797 : ℤ), (-1499 : ℤ)) ((-1 : ℤ), (-8 : ℤ), (1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_1_14_15 (n : ℕ) : nbrCount 17 1 2 8 ((1 : ZMod 17), (14 : ZMod 17), (15 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (14 : ℤ), (219 : ℤ)) (by decide) (by decide) !![-9, -4, -40; 10, -5, -16; 1, 8, -5] !![-9, 20, 8; -2, -5, 32; -5, -4, -5] !![-1, -1, -3; -6, -11, -10; -103, -167, -142] !![-1, -12, -824; -1, -25, -1544; -1, -20, -1237] ((8 : ℤ), (13 : ℤ), (11 : ℤ)) ((8 : ℤ), (15 : ℤ), (12 : ℤ)) ((-10625 : ℤ), (-17229 : ℤ), (-14651 : ℤ)) ((7 : ℤ), (24 : ℤ), (-4 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_1_15_1 (n : ℕ) : nbrCount 17 1 2 8 ((1 : ZMod 17), (15 : ZMod 17), (1 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (15 : ℤ), (171 : ℤ)) (by decide) (by decide) !![-15, -8, -16; -4, -1, 32; 2, -8, 1] !![-15, -8, 16; -4, -1, -32; -2, 8, 1] !![-1, -1, -1; -2, -8, 1; -20, -91, -10] !![-1, -4, -160; -1, -23, -1048; -1, -26, -1207] ((2 : ℤ), (9 : ℤ), (1 : ℤ)) ((2 : ℤ), (13 : ℤ), (15 : ℤ)) ((-1613 : ℤ), (-7337 : ℤ), (-803 : ℤ)) ((9 : ℤ), (-19 : ℤ), (1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L0_1_15_16 (n : ℕ) : nbrCount 17 1 2 8 ((1 : ZMod 17), (15 : ZMod 17), (16 : ZMod 17)) n = repCount 2 8 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (15 : ℤ), (118 : ℤ)) (by decide) (by decide) !![-15, -8, -16; -4, -1, 32; -2, 8, -1] !![-15, -8, -16; -4, -1, 32; -2, 8, -1] !![-1, -1, -1; -2, -8, 1; -14, -62, -7] !![-1, -4, -112; -1, -23, -720; -1, -26, -833] ((2 : ℤ), (9 : ℤ), (1 : ℤ)) ((2 : ℤ), (13 : ℤ), (15 : ℤ)) ((-781 : ℤ), (-3457 : ℤ), (-387 : ℤ)) ((-7 : ℤ), (13 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_0_1_1 (n : ℕ) : nbrCount 17 1 2 32 ((0 : ZMod 17), (1 : ZMod 17), (1 : ZMod 17)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((0 : ℤ), (1 : ℤ), (154 : ℤ)) (by decide) (by decide) !![-17, 0, 0; 0, -15, -32; 0, 2, -15] !![-17, 0, 0; 0, -15, 32; 0, -2, -15] !![-1, 0, 0; 0, -1, -2; 0, -18, -19] !![-1, 0, 0; 0, -1, -288; 0, -2, -4639] ((0 : ℤ), (2 : ℤ), (2 : ℤ)) ((0 : ℤ), (1 : ℤ), (16 : ℤ)) ((0 : ℤ), (-5218 : ℤ), (-5508 : ℤ)) ((0 : ℤ), (17 : ℤ), (-8 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_0_1_16 (n : ℕ) : nbrCount 17 1 2 32 ((0 : ZMod 17), (1 : ZMod 17), (16 : ZMod 17)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((0 : ℤ), (1 : ℤ), (135 : ℤ)) (by decide) (by decide) !![-17, 0, 0; 0, -15, -32; 0, -2, 15] !![-17, 0, 0; 0, -15, -32; 0, -2, 15] !![-1, 0, 0; 0, -1, -2; 0, -16, -15] !![-1, 0, 0; 0, -1, -256; 0, -2, -4065] ((0 : ℤ), (2 : ℤ), (2 : ℤ)) ((0 : ℤ), (1 : ℤ), (16 : ℤ)) ((0 : ℤ), (-4066 : ℤ), (-3812 : ℤ)) ((0 : ℤ), (-15 : ℤ), (7 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_1_0_3 (n : ℕ) : nbrCount 17 1 2 32 ((1 : ZMod 17), (0 : ZMod 17), (3 : ZMod 17)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (0 : ℤ), (3 : ℤ)) (by decide) (by decide) !![-1, 0, -96; 0, -17, 0; -3, 0, 1] !![-1, 0, -96; 0, -17, 0; -3, 0, 1] !![-1, 0, -6; 0, -1, 0; -3, 0, -1] !![-1, 0, -96; 0, -1, 0; -1, 0, -79] ((16 : ℤ), (0 : ℤ), (6 : ℤ)) ((16 : ℤ), (0 : ℤ), (14 : ℤ)) ((-17 : ℤ), (0 : ℤ), (-6 : ℤ)) ((-1 : ℤ), (0 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_1_0_14 (n : ℕ) : nbrCount 17 1 2 32 ((1 : ZMod 17), (0 : ZMod 17), (14 : ZMod 17)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (0 : ℤ), (286 : ℤ)) (by decide) (by decide) !![-1, 0, -96; 0, -17, 0; 3, 0, -1] !![-1, 0, 96; 0, -17, 0; -3, 0, -1] !![-1, 0, -6; 0, -1, 0; -269, 0, -101] !![-1, 0, -8608; 0, -1, 0; -1, 0, -7537] ((16 : ℤ), (0 : ℤ), (6 : ℤ)) ((16 : ℤ), (0 : ℤ), (14 : ℤ)) ((-144817 : ℤ), (0 : ℤ), (-54374 : ℤ)) ((95 : ℤ), (0 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_1_2_8 (n : ℕ) : nbrCount 17 1 2 32 ((1 : ZMod 17), (2 : ZMod 17), (8 : ZMod 17)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (2 : ℤ), (280 : ℤ)) (by decide) (by decide) !![-15, -8, -32; 4, 1, -64; -1, 4, -1] !![-15, 8, -32; -4, 1, 64; -1, -4, -1] !![-1, -1, -2; 0, -1, -4; -33, -148, -33] !![-1, 0, -1056; -1, -3, -6848; -1, -4, -8433] ((2 : ℤ), (9 : ℤ), (2 : ℤ)) ((2 : ℤ), (13 : ℤ), (16 : ℤ)) ((-17393 : ℤ), (-78005 : ℤ), (-17394 : ℤ)) ((-31 : ℤ), (62 : ℤ), (-1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_1_2_9 (n : ℕ) : nbrCount 17 1 2 32 ((1 : ZMod 17), (2 : ZMod 17), (9 : ZMod 17)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (2 : ℤ), (9 : ℤ)) (by decide) (by decide) !![-15, -8, -32; 4, 1, -64; 1, -4, 1] !![-15, 8, 32; -4, 1, -64; -1, -4, 1] !![-1, -1, -2; 0, -1, -4; -1, -5, -1] !![-1, 0, -32; -1, -3, -224; -1, -4, -271] ((2 : ℤ), (9 : ℤ), (2 : ℤ)) ((2 : ℤ), (13 : ℤ), (16 : ℤ)) ((-17 : ℤ), (-85 : ℤ), (-18 : ℤ)) ((1 : ℤ), (-2 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_1_3_1 (n : ℕ) : nbrCount 17 1 2 32 ((1 : ZMod 17), (3 : ZMod 17), (1 : ZMod 17)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (3 : ℤ), (86 : ℤ)) (by decide) (by decide) !![-4, -18, -31; 5, -20, 26; -4, -1, 3] !![-2, 5, -64; -7, -8, -3; -5, 4, 10] !![-1, -2, -2; -2, -4, 1; -66, -81, -15] !![-1, -5, -2432; -1, -4, -1619; -1, -4, -1942] ((13 : ℤ), (16 : ℤ), (3 : ℤ)) ((15 : ℤ), (10 : ℤ), (12 : ℤ)) ((-10685 : ℤ), (-13114 : ℤ), (-2428 : ℤ)) ((-19 : ℤ), (-1 : ℤ), (3 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_1_3_16 (n : ℕ) : nbrCount 17 1 2 32 ((1 : ZMod 17), (3 : ZMod 17), (16 : ZMod 17)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (3 : ℤ), (203 : ℤ)) (by decide) (by decide) !![-4, -18, -31; 5, -20, 26; 4, 1, -3] !![-2, 5, 64; -7, -8, 3; -5, 4, -10] !![-1, -2, -2; -2, -4, 1; -155, -191, -36] !![-1, -5, -5728; -1, -4, -3821; -1, -4, -4586] ((13 : ℤ), (16 : ℤ), (3 : ℤ)) ((15 : ℤ), (10 : ℤ), (12 : ℤ)) ((-59229 : ℤ), (-72986 : ℤ), (-13756 : ℤ)) ((45 : ℤ), (2 : ℤ), (-7 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_1_4_5 (n : ℕ) : nbrCount 17 1 2 32 ((1 : ZMod 17), (4 : ZMod 17), (5 : ZMod 17)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (4 : ℤ), (90 : ℤ)) (by decide) (by decide) !![-20, -18, 1; 5, -4, -30; 2, -5, 5] !![-10, 5, 32; -5, -6, -35; -1, -8, 10] !![-2, -2, 0; -3, -4, -2; -74, -85, -5] !![-1, -3, -1184; -1, -6, -2035; -1, -8, -2710] ((14 : ℤ), (16 : ℤ), (1 : ℤ)) ((7 : ℤ), (12 : ℤ), (16 : ℤ)) ((-12538 : ℤ), (-14402 : ℤ), (-848 : ℤ)) ((10 : ℤ), (-11 : ℤ), (3 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_1_4_12 (n : ℕ) : nbrCount 17 1 2 32 ((1 : ZMod 17), (4 : ZMod 17), (12 : ZMod 17)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (4 : ℤ), (199 : ℤ)) (by decide) (by decide) !![-20, -18, 1; 5, -4, -30; -2, 5, -5] !![-10, 5, -32; -5, -6, 35; -1, -8, -10] !![-2, -2, 0; -3, -4, -2; -164, -187, -12] !![-1, -3, -2624; -1, -6, -4493; -1, -8, -5994] ((14 : ℤ), (16 : ℤ), (1 : ℤ)) ((7 : ℤ), (12 : ℤ), (16 : ℤ)) ((-61434 : ℤ), (-70050 : ℤ), (-4496 : ℤ)) ((-22 : ℤ), (24 : ℤ), (-7 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_1_5_0 (n : ℕ) : nbrCount 17 1 2 32 ((1 : ZMod 17), (5 : ZMod 17), (0 : ZMod 17)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (277 : ℤ), (0 : ℤ)) (by decide) (by decide) !![-1, -24, 0; 12, -1, 0; 0, 0, -17] !![-1, 24, 0; -12, -1, 0; 0, 0, -17] !![-1, -2, 0; -260, -163, 0; 0, 0, -1] !![-1, -520, 0; -1, -163, 0; 0, 0, -1] ((16 : ℤ), (10 : ℤ), (0 : ℤ)) ((16 : ℤ), (5 : ℤ), (0 : ℤ)) ((-8473 : ℤ), (-5312 : ℤ), (0 : ℤ)) ((23 : ℤ), (-1 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_1_12_0 (n : ℕ) : nbrCount 17 1 2 32 ((1 : ZMod 17), (12 : ZMod 17), (0 : ZMod 17)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (12 : ℤ), (0 : ℤ)) (by decide) (by decide) !![-1, -24, 0; -12, 1, 0; 0, 0, -17] !![-1, -24, 0; -12, 1, 0; 0, 0, -17] !![-1, -2, 0; -12, -7, 0; 0, 0, -1] !![-1, -24, 0; -1, -7, 0; 0, 0, -1] ((16 : ℤ), (10 : ℤ), (0 : ℤ)) ((16 : ℤ), (5 : ℤ), (0 : ℤ)) ((-17 : ℤ), (-10 : ℤ), (0 : ℤ)) ((-1 : ℤ), (0 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_1_13_5 (n : ℕ) : nbrCount 17 1 2 32 ((1 : ZMod 17), (13 : ZMod 17), (5 : ZMod 17)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (13 : ℤ), (192 : ℤ)) (by decide) (by decide) !![-20, -18, 1; -5, 4, 30; 2, -5, 5] !![-10, -5, 32; -5, 6, -35; -1, 8, 10] !![-2, -2, 0; -11, -12, 1; -158, -181, -11] !![-1, -11, -2528; -1, -18, -4339; -1, -24, -5782] ((14 : ℤ), (16 : ℤ), (1 : ℤ)) ((7 : ℤ), (12 : ℤ), (16 : ℤ)) ((-57120 : ℤ), (-65434 : ℤ), (-3974 : ℤ)) ((21 : ℤ), (-23 : ℤ), (7 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_1_13_12 (n : ℕ) : nbrCount 17 1 2 32 ((1 : ZMod 17), (13 : ZMod 17), (12 : ZMod 17)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (13 : ℤ), (97 : ℤ)) (by decide) (by decide) !![-20, -18, 1; -5, 4, 30; -2, 5, -5] !![-10, -5, -32; -5, 6, 35; -1, 8, -10] !![-2, -2, 0; -11, -12, 1; -80, -91, -6] !![-1, -11, -1280; -1, -18, -2189; -1, -24, -2922] ((14 : ℤ), (16 : ℤ), (1 : ℤ)) ((7 : ℤ), (12 : ℤ), (16 : ℤ)) ((-14624 : ℤ), (-16634 : ℤ), (-1094 : ℤ)) ((-11 : ℤ), (12 : ℤ), (-3 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_1_14_1 (n : ℕ) : nbrCount 17 1 2 32 ((1 : ZMod 17), (14 : ZMod 17), (1 : ZMod 17)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (14 : ℤ), (35 : ℤ)) (by decide) (by decide) !![-4, -18, -31; -5, 20, -26; -4, -1, 3] !![-2, -5, -64; -7, 8, -3; -5, -4, 10] !![-1, -2, -2; -11, -12, -4; -27, -33, -6] !![-1, -25, -992; -1, -16, -659; -1, -20, -790] ((13 : ℤ), (16 : ℤ), (3 : ℤ)) ((15 : ℤ), (10 : ℤ), (12 : ℤ)) ((-1797 : ℤ), (-2194 : ℤ), (-402 : ℤ)) ((-8 : ℤ), (0 : ℤ), (1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_1_14_16 (n : ℕ) : nbrCount 17 1 2 32 ((1 : ZMod 17), (14 : ZMod 17), (16 : ZMod 17)) n = repCount' 2 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of' (by norm_num) h)
    ((1 : ℤ), (14 : ℤ), (254 : ℤ)) (by decide) (by decide) !![-4, -18, -31; -5, 20, -26; 4, 1, -3] !![-2, -5, 64; -7, 8, 3; -5, -4, -10] !![-1, -2, -2; -11, -12, -4; -194, -239, -45] !![-1, -25, -7168; -1, -16, -4781; -1, -20, -5738] ((13 : ℤ), (16 : ℤ), (3 : ℤ)) ((15 : ℤ), (10 : ℤ), (12 : ℤ)) ((-92773 : ℤ), (-114290 : ℤ), (-21522 : ℤ)) ((56 : ℤ), (3 : ℤ), (-9 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_1_15_8 (n : ℕ) : nbrCount 17 1 2 32 ((1 : ZMod 17), (15 : ZMod 17), (8 : ZMod 17)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (15 : ℤ), (59 : ℤ)) (by decide) (by decide) !![-15, -8, -32; -4, -1, 64; -1, 4, -1] !![-15, -8, -32; -4, -1, 64; -1, 4, -1] !![-1, -1, -2; -2, -8, 2; -7, -31, -7] !![-1, -4, -224; -1, -23, -1440; -1, -28, -1777] ((2 : ℤ), (9 : ℤ), (2 : ℤ)) ((2 : ℤ), (13 : ℤ), (16 : ℤ)) ((-781 : ℤ), (-3457 : ℤ), (-774 : ℤ)) ((-7 : ℤ), (13 : ℤ), (0 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n

theorem cnt17_L_1_15_9 (n : ℕ) : nbrCount 17 1 2 32 ((1 : ZMod 17), (15 : ZMod 17), (9 : ZMod 17)) n = repCount 2 32 n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2) (fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h)
    ((1 : ℤ), (15 : ℤ), (230 : ℤ)) (by decide) (by decide) !![-15, -8, -32; -4, -1, 64; 1, -4, 1] !![-15, -8, 32; -4, -1, -64; -1, 4, 1] !![-1, -1, -2; -2, -8, 2; -27, -122, -27] !![-1, -4, -864; -1, -23, -5632; -1, -28, -6927] ((2 : ℤ), (9 : ℤ), (2 : ℤ)) ((2 : ℤ), (13 : ℤ), (16 : ℤ)) ((-11693 : ℤ), (-52833 : ℤ), (-11686 : ℤ)) ((25 : ℤ), (-51 : ℤ), (1 : ℤ))
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n


/-! ### The neighbour classes at `17` -/

/-- The 18 lines of the conic of `Λ₀` mod `17`, by normalized representatives. -/
def R0_17 : Finset (ZMod 17 × ZMod 17 × ZMod 17) := {((0 : ZMod 17), (1 : ZMod 17), (2 : ZMod 17)), ((0 : ZMod 17), (1 : ZMod 17), (15 : ZMod 17)), ((1 : ZMod 17), (0 : ZMod 17), (6 : ZMod 17)), ((1 : ZMod 17), (0 : ZMod 17), (11 : ZMod 17)), ((1 : ZMod 17), (2 : ZMod 17), (1 : ZMod 17)), ((1 : ZMod 17), (2 : ZMod 17), (16 : ZMod 17)), ((1 : ZMod 17), (3 : ZMod 17), (2 : ZMod 17)), ((1 : ZMod 17), (3 : ZMod 17), (15 : ZMod 17)), ((1 : ZMod 17), (4 : ZMod 17), (7 : ZMod 17)), ((1 : ZMod 17), (4 : ZMod 17), (10 : ZMod 17)), ((1 : ZMod 17), (5 : ZMod 17), (0 : ZMod 17)), ((1 : ZMod 17), (12 : ZMod 17), (0 : ZMod 17)), ((1 : ZMod 17), (13 : ZMod 17), (7 : ZMod 17)), ((1 : ZMod 17), (13 : ZMod 17), (10 : ZMod 17)), ((1 : ZMod 17), (14 : ZMod 17), (2 : ZMod 17)), ((1 : ZMod 17), (14 : ZMod 17), (15 : ZMod 17)), ((1 : ZMod 17), (15 : ZMod 17), (1 : ZMod 17)), ((1 : ZMod 17), (15 : ZMod 17), (16 : ZMod 17))}

/-- The 10 lines of the conic of `Λ` mod `17` whose neighbour is `Λ`. -/
def RS_17 : Finset (ZMod 17 × ZMod 17 × ZMod 17) := {((0 : ZMod 17), (1 : ZMod 17), (1 : ZMod 17)), ((0 : ZMod 17), (1 : ZMod 17), (16 : ZMod 17)), ((1 : ZMod 17), (0 : ZMod 17), (3 : ZMod 17)), ((1 : ZMod 17), (0 : ZMod 17), (14 : ZMod 17)), ((1 : ZMod 17), (2 : ZMod 17), (8 : ZMod 17)), ((1 : ZMod 17), (2 : ZMod 17), (9 : ZMod 17)), ((1 : ZMod 17), (5 : ZMod 17), (0 : ZMod 17)), ((1 : ZMod 17), (12 : ZMod 17), (0 : ZMod 17)), ((1 : ZMod 17), (15 : ZMod 17), (8 : ZMod 17)), ((1 : ZMod 17), (15 : ZMod 17), (9 : ZMod 17))}

/-- The 8 lines of the conic of `Λ` mod `17` whose neighbour is `Λ'`. -/
def RP_17 : Finset (ZMod 17 × ZMod 17 × ZMod 17) := {((1 : ZMod 17), (3 : ZMod 17), (1 : ZMod 17)), ((1 : ZMod 17), (3 : ZMod 17), (16 : ZMod 17)), ((1 : ZMod 17), (4 : ZMod 17), (5 : ZMod 17)), ((1 : ZMod 17), (4 : ZMod 17), (12 : ZMod 17)), ((1 : ZMod 17), (13 : ZMod 17), (5 : ZMod 17)), ((1 : ZMod 17), (13 : ZMod 17), (12 : ZMod 17)), ((1 : ZMod 17), (14 : ZMod 17), (1 : ZMod 17)), ((1 : ZMod 17), (14 : ZMod 17), (16 : ZMod 17))}

/-- The vectors on the lines `RS_17`. -/
def S17 : Finset (ZMod 17 × ZMod 17 × ZMod 17) := RS_17.biUnion lineOf

theorem iso8_seventeen (v : ZMod 17 × ZMod 17 × ZMod 17) (hv : v ∈ isoStar 17 1 2 8) : ∃ t : ZMod 17, t ≠ 0 ∧ ∃ r ∈ R0_17, v = t • r :=
  iso_rep R0_17 (by decide) (by unfold R0_17; decide +kernel) (by unfold R0_17; decide +kernel) v ((iso_mem_iffP v).1 hv)

theorem iso32_seventeen (v : ZMod 17 × ZMod 17 × ZMod 17) (hv : v ∈ isoStar 17 1 2 32) :
    ∃ t : ZMod 17, t ≠ 0 ∧ ∃ r ∈ RS_17 ∪ RP_17, v = t • r :=
  iso_rep (RS_17 ∪ RP_17) (by decide) (by unfold RS_17 RP_17; decide +kernel) (by unfold RS_17 RP_17; decide +kernel) v
    ((iso_mem_iffP v).1 hv)

theorem RS17_ok : ∀ r ∈ RS_17, (r ≠ 0 ∧ qbar 17 1 2 32 r = 0) ∧ Normed r := by
  intro r hr
  simp only [RS_17, mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨⟨by decide, by decide⟩, by unfold Normed; decide⟩

theorem RS17_iso : ∀ r ∈ RS_17, r ≠ 0 ∧ qbar 17 1 2 32 r = 0 := fun r hr => (RS17_ok r hr).1

/-- **The neighbour classes of Tunnell's genus at `17`**, with nothing assumed: every neighbour of `Λ₀` is `Λ₀`; of the 18
lines of `Λ`, 10 give `Λ` and 8 give `Λ'`. -/
theorem tunnellNeighbours_seventeen : TunnellNeighbours 17 S17 := by
  refine ⟨fun v hv n _ => ?_, fun v hv => ?_, fun v hv n _ => ?_, fun v hv n _ => ?_⟩
  · obtain ⟨t, ht, r, hr, rfl⟩ := iso8_seventeen v hv
    rw [nbrCount_smul ht]
    simp only [R0_17, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cnt17_L0_0_1_2 n
    · exact cnt17_L0_0_1_15 n
    · exact cnt17_L0_1_0_6 n
    · exact cnt17_L0_1_0_11 n
    · exact cnt17_L0_1_2_1 n
    · exact cnt17_L0_1_2_16 n
    · exact cnt17_L0_1_3_2 n
    · exact cnt17_L0_1_3_15 n
    · exact cnt17_L0_1_4_7 n
    · exact cnt17_L0_1_4_10 n
    · exact cnt17_L0_1_5_0 n
    · exact cnt17_L0_1_12_0 n
    · exact cnt17_L0_1_13_7 n
    · exact cnt17_L0_1_13_10 n
    · exact cnt17_L0_1_14_2 n
    · exact cnt17_L0_1_14_15 n
    · exact cnt17_L0_1_15_1 n
    · exact cnt17_L0_1_15_16 n
  · simp only [S17, lineOf, mem_biUnion, mem_image, mem_erase] at hv
    obtain ⟨r, hr, t, ⟨ht, -⟩, rfl⟩ := hv
    exact (iso_mem_iffP _).2 (smul_iso ht (RS17_iso r hr))
  · simp only [S17, lineOf, mem_biUnion, mem_image, mem_erase] at hv
    obtain ⟨r, hr, t, ⟨ht, -⟩, rfl⟩ := hv
    rw [nbrCount_smul ht]
    simp only [RS_17, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cnt17_L_0_1_1 n
    · exact cnt17_L_0_1_16 n
    · exact cnt17_L_1_0_3 n
    · exact cnt17_L_1_0_14 n
    · exact cnt17_L_1_2_8 n
    · exact cnt17_L_1_2_9 n
    · exact cnt17_L_1_5_0 n
    · exact cnt17_L_1_12_0 n
    · exact cnt17_L_1_15_8 n
    · exact cnt17_L_1_15_9 n
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    obtain ⟨t, ht, r, hr, rfl⟩ := iso32_seventeen v h1
    rcases mem_union.1 hr with hr | hr
    · exact absurd (mem_biUnion.2 ⟨r, hr, mem_lineOf ht⟩) h2
    · rw [nbrCount_smul ht]
      simp only [RP_17, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cnt17_L_1_3_1 n
      · exact cnt17_L_1_3_16 n
      · exact cnt17_L_1_4_5 n
      · exact cnt17_L_1_4_12 n
      · exact cnt17_L_1_13_5 n
      · exact cnt17_L_1_13_12 n
      · exact cnt17_L_1_14_1 n
      · exact cnt17_L_1_14_16 n

theorem card_S17 : S17.card = 160 := by
  rw [S17, card_lines RS_17 (fun r hr => (RS17_iso r hr).1) (disj_of_normed RS_17 (fun r hr => (RS17_ok r hr).2))]
  rfl

theorem card_iso_sdiff17 : (isoStar 17 1 2 32 \ S17).card = 128 := by
  have h1 := card_sdiff_add_card_eq_card tunnellNeighbours_seventeen.2.1
  have h2 := card_isoStar (p := 17) (a := 1) (b := 2) (c := 32) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  rw [card_S17] at h1
  have h1' : (((isoStar 17 1 2 32 \ S17).card : ℕ) : ℤ) + 160 = ((isoStar 17 1 2 32).card : ℤ) := by exact_mod_cast h1
  have h2' : ((isoStar 17 1 2 32).card : ℤ) = 288 := by rw [h2]; norm_num
  omega

/-- **`T(289)` has eigenvalue `2` on Tunnell's class difference**, with nothing assumed:
`(160 − 128)/(17 − 1) = 2`. -/
theorem tunnell_eigen_seventeen {n : ℕ} (hn : n % 2 = 1) :
    (((repCount 2 32 (17 ^ 2 * n) : ℤ) - repCount' 2 (17 ^ 2 * n)) +
        quadraticChar (ZMod 17) (-(n : ZMod 17)) * ((repCount 2 32 n : ℤ) - repCount' 2 n) +
        if 17 ^ 2 ∣ n then (17 : ℤ) * ((repCount 2 32 (n / 17 ^ 2) : ℤ) - repCount' 2 (n / 17 ^ 2)) else 0) =
      (2 : ℤ) * ((repCount 2 32 n : ℤ) - repCount' 2 n) := by
  have h := tunnell_difference_at (p := 17) (by norm_num) tunnellNeighbours_seventeen hn
  rw [card_S17, card_iso_sdiff17] at h
  push_cast at h ⊢
  linarith

/-- **`GenusHeckeEigen` at `p = 17`**: the eigenvalue read off the neighbours is `17 + 1 − #E(𝔽_17)`; the trace of `y² = x³ − x` is `2A` for `17 = (1)² + 4²`, the sign fixed by `8 ∣ #E` (`trace_zmod`). -/
theorem genusHeckeEigen_seventeen : ∀ n : ℕ, n % 2 = 1 →
    let C : ℕ → ℤ := fun k => (repCount 2 32 k : ℤ) - repCount' 2 k
    C (17 ^ 2 * n) + jacobiSym (-(n : ℤ)) 17 * C n + (if 17 ^ 2 ∣ n then (17 : ℤ) * C (n / 17 ^ 2) else 0) =
      ((17 : ℤ) + 1 - Nat.card (curveMod 17 1).toAffine.Point) * C n := by
  intro n hn
  simp only
  have ht := RH.GaussianFrobenius.trace_zmod (p := 17) (A := 1) (B := 4) (by norm_num) (by norm_num) (by decide) (by norm_num)
  have hc : curveMod 17 1 = shortCurve (-1 : ZMod 17) 0 := by simp [curveMod]
  have he : (((17 : ℤ) + 1 - Nat.card (curveMod 17 1).toAffine.Point) = 2) := by
    rw [hc]; unfold trace at ht; rw [ZMod.card] at ht; push_cast at ht; linarith
  have hj : jacobiSym (-(n : ℤ)) 17 = quadraticChar (ZMod 17) (-(n : ZMod 17)) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]; unfold legendreSym; push_cast; rfl
  rw [he, hj]
  exact tunnell_eigen_seventeen hn

end P17


/-! ## Every odd prime up to `17` -/

/-- **`GenusHeckeEigen` for every odd prime `p ≤ 17`**, with nothing assumed: Tunnell's class difference `C = R(2, 32) − R'(2)`
satisfies `C(p²n) + (−n/p) C(n) + p C(n/p²) = (p + 1 − #E(𝔽_p)) C(n)` for every odd `n`, `E : y² = x³ − x`. The statement is
`GenusHeckeEigen` (`TunnellOrders.lean`) with `p ≤ 17` added. -/
theorem genusHeckeEigen_le_seventeen : ∀ p : ℕ, ∀ _ : Fact p.Prime, p ≠ 2 → p ≤ 17 → ∀ n : ℕ, n % 2 = 1 →
    let C : ℕ → ℤ := fun k => (repCount 2 32 k : ℤ) - repCount' 2 k
    C (p ^ 2 * n) + jacobiSym (-(n : ℤ)) p * C n + (if p ^ 2 ∣ n then (p : ℤ) * C (n / p ^ 2) else 0) =
      ((p : ℤ) + 1 - Nat.card (curveMod p 1).toAffine.Point) * C n := by
  intro p hp h2 h17
  have hpp := hp.out
  have key : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
    interval_cases p <;> first | decide | omega | (norm_num at hpp; done)
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl
  · exact genusHeckeEigen_three
  · exact genusHeckeEigen_five
  · exact genusHeckeEigen_seven
  · exact genusHeckeEigen_eleven
  · exact genusHeckeEigen_thirteen
  · exact genusHeckeEigen_seventeen


end RH.TwoClassGenus

#print axioms RH.TwoClassGenus.inL_comb
#print axioms RH.TwoClassGenus.comb_of_inL
#print axioms RH.TwoClassGenus.count_of_certP
#print axioms RH.TwoClassGenus.nbrCount_smul
#print axioms RH.TwoClassGenus.iso_rep
#print axioms RH.TwoClassGenus.card_lines
#print axioms RH.TwoClassGenus.normed_eq
#print axioms RH.TwoClassGenus.tunnellNeighbours_five
#print axioms RH.TwoClassGenus.tunnell_eigen_five
#print axioms RH.TwoClassGenus.genusHeckeEigen_five
#print axioms RH.TwoClassGenus.tunnellNeighbours_seven
#print axioms RH.TwoClassGenus.tunnell_eigen_seven
#print axioms RH.TwoClassGenus.genusHeckeEigen_seven
#print axioms RH.TwoClassGenus.tunnellNeighbours_eleven
#print axioms RH.TwoClassGenus.tunnell_eigen_eleven
#print axioms RH.TwoClassGenus.genusHeckeEigen_eleven
#print axioms RH.TwoClassGenus.tunnellNeighbours_thirteen
#print axioms RH.TwoClassGenus.tunnell_eigen_thirteen
#print axioms RH.TwoClassGenus.genusHeckeEigen_thirteen
#print axioms RH.TwoClassGenus.tunnellNeighbours_seventeen
#print axioms RH.TwoClassGenus.tunnell_eigen_seventeen
#print axioms RH.TwoClassGenus.genusHeckeEigen_seventeen
#print axioms RH.TwoClassGenus.genusHeckeEigen_le_seventeen

