import Vendor.Whole.Dec23.RotorGap.HalfTurn

/-!
# The mean of a spin given the spins outside a large ball

`Loc J β pos R`: within distance `R` of a site the graph of the couplings is a piece of the square lattice, with couplings at most `β`.
`mean_le_pow`: for spins with three components or more, every `β` and every `ε > 0` there is `N₀` such that for every `K` the mean of
the first component of the spin at the centre, given any configuration outside the ball of radius `N₀ 2^K`, is at most `ε^K`.

One annulus gives one factor (`mean_step`): the first component changes sign under the half-turn of everything inside the annulus, and
the partition function of the annulus changes by a factor at most `1 + 2 ε` under it.

Why it is here: `ε^K` with `ε = 1/16` is the inverse fourth power of the radius, which beats the number of sites of the ball in the
inequality of Simon and Lieb.
-/

set_option autoImplicit false

namespace RH.RotorGap

open Filter Topology MeasureTheory RH.RotorLeeYang

variable {k m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- The couplings are those of a piece of the square lattice within distance `R` of the origin of the coordinates `pos`. -/
structure Loc (J : V → V → ℝ) (β : ℝ) (pos : V → ℤ × ℤ) (R : ℕ) : Prop where
  inj : Function.Injective pos
  symm : ∀ x y, J x y = J y x
  nonneg : ∀ x y, 0 ≤ J x y
  le : ∀ x y, J x y ≤ β
  near : ∀ x, rad pos x < R → ∀ y, x ≠ y → J x y ≠ 0 → |(pos x).1 - (pos y).1| ≤ 1 ∧ |(pos x).2 - (pos y).2| ≤ 1

/-- The sites at distance less than `n`. -/
def ball (pos : V → ℤ × ℤ) (n : ℕ) : Finset V := Finset.univ.filter fun v => rad pos v < n

theorem mem_ball {pos : V → ℤ × ℤ} {n : ℕ} {v : V} : v ∈ ball pos n ↔ rad pos v < n := by simp [ball]

/-- The sites with `N < rad < 2N`. -/
def shell (pos : V → ℤ × ℤ) (N : ℕ) : Finset V := Finset.univ.filter fun v => (N : ℤ) < rad pos v ∧ rad pos v < 2 * N

/-- Averaging first over a part of the free spins. -/
theorem integral_part {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] {Φ : (V → Rotor m) → E}
    (hΦ : Continuous Φ) {S B : Finset V} (hS : S ⊆ B) (p : V → Rotor m) :
    ∫ s, Φ (splice B p s) ∂spins V m = ∫ s, ∫ s', Φ (splice S (splice B p s) s') ∂spins V m ∂spins V m := by
  have e := integral_splice (hΦ.comp (continuous_splice_right B p)) S
  simp only [Function.comp] at e
  rw [← e]
  refine integral_congr_ae (Eventually.of_forall fun s => integral_congr_ae (Eventually.of_forall fun s' => ?_))
  simp only
  congr 1
  funext v
  by_cases h1 : v ∈ S
  · simp [splice, h1, hS h1]
  · by_cases h2 : v ∈ B <;> simp [splice, h1, h2]

theorem pairE_add (J J' : V → V → ℝ) (s : V → Rotor m) : pairE (fun x y => J x y + J' x y) s = pairE J s + pairE J' s := by
  simp only [pairE, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

theorem pairE_congr {J : V → V → ℝ} {s s' : V → Rotor m} (h : ∀ x y, x ≠ y → J x y ≠ 0 → dotR (s x) (s y) = dotR (s' x) (s' y)) :
    pairE J s = pairE J s' := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · simp [hxy]
  · rw [if_neg hxy, if_neg hxy]
    by_cases hJ : J x y = 0
    · simp [hJ]
    · rw [h x y hxy hJ]

theorem dotR_turn {i j : Fin (m + 2)} (hij : i ≠ j) (t : ℝ) (s s' : Rotor m) : dotR (turn hij t s) (turn hij t s') = dotR s s' := by
  unfold turn; exact dotR_sphereMap _ s s'

theorem comp_zero_turn_pi (s : Rotor (k + 1)) : comp 0 (turn ne01 Real.pi s) = -comp 0 s := by
  rw [comp_turn, if_pos rfl, if_neg ne01, Real.cos_pi, Real.sin_pi]; ring

/-- The couplings with an end in `B`. -/
def cutIn (B : Finset V) (J : V → V → ℝ) (x y : V) : ℝ := if x ∈ B ∨ y ∈ B then J x y else 0

/-- The other couplings. -/
def cutOut (B : Finset V) (J : V → V → ℝ) (x y : V) : ℝ := if x ∈ B ∨ y ∈ B then 0 else J x y

theorem pairE_cut (B : Finset V) (J : V → V → ℝ) (s : V → Rotor m) : pairE J s = pairE (cutIn B J) s + pairE (cutOut B J) s := by
  rw [← pairE_add]
  congr 1; funext x y
  unfold cutIn cutOut; split_ifs <;> ring

/-- **One annulus**: a bound `a` on the mean of the first component at the centre given the spins at `rad ≥ N` becomes `ε a` given the
spins at `rad ≥ 2N`. -/
theorem mean_step {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, 8 ≤ N₀ ∧ ∀ N, N₀ ≤ N → ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (pos : V → ℤ × ℤ) (R : ℕ), Loc J β pos R → 2 * N ≤ R → ∀ x₀, rad pos x₀ < N → ∀ a, 0 ≤ a →
      (∀ p : V → Rotor (k + 1), |mR J (ball pos N) p fun s => comp 0 (s x₀)| ≤ a * mR J (ball pos N) p fun _ => 1) →
      ∀ p : V → Rotor (k + 1), |mR J (ball pos (2 * N)) p fun s => comp 0 (s x₀)| ≤ ε * a * mR J (ball pos (2 * N)) p fun _ => 1 := by
  obtain ⟨N₀, hN₀, hturn⟩ := half_turn hβ (ε := 2 * ε) (by positivity)
  refine ⟨N₀, hN₀, fun N hN k V _ _ J pos R h hR x₀ hx₀ a ha hyp p => ?_⟩
  have hN8 : 8 ≤ N := hN₀.trans hN
  set B := ball pos N with hB
  set B' := ball pos (2 * N) with hB'
  set M := shell pos N with hM
  have hBB' : B ⊆ B' := fun v hv => mem_ball.2 (by have := mem_ball.1 hv; push_cast; omega)
  have hMB' : M ⊆ B' := fun v hv => mem_ball.2 (by have := (Finset.mem_filter.1 hv).2.2; push_cast; omega)
  have hnearR : ∀ x y, rad pos x < R → x ≠ y → J x y ≠ 0 → |rad pos x - rad pos y| ≤ 1 := fun x y hx hxy hJ => rad_sub_le (h.near x hx y hxy hJ)
  have hRZ : (2 * N : ℤ) ≤ R := by exact_mod_cast hR
  -- the couplings off the ball form an annulus
  have hAnn : Ann (cutOut B J) β M pos N := by
    refine ⟨h.inj, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun v => by simp [hM, shell], fun x hx y hxy hJ => ?_, fun x y hJ hx hy => ?_⟩
    · simp only [cutOut, or_comm, h.symm x y]
    · unfold cutOut; split_ifs; exacts [le_rfl, h.nonneg x y]
    · unfold cutOut; split_ifs; exacts [hβ, h.le x y]
    · refine h.near x (by have := (Finset.mem_filter.1 hx).2.2; omega) y hxy fun h0 => hJ ?_
      unfold cutOut; rw [h0, ite_self]
    · have hJ' : J x y ≠ 0 := fun h0 => hJ (by unfold cutOut; rw [h0, ite_self])
      have hxy : x ≠ y := fun e => by rw [e] at hx; omega
      have := abs_le.1 (hnearR x y (by omega) hxy hJ')
      omega
  let ti : V → ℝ := innerInd pos N
  let tw : (V → Rotor (k + 1)) → V → Rotor (k + 1) := halfTurn pos N
  have htiB' : ∀ v ∉ B', ti v = 0 := fun v hv => if_neg fun hc => hv (mem_ball.2 (by push_cast; omega))
  have htiM : ∀ v ∈ M, ti v = 0 := fun v hv => if_neg (not_le.2 (Finset.mem_filter.1 hv).2.1)
  have htwc : Continuous tw := (continuous_twist ne01 ti).comp (continuous_const.prodMk continuous_id)
  let Ein : (V → Rotor (k + 1)) → ℝ := fun s => Real.exp (pairE (cutIn B J) s)
  let Emid : (V → Rotor (k + 1)) → ℝ := fun s => Real.exp (pairE (cutOut B J) s)
  have hEin : Continuous Ein := Real.continuous_exp.comp (continuous_pairE _)
  have hEmid : Continuous Emid := Real.continuous_exp.comp (continuous_pairE _)
  have hE : ∀ s, Real.exp (pairE J s) = Ein s * Emid s := fun s => by simp only [Ein, Emid]; rw [← Real.exp_add, ← pairE_cut]
  have hf : Continuous fun s : V → Rotor (k + 1) => comp 0 (s x₀) := (continuous_comp 0).comp (continuous_apply x₀)
  have hx₀B : x₀ ∈ B := mem_ball.2 hx₀
  -- the inner energy only sees the sites with `rad ≤ N`
  have hinner : ∀ x y, x ≠ y → cutIn B J x y ≠ 0 → rad pos x ≤ N ∧ rad pos y ≤ N := by
    intro x y hxy hJ
    unfold cutIn at hJ
    by_cases hc : x ∈ B ∨ y ∈ B
    · rw [if_pos hc] at hJ
      rcases hc with hx | hy
      · have hx' := mem_ball.1 hx
        have := abs_le.1 (hnearR x y (by omega) hxy hJ)
        constructor <;> omega
      · have hy' := mem_ball.1 hy
        have := abs_le.1 (hnearR y x (by omega) hxy.symm (by rwa [h.symm]))
        constructor <;> omega
    · rw [if_neg hc] at hJ; exact (hJ rfl).elim
  have hEin_tw : ∀ s, Ein (tw s) = Ein s := fun s => by
    simp only [Ein]; congr 1
    refine pairE_congr fun x y hxy hJ => ?_
    obtain ⟨h1, h2⟩ := hinner x y hxy hJ
    simp only [tw, halfTurn, twist, innerInd, if_pos h1, if_pos h2, dotR_turn]
  have hEin_M : ∀ q s, Ein (splice M q s) = Ein q := fun q s => by
    simp only [Ein]; congr 1
    refine pairE_congr fun x y hxy hJ => ?_
    obtain ⟨h1, h2⟩ := hinner x y hxy hJ
    have hn : ∀ v, rad pos v ≤ N → v ∉ M := fun v hv hc => absurd (Finset.mem_filter.1 hc).2.1 (not_lt.2 hv)
    simp only [splice, if_neg (hn x h1), if_neg (hn y h2)]
  have houter : ∀ x y, cutOut B J x y ≠ 0 → x ∉ B ∧ y ∉ B := fun x y hJ => by
    unfold cutOut at hJ
    by_cases hc : x ∈ B ∨ y ∈ B
    · rw [if_pos hc] at hJ; exact (hJ rfl).elim
    · exact not_or.1 hc
  have hEmid_B : ∀ q s, Emid (splice B q s) = Emid q := fun q s => by
    simp only [Emid]; congr 1
    refine pairE_congr fun x y hxy hJ => ?_
    obtain ⟨h1, h2⟩ := houter x y hJ
    simp only [splice, if_neg h1, if_neg h2]
  have hEmid_twB : ∀ q s, Emid (tw (splice B q s)) = Emid (tw q) := fun q s => by
    simp only [Emid]; congr 1
    refine pairE_congr fun x y hxy hJ => ?_
    obtain ⟨h1, h2⟩ := houter x y hJ
    simp only [tw, halfTurn, twist, splice, if_neg h1, if_neg h2]
  have hBM : ∀ v ∈ M, v ∉ B := fun v hv hc => by
    have h1 := (Finset.mem_filter.1 hv).2.1
    have h2 := mem_ball.1 hc
    omega
  -- the integrals over the ball and over the shell
  let g : ((V → Rotor (k + 1)) → ℝ) → (V → Rotor (k + 1)) → ℝ := fun f q => ∫ s, f (splice B q s) * Ein (splice B q s) ∂spins V (k + 1)
  have hgc : ∀ {f : (V → Rotor (k + 1)) → ℝ}, Continuous f → Continuous (g f) := fun hf => continuous_integral_splice (hf.mul hEin) B
  have hgM : ∀ (f : (V → Rotor (k + 1)) → ℝ), (∀ q s, f (splice M q s) = f q) → ∀ q s, g f (splice M q s) = g f q := by
    intro f hfM q s
    refine integral_congr_ae (Eventually.of_forall fun s' => ?_)
    have e : splice B (splice M q s) s' = splice M (splice B q s') s := by
      funext v
      by_cases h1 : v ∈ M
      · simp [splice, h1, hBM v h1]
      · by_cases h2 : v ∈ B <;> simp [splice, h1, h2]
    simp only [e, hfM, hEin_M]
  let Zm : (V → Rotor (k + 1)) → ℝ := fun q => mR (cutOut B J) M q fun _ => 1
  have hZm : ∀ q, Zm q = ∫ s, Emid (splice M q s) ∂spins V (k + 1) := fun q => by simp only [Zm, mR, one_mul, Emid]
  have hZmc : Continuous Zm := by rw [funext hZm]; exact continuous_integral_splice hEmid M
  have hZmtw : ∀ q, Zm (tw q) = ∫ s, Emid (tw (splice M q s)) ∂spins V (k + 1) := fun q => by
    rw [hZm]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [tw, halfTurn]
    rw [splice_twist_out ne01 htiM]
  -- the reduction of an integral of `f · Ein · U`, `U` one of the two outer weights
  have red : ∀ (f U : (V → Rotor (k + 1)) → ℝ), Continuous f → Continuous U → (∀ q s, U (splice B q s) = U q) → (∀ q s, f (splice M q s) = f q) →
      ∫ s, f (splice B' p s) * Ein (splice B' p s) * U (splice B' p s) ∂spins V (k + 1)
        = ∫ s, g f (splice B' p s) * ∫ s', U (splice M (splice B' p s) s') ∂spins V (k + 1) ∂spins V (k + 1) := by
    intro f U hfc hUc hUB hfM
    rw [integral_part (Φ := fun q => f q * Ein q * U q) ((hfc.mul hEin).mul hUc) hBB' p]
    simp only [hUB, integral_mul_const]
    rw [integral_part (Φ := fun q => g f q * U q) ((hgc hfc).mul hUc) hMB' p]
    simp only [hgM f hfM, integral_const_mul]
  have hfM : ∀ q s : V → Rotor (k + 1), comp 0 (splice M q s x₀) = comp 0 (q x₀) := fun q s => by
    simp only [splice, if_neg fun hc => hBM x₀ hc hx₀B]
  -- the numerator, turned
  have hnum1 : mR J B' p (fun s => comp 0 (s x₀)) = ∫ s, comp 0 (splice B' p s x₀) * Ein (splice B' p s) * Emid (splice B' p s) ∂spins V (k + 1) := by
    simp only [mR, hE, mul_assoc]
  have hnum2 : mR J B' p (fun s => comp 0 (s x₀)) = -∫ s, comp 0 (splice B' p s x₀) * Ein (splice B' p s) * Emid (tw (splice B' p s)) ∂spins V (k + 1) := by
    have hΦ : Continuous fun s : V → Rotor (k + 1) => comp 0 (splice B' p s x₀) * Ein (splice B' p s) * Emid (splice B' p s) :=
      ((hf.mul hEin).mul hEmid).comp (continuous_splice_right B' p)
    rw [hnum1, ← integral_twist ne01 ti Real.pi hΦ, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only
    rw [splice_twist ne01 htiB']
    have e1 : comp 0 (twist ne01 ti Real.pi (splice B' p s) x₀) = -comp 0 (splice B' p s x₀) := by
      have : ti x₀ = 1 := if_pos hx₀.le
      simp only [twist, this, mul_one, comp_zero_turn_pi]
    have e2 : Ein (twist ne01 ti Real.pi (splice B' p s)) = Ein (splice B' p s) := hEin_tw _
    rw [e1, e2]; simp only [tw, halfTurn, ti]; ring
  have hden : mR J B' p (fun _ => 1) = ∫ s, g (fun _ => 1) (splice B' p s) * Zm (splice B' p s) ∂spins V (k + 1) := by
    have h1 := red (fun _ => 1) Emid continuous_const hEmid hEmid_B fun _ _ => rfl
    simp only [← hZm] at h1
    rw [← h1]
    simp only [mR, hE, one_mul]
  rw [red (fun s => comp 0 (s x₀)) Emid hf hEmid hEmid_B hfM] at hnum1
  rw [red (fun s => comp 0 (s x₀)) (fun q => Emid (tw q)) hf (hEmid.comp htwc) hEmid_twB hfM] at hnum2
  simp only [← hZm] at hnum1
  simp only [← hZmtw] at hnum2
  -- the bound of the inner mean
  have hg1 : ∀ q, |g (fun s => comp 0 (s x₀)) q| ≤ a * g (fun _ => 1) q := by
    intro q
    have h1 := hyp q
    have e : ∀ f : (V → Rotor (k + 1)) → ℝ, mR J B q f = g f q * Emid q := fun f => by
      simp only [mR, hE, hEmid_B, g, ← mul_assoc]
      exact integral_mul_const _ _
    rw [e, e, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 (Real.exp_pos _)
  have hg0 : ∀ q, 0 ≤ g (fun _ => 1) q := fun q => integral_nonneg fun s => mul_nonneg zero_le_one (Real.exp_nonneg _)
  have hcs := continuous_splice_right (m := k + 1) B' p
  have hi1 : Integrable (fun s => g (fun s => comp 0 (s x₀)) (splice B' p s) * Zm (splice B' p s)) (spins V (k + 1)) :=
    integrable_spinsR (((hgc hf).mul hZmc).comp hcs)
  have hi2 : Integrable (fun s => g (fun s => comp 0 (s x₀)) (splice B' p s) * Zm (tw (splice B' p s))) (spins V (k + 1)) :=
    integrable_spinsR (((hgc hf).mul (hZmc.comp htwc)).comp hcs)
  have h2 : 2 * mR J B' p (fun s => comp 0 (s x₀))
      = ∫ s, g (fun s => comp 0 (s x₀)) (splice B' p s) * (Zm (splice B' p s) - Zm (tw (splice B' p s))) ∂spins V (k + 1) := by
    simp only [mul_sub]
    rw [integral_sub hi1 hi2, ← hnum1]; linarith
  have h3 : |2 * mR J B' p (fun s => comp 0 (s x₀))| ≤ ∫ s, (2 * ε * a) * (g (fun _ => 1) (splice B' p s) * Zm (splice B' p s)) ∂spins V (k + 1) := by
    rw [h2]
    refine abs_integral_le_integral_abs.trans (integral_mono (integrable_spinsR ?_) ((integrable_spinsR ?_).const_mul _) fun s => ?_)
    · exact (((hgc hf).mul (hZmc.sub (hZmc.comp htwc))).comp hcs).abs
    · exact ((hgc continuous_const).mul hZmc).comp hcs
    · simp only
      rw [abs_mul]
      have h4 := hg1 (splice B' p s)
      have h5 := hturn N hN k V (cutOut B J) M pos hAnn (splice B' p s)
      calc _ ≤ (a * g (fun _ => 1) (splice B' p s)) * (2 * ε * Zm (splice B' p s)) :=
            mul_le_mul h4 h5 (abs_nonneg _) (mul_nonneg ha (hg0 _))
        _ = _ := by ring
  rw [integral_const_mul, ← hden, abs_mul, abs_two] at h3
  linarith

/-- **The mean of a spin given the spins outside a large ball.** -/
theorem mean_le_pow {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, 8 ≤ N₀ ∧ ∀ (K k : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (pos : V → ℤ × ℤ) (R : ℕ), Loc J β pos R → N₀ * 2 ^ K ≤ R → ∀ x₀, pos x₀ = 0 → ∀ p : V → Rotor (k + 1),
      |mR J (ball pos (N₀ * 2 ^ K)) p fun s => comp 0 (s x₀)| ≤ ε ^ K * mR J (ball pos (N₀ * 2 ^ K)) p fun _ => 1 := by
  obtain ⟨N₀, hN₀, hstep⟩ := mean_step hβ hε
  refine ⟨N₀, hN₀, fun K => ?_⟩
  induction K with
  | zero =>
    intro k V _ _ J pos R _ _ x₀ _ p
    simp only [pow_zero, one_mul]
    have hf : Continuous fun s : V → Rotor (k + 1) => comp 0 (s x₀) := (continuous_comp 0).comp (continuous_apply x₀)
    unfold mR
    refine abs_integral_le_integral_abs.trans (integral_mono (integrable_mR _ J p hf).abs (integrable_mR _ J p continuous_const) fun s => ?_)
    simp only
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (abs_comp_le 0 _) (Real.exp_nonneg _)
  | succ K ih =>
    intro k V _ _ J pos R h hR x₀ hx₀ p
    have e : N₀ * 2 ^ (K + 1) = 2 * (N₀ * 2 ^ K) := by rw [pow_succ]; ring
    have hle : N₀ ≤ N₀ * 2 ^ K := Nat.le_mul_of_pos_right _ (by positivity)
    have hr : rad pos x₀ < ((N₀ * 2 ^ K : ℕ) : ℤ) := by
      have h0 : rad pos x₀ = 0 := by simp [rad, hx₀]
      rw [h0]; exact_mod_cast lt_of_lt_of_le (by norm_num) (hN₀.trans hle)
    rw [e] at hR ⊢
    rw [pow_succ, mul_comm (ε ^ K) ε]
    exact hstep (N₀ * 2 ^ K) hle k V J pos R h hR x₀ hr (ε ^ K) (by positivity)
      (fun p => ih k V J pos R h (by omega) x₀ hx₀ p) p

end RH.RotorGap
