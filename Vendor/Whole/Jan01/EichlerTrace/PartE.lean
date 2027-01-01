import Vendor.Whole.Jan01.EichlerTrace.Defs

/-!
# Part E: the class-number side (computable `H_p`, Euler's criterion, the regrouping by orders, the join at 167)

New, elementary. Uses `RH.CMCorners.legendre167_eq` (the model for `eulerSym_eq_legendreSym`), `RH.CMCorners.ordersOf`,
`unitIndex`, `hurwitz167`, `eichlerSum`, and the index set of `RH.Gross23.hurwitz12`.
-/

set_option autoImplicit false

namespace RH.EichlerTrace

/-- **E1. Euler's criterion is Mathlib's Legendre symbol** (the proof of `RH.CMCorners.legendre167_eq`, at every odd
prime). -/
theorem eulerSym_eq_legendreSym (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ) :
    eulerSym p d = legendreSym p d := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2)
  have h2 : 2 < p := by have := (Fact.out : p.Prime).two_le; omega
  have : Fact (2 < p) := ⟨h2⟩
  have hne : (-1 : ZMod p) ≠ 1 := ZMod.neg_one_ne_one
  unfold eulerSym
  by_cases h0 : (d : ZMod p) = 0
  · rw [if_pos h0, (legendreSym.eq_zero_iff p d).2 h0]
  · rw [if_neg h0]
    have he : ((legendreSym p d : ℤ) : ZMod p) = (d : ZMod p) ^ (p / 2) := legendreSym.eq_pow p d
    have hp : (p - 1) / 2 = p / 2 := by omega
    rw [hp]
    rcases legendreSym.eq_one_or_neg_one p h0 with h | h <;> rw [h] at he ⊢ <;> push_cast at he
    · rw [if_pos he.symm]
    · rw [if_neg fun h1 => hne (he.trans h1)]

/-! ## The content bijection (helpers for E2) -/
/-- The third coefficient `c = (b² + N)/4a` of the form at `(a, b)`. -/
def cAt (N a : ℕ) (b : ℤ) : ℤ := (b ^ 2 + N) / (4 * a)

theorem isRedAt_iff' {N a : ℕ} {b : ℤ} :
    IsRedAt N a b ↔ (4 * (a : ℤ)) ∣ b ^ 2 + N ∧ (a : ℤ) ≤ cAt N a b ∧ ((a : ℤ) = cAt N a b → 0 ≤ b) := Iff.rfl

theorem contentAt_eq' (N a : ℕ) (b : ℤ) : contentAt N a b = Int.gcd a (Int.gcd b (cAt N a b)) := rfl

theorem invUnitAt_eq' (N a : ℕ) (b : ℤ) : invUnitAt N a b =
    if b = 0 ∧ (a : ℤ) = cAt N a b then 1 / 2 else if b = a ∧ (a : ℤ) = cAt N a b then 1 / 3 else 1 := rfl

theorem red_c {N a : ℕ} {b : ℤ} (h : IsRedAt N a b) : 4 * (a : ℤ) * cAt N a b = b ^ 2 + N :=
  Int.mul_ediv_cancel' h.1

theorem cAt_of_eq {N a : ℕ} {b c : ℤ} (ha : 0 < a) (h : 4 * (a : ℤ) * c = b ^ 2 + N) : cAt N a b = c := by
  unfold cAt; rw [← h]; exact Int.mul_ediv_cancel_left _ (by positivity)

theorem isRedAt_of_eq {N a : ℕ} {b c : ℤ} (ha : 0 < a) (h : 4 * (a : ℤ) * c = b ^ 2 + N) :
    IsRedAt N a b ↔ (a : ℤ) ≤ c ∧ ((a : ℤ) = c → 0 ≤ b) := by
  rw [isRedAt_iff', cAt_of_eq ha h]
  exact ⟨fun h' => h'.2, fun h' => ⟨⟨c, h.symm⟩, h'⟩⟩

/-- Scaling a reduced form by `f`. -/
theorem scale_up {N e f a' : ℕ} {b' : ℤ} (hf : 0 < f) (hN : (N : ℤ) = f * f * e) (ha : 0 < a')
    (h : IsRedAt e a' b') :
    IsRedAt N (f * a') ((f : ℤ) * b') ∧ contentAt N (f * a') ((f : ℤ) * b') = f * contentAt e a' b' ∧
      invUnitAt N (f * a') ((f : ℤ) * b') = invUnitAt e a' b' := by
  have hc' := red_c h
  obtain ⟨-, hle, hb⟩ := h
  set c' := cAt e a' b' with hc'def
  have hf0 : (f : ℤ) ≠ 0 := by positivity
  have hfp : (0 : ℤ) < f := by exact_mod_cast hf
  have hc : 4 * ((f * a' : ℕ) : ℤ) * (f * c') = ((f : ℤ) * b') ^ 2 + N := by
    push_cast; rw [hN]; linear_combination (f : ℤ) ^ 2 * hc'
  have hcN : cAt N (f * a') ((f : ℤ) * b') = f * c' := cAt_of_eq (Nat.mul_pos hf ha) hc
  refine ⟨?_, ?_, ?_⟩
  · rw [isRedAt_of_eq (Nat.mul_pos hf ha) hc]
    push_cast
    refine ⟨mul_le_mul_of_nonneg_left hle hfp.le, fun h1 => ?_⟩
    exact mul_nonneg hfp.le (hb (mul_left_cancel₀ hf0 h1))
  · rw [contentAt_eq', contentAt_eq', hcN, Int.gcd_mul_left, Int.natAbs_natCast]
    push_cast
    rw [Int.gcd_mul_left, Int.natAbs_natCast]
  · rw [invUnitAt_eq', invUnitAt_eq', hcN]
    push_cast
    simp only [mul_eq_zero, hf0, false_or, mul_right_inj' hf0]
    rfl

theorem scale_down {N e f a' : ℕ} {b' c' : ℤ} (hf : 0 < f) (hN : (N : ℤ) = f * f * e) (ha : 0 < a')
    (h : IsRedAt N (f * a') ((f : ℤ) * b')) (hc : cAt N (f * a') ((f : ℤ) * b') = f * c') : IsRedAt e a' b' := by
  have h4 := red_c h
  rw [hc] at h4
  push_cast at h4
  have hf0 : (f : ℤ) ≠ 0 := by positivity
  have hfp : (0 : ℤ) < f := by exact_mod_cast hf
  have h4' : 4 * (a' : ℤ) * c' = b' ^ 2 + e := by
    have : ((f : ℤ) * f) * (4 * a' * c') = (f * f) * (b' ^ 2 + e) := by rw [hN] at h4; linear_combination h4
    exact mul_left_cancel₀ (mul_ne_zero hf0 hf0) this
  rw [isRedAt_of_eq ha h4']
  obtain ⟨-, hle, hb⟩ := isRedAt_iff'.1 h
  rw [hc] at hle hb
  push_cast at hle hb
  refine ⟨le_of_mul_le_mul_left hle hfp, fun h1 => ?_⟩
  have := hb (by rw [h1])
  exact nonneg_of_mul_nonneg_right (by linarith) hfp


/-- The reduced forms of discriminant `−N`, as pairs `(a, b)`, `1 ≤ a ≤ √N`, `−a < b ≤ a`. -/
noncomputable def redSet (N : ℕ) : Finset (Σ _ : ℕ, ℤ) :=
  ((Finset.Icc 1 (Nat.sqrt N)).sigma fun a => Finset.Ioc (-(a : ℤ)) a).filter fun x => IsRedAt N x.1 x.2

theorem mem_redSet {N : ℕ} {x : Σ _ : ℕ, ℤ} :
    x ∈ redSet N ↔ (1 ≤ x.1 ∧ x.1 ≤ Nat.sqrt N) ∧ (-(x.1 : ℤ) < x.2 ∧ x.2 ≤ x.1) ∧ IsRedAt N x.1 x.2 := by
  simp [redSet, Finset.mem_sigma, and_assoc]

/-- The double sum of `RH.Gross23.hurwitz12`'s index set is the sum over `redSet`. -/
theorem sum_forms {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → ℤ → M) :
    (∑ a ∈ Finset.Icc 1 (Nat.sqrt N), ∑ j ∈ Finset.range (2 * a),
      if IsRedAt N a ((j : ℤ) - a + 1) then F a ((j : ℤ) - a + 1) else 0) = ∑ x ∈ redSet N, F x.1 x.2 := by
  rw [redSet, Finset.sum_filter, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  apply Finset.sum_nbij' (fun j : ℕ => (j : ℤ) - a + 1) (fun b : ℤ => (b + a - 1).toNat)
  · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ioc]; omega
  · intro b hb; simp only [Finset.mem_Ioc] at hb; simp only [Finset.mem_range]; omega
  · intro j _; omega
  · intro b hb; simp only [Finset.mem_Ioc] at hb; omega
  · intro j _; rfl

theorem sqrt_scale {N e f a : ℕ} (hf : 0 < f) (hN : N = f * f * e) : f * a ≤ Nat.sqrt N ↔ a ≤ Nat.sqrt e := by
  rw [Nat.le_sqrt, Nat.le_sqrt, hN, show f * a * (f * a) = f * f * (a * a) by ring]
  exact Nat.mul_le_mul_left_iff (Nat.mul_pos hf hf)

theorem sq_mod_four (b : ℤ) : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd' b with ⟨k, rfl | rfl⟩
  · left; ring_nf; omega
  · right; ring_nf; omega

theorem conductorsOf_nodup (N : ℕ) : (conductorsOf N).Nodup := List.Nodup.filter _ List.nodup_range

theorem mem_conductorsOf {N f : ℕ} : f ∈ (conductorsOf N).toFinset ↔
    f < N + 1 ∧ 0 < f ∧ f * f ∣ N ∧ ((N / (f * f)) % 4 = 0 ∨ (N / (f * f)) % 4 = 3) := by
  simp [conductorsOf, List.mem_range]

/-- The content of a reduced form divides its three coefficients. -/
theorem content_dvd {N a : ℕ} {b : ℤ} :
    (contentAt N a b : ℤ) ∣ a ∧ (contentAt N a b : ℤ) ∣ b ∧ (contentAt N a b : ℤ) ∣ cAt N a b := by
  rw [contentAt_eq']
  refine ⟨Int.gcd_dvd_left .., (Int.gcd_dvd_right ..).trans (Int.gcd_dvd_left ..),
    (Int.gcd_dvd_right ..).trans (Int.gcd_dvd_right ..)⟩

/-- A reduced form of discriminant `−N` with content `g` lies over an order: `g² ∣ N`, `N/g² ≡ 0, 3 (mod 4)`. -/
theorem content_mem {N : ℕ} (hN : N ≠ 0) :
    ∀ x ∈ redSet N, contentAt N x.1 x.2 ∈ (conductorsOf N).toFinset := by
  intro x hx
  obtain ⟨⟨ha1, -⟩, -, hr⟩ := mem_redSet.1 hx
  have hc := red_c hr
  have hg : 0 < contentAt N x.1 x.2 := by
    rw [contentAt_eq']; exact Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast (by omega : x.1 ≠ 0))
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ := content_dvd (N := N) (a := x.1) (b := x.2)
  set g := contentAt N x.1 x.2
  have hg0 : (g : ℤ) ≠ 0 := by positivity
  rw [hc', hb', ha'] at hc
  have hNg : (N : ℤ) = g * g * (4 * a' * c' - b' ^ 2) := by linear_combination -hc
  have hdvd : g * g ∣ N := by
    have : ((g * g : ℕ) : ℤ) ∣ (N : ℤ) := ⟨_, by push_cast; exact hNg⟩
    exact_mod_cast this
  have hq : ((N / (g * g) : ℕ) : ℤ) = 4 * a' * c' - b' ^ 2 := by
    have h1 : ((g * g : ℕ) : ℤ) * ((N / (g * g) : ℕ) : ℤ) = (N : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
    rw [Nat.cast_mul, hNg] at h1
    exact mul_left_cancel₀ (mul_ne_zero hg0 hg0) h1
  rw [mem_conductorsOf]
  refine ⟨?_, hg, hdvd, ?_⟩
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd
    have := Nat.le_mul_self g
    omega
  · have h4 := sq_mod_four b'
    rw [mul_assoc] at hq
    generalize b' ^ 2 = B at hq h4
    generalize a' * c' = A at hq
    omega

/-- **The content bijection**: the reduced forms of discriminant `−N` with content `f` are `f` times the primitive
reduced forms of discriminant `−N/f²`, with the same `1/u`. -/
theorem fiber_sum {N f : ℕ} (hf : f ∈ (conductorsOf N).toFinset) :
    ∑ x ∈ (redSet N).filter (fun x => contentAt N x.1 x.2 = f), invUnitAt N x.1 x.2 =
      ∑ y ∈ (redSet (N / (f * f))).filter (fun y => contentAt (N / (f * f)) y.1 y.2 = 1),
        invUnitAt (N / (f * f)) y.1 y.2 := by
  obtain ⟨-, hf0, hdvd, -⟩ := mem_conductorsOf.1 hf
  set e := N / (f * f)
  have hNe : N = f * f * e := (Nat.mul_div_cancel' hdvd).symm
  have hNz : (N : ℤ) = f * f * e := by rw [hNe]; push_cast; ring
  have hfp : (0 : ℤ) < f := by exact_mod_cast hf0
  symm
  apply Finset.sum_nbij' (fun y => (⟨f * y.1, (f : ℤ) * y.2⟩ : Σ _ : ℕ, ℤ))
    (fun x => (⟨x.1 / f, x.2 / (f : ℤ)⟩ : Σ _ : ℕ, ℤ))
  · intro y hy
    rw [Finset.mem_filter, mem_redSet] at hy
    obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, hr⟩, hp⟩ := hy
    obtain ⟨hr', hc', -⟩ := scale_up hf0 hNz h1 hr
    rw [Finset.mem_filter, mem_redSet]
    refine ⟨⟨⟨Nat.mul_pos hf0 h1, (sqrt_scale hf0 hNe).2 h2⟩, ⟨?_, ?_⟩, hr'⟩, by rw [hc', hp, mul_one]⟩
    · push_cast; nlinarith
    · push_cast; nlinarith
  · intro x hx
    rw [Finset.mem_filter, mem_redSet] at hx
    obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, hr⟩, hp⟩ := hx
    obtain ⟨hda, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ := content_dvd (N := N) (a := x.1) (b := x.2)
    rw [hp] at hda hb' hc'
    obtain ⟨a', ha'⟩ : f ∣ x.1 := by exact_mod_cast hda
    obtain ⟨a, b⟩ := x
    simp only at ha' hb' hc' h1 h2 h3 h4 hr hp ⊢
    subst ha' hb'
    have ha0 : 0 < a' := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
    have hre := scale_down hf0 hNz ha0 hr hc'
    obtain ⟨-, hcon, -⟩ := scale_up hf0 hNz ha0 hre
    rw [Finset.mem_filter, mem_redSet]
    simp only [Nat.mul_div_cancel_left _ hf0, Int.mul_ediv_cancel_left _ hfp.ne']
    refine ⟨⟨⟨ha0, (sqrt_scale hf0 hNe).1 h2⟩, ⟨?_, ?_⟩, hre⟩, ?_⟩
    · push_cast at h3; nlinarith
    · push_cast at h4; nlinarith
    · rw [hp] at hcon
      exact (Nat.mul_eq_left hf0.ne').1 hcon.symm
  · intro y _
    simp only [Nat.mul_div_cancel_left _ hf0, Int.mul_ediv_cancel_left _ hfp.ne']
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hda, hdb, -⟩ := content_dvd (N := N) (a := x.1) (b := x.2)
    rw [hx.2] at hda hdb
    have hda' : f ∣ x.1 := by exact_mod_cast hda
    obtain ⟨a, b⟩ := x
    simp only at hda' hdb ⊢
    rw [Nat.mul_div_cancel' hda', Int.mul_ediv_cancel' hdb]
  · intro y hy
    rw [Finset.mem_filter, mem_redSet] at hy
    exact (scale_up hf0 hNz hy.1.1.1 hy.1.2.2).2.2.symm

/-- The primitive reduced forms of discriminant `−e`, weighted `1/u`, sum to `h(−e)/u(−e)`. -/
theorem prim_sum (e : ℕ) :
    ∑ y ∈ (redSet e).filter (fun y => contentAt e y.1 y.2 = 1), invUnitAt e y.1 y.2 =
      (primClassNumber e : ℚ) / RH.CMCorners.unitIndex e := by
  have hpc : (primClassNumber e : ℚ) = ∑ y ∈ (redSet e).filter (fun y => contentAt e y.1 y.2 = 1), (1 : ℚ) := by
    rw [Finset.sum_filter, ← sum_forms e (fun a b => if contentAt e a b = 1 then (1 : ℚ) else 0)]
    unfold primClassNumber
    push_cast
    simp only [ite_and]
  by_cases h3 : e = 3
  · subst h3
    rw [Finset.sum_filter]
    refine (sum_forms 3 (fun a b => if contentAt 3 a b = 1 then invUnitAt 3 a b else 0)).symm.trans ?_
    decide +kernel
  by_cases h4 : e = 4
  · subst h4
    rw [Finset.sum_filter]
    refine (sum_forms 4 (fun a b => if contentAt 4 a b = 1 then invUnitAt 4 a b else 0)).symm.trans ?_
    decide +kernel
  rw [hpc, show (RH.CMCorners.unitIndex e : ℚ) = 1 by simp [RH.CMCorners.unitIndex, h3, h4], div_one]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_filter, mem_redSet] at hy
  obtain ⟨⟨⟨h1, -⟩, -, hr⟩, hp⟩ := hy
  have hc := red_c hr
  rw [contentAt_eq'] at hp
  rw [invUnitAt_eq']
  generalize cAt e y.1 y.2 = c at hp hc ⊢
  split_ifs with ha hb
  · exfalso
    obtain ⟨hb0, hac⟩ := ha
    rw [hb0, ← hac] at hp
    simp only [Int.gcd_zero_left, Int.natAbs_natCast, Int.gcd_self] at hp
    rw [← hac, hb0, hp] at hc
    push_cast at hc
    omega
  · exfalso
    obtain ⟨hba, hac⟩ := hb
    rw [hba, ← hac] at hp
    simp only [Int.gcd_self, Int.natAbs_natCast] at hp
    rw [← hac, hba, hp] at hc
    push_cast at hc
    omega
  · rfl


/-- **E2. `H_p(N)` regrouped by orders**: for `N > 0`,
`H_p(N) = Σ_{−N = f²(−e)} h(−e)/u(−e) · (1 − {O_{−e}/p})/2`, the sum over `RH.CMCorners.ordersOf N`. A reduced form of
discriminant `−N` with content `g` is `g` times a primitive reduced form of discriminant `−N/g²`, and `u` depends only on
the primitive form. -/
theorem hurwitzP_eq_sum_orders (p N : ℕ) (hN : N ≠ 0) :
    hurwitzP p N = ((RH.CMCorners.ordersOf N).map fun e =>
      (primClassNumber e : ℚ) / RH.CMCorners.unitIndex e * (1 - eichlerSym p e) / 2).sum := by
  rw [ordersOf_eq, List.map_map, ← List.sum_toFinset _ (conductorsOf_nodup N)]
  unfold hurwitzP
  rw [if_neg hN]
  refine (sum_forms N (fun a b => invUnitAt N a b * ((1 - eichlerSym p (N / contentAt N a b ^ 2)) / 2))).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => contentAt N x.1 x.2) (content_mem hN)]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Finset.sum_congr rfl (g := fun x => invUnitAt N x.1 x.2 * ((1 - eichlerSym p (N / (f * f))) / 2))
    (fun x hx => by rw [(Finset.mem_filter.1 hx).2, sq]), ← Finset.sum_mul, fiber_sum hf, prim_sum]
  simp only [Function.comp]
  ring

/-- **E3. The join at 167**: `hurwitzP 167` is the tree's `RH.CMCorners.hurwitz167` on its range `D ≤ 48`, so
`eichlerSumP 167 n = RH.CMCorners.eichlerSum n` for `n ≤ 12` (the tree's `trace_formula` at 167 is this theorem's
instance). By `decide +kernel`. -/
theorem hurwitzP_167 : ∀ D ∈ Finset.range 49, hurwitzP 167 D = RH.CMCorners.hurwitz167 D := by
  decide +kernel

theorem eichlerSumP_167 : ∀ n ∈ Finset.range 13, eichlerSumP 167 n = RH.CMCorners.eichlerSum n := by
  decide +kernel

/-- **E4. Values to be checked by `decide +kernel`** (the receipts' numbers; Python check 2027-01-01): `Tr B(25)` at
167, 197, 263, 349 and `Tr B(1) = h`. -/
theorem eichlerSumP_values :
    eichlerSumP 167 25 = 61 ∧ eichlerSumP 197 25 = 39 ∧ eichlerSumP 263 25 = 63 ∧ eichlerSumP 349 25 = 55 ∧
      eichlerSumP 197 1 = 17 ∧ eichlerSumP 263 1 = 23 ∧ eichlerSumP 349 1 = 29 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end RH.EichlerTrace
