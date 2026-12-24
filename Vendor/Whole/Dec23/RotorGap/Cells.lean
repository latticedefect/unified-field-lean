import Vendor.Whole.Dec23.RotorGap.Stiffness
import Vendor.Whole.Dec23.RotorGap.Window

/-!
# Functions on an annulus of a square lattice at many scales

`Ann J β M pos N`: a finite graph with couplings `J` whose part around a site is a piece of the square lattice. `pos` gives the
coordinates, `rad v` is the larger of the two absolute values, `M` is the set `N < rad v < 2N`, a site of `M` is coupled only to sites at
distance one in the coordinates, by at most `β`, and no coupling joins the sites `rad ≤ N` to the sites `rad ≥ 2N`.

On it: `ang`, equal to `1` for `rad ≤ N`, to `0` for `rad ≥ 2N`, with differences at most `2/N` along the couplings; a cut-off `cut` that
vanishes off `M`; and the family `fam n (k, q) = 2^{-k/2} cut · cell k q · exp (i 2^k ang)`, `k < n`, where the cells `cell k q` have side
about `N / 2^k` and squares adding up to one. The estimates:

* `sum_fam_sq`: `∑_q |fam|² ≤ 2^{-j}` at each site, over the cells of the scale `2^j`;
* `sum_grd_fam_sq`: `∑_q |grd fam|² ≤ 324 · 2^j / N²` along a coupling;
* `Ann.wS_le`, `Ann.wS_le_all`: sums over the couplings, by counting sites.

Why it is here: the commutator form of the family is `n` times the gradient of `ang`, up to small errors, so its response is about `n²`
times that of `ang`, while the cost grows like `n`.
-/

set_option autoImplicit false

namespace RH.RotorGap

open Finset RH.RotorLeeYang

variable {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- The larger of the two absolute values of the coordinates. -/
def rad (pos : V → ℤ × ℤ) (v : V) : ℤ := max |(pos v).1| |(pos v).2|

/-- A finite graph whose sites with `N < rad < 2N` form a piece of an annulus of the square lattice. -/
structure Ann (J : V → V → ℝ) (β : ℝ) (M : Finset V) (pos : V → ℤ × ℤ) (N : ℕ) : Prop where
  inj : Function.Injective pos
  symm : ∀ x y, J x y = J y x
  nonneg : ∀ x y, 0 ≤ J x y
  le : ∀ x y, J x y ≤ β
  mem : ∀ v, v ∈ M ↔ (N : ℤ) < rad pos v ∧ rad pos v < 2 * N
  near : ∀ x ∈ M, ∀ y, x ≠ y → J x y ≠ 0 → |(pos x).1 - (pos y).1| ≤ 1 ∧ |(pos x).2 - (pos y).2| ≤ 1
  split : ∀ x y, J x y ≠ 0 → rad pos x ≤ N → (2 * N : ℤ) ≤ rad pos y → False

variable {J : V → V → ℝ} {β : ℝ} {M : Finset V} {pos : V → ℤ × ℤ} {N : ℕ}

/-- Two sites joined by a coupling, one of them free. -/
def Lnk (J : V → V → ℝ) (M : Finset V) (x y : V) : Prop := x ≠ y ∧ J x y ≠ 0 ∧ (x ∈ M ∨ y ∈ M)

noncomputable instance (x y : V) : Decidable (Lnk J M x y) := Classical.dec _

theorem Ann.beta_nonneg (h : Ann J β M pos N) (x : V) : 0 ≤ β := (h.nonneg x x).trans (h.le x x)

theorem Ann.near' (h : Ann J β M pos N) {x y : V} (hl : Lnk J M x y) :
    |(pos x).1 - (pos y).1| ≤ 1 ∧ |(pos x).2 - (pos y).2| ≤ 1 := by
  obtain ⟨hne, hJ, hx | hy⟩ := hl
  · exact h.near x hx y hne hJ
  · have := h.near y hy x hne.symm (by rwa [h.symm])
    rwa [abs_sub_comm, abs_sub_comm (pos y).2] at this

theorem rad_sub_le {x y : V} (h : |(pos x).1 - (pos y).1| ≤ 1 ∧ |(pos x).2 - (pos y).2| ≤ 1) : |rad pos x - rad pos y| ≤ 1 := by
  obtain ⟨h1, h2⟩ := h
  unfold rad
  rw [abs_le] at *
  rcases max_cases |(pos x).1| |(pos x).2| with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases max_cases |(pos y).1| |(pos y).2| with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rw [e1, e2] <;>
    rcases abs_cases (pos x).1 with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases abs_cases (pos x).2 with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
    rcases abs_cases (pos y).1 with ⟨a3, _⟩ | ⟨a3, _⟩ <;> rcases abs_cases (pos y).2 with ⟨a4, _⟩ | ⟨a4, _⟩ <;>
    constructor <;> omega

theorem Ann.rad_le (h : Ann J β M pos N) {x y : V} (hl : Lnk J M x y) : rad pos x ≤ 2 * N ∧ rad pos y ≤ 2 * N := by
  have h1 := abs_le.1 (rad_sub_le (h.near' hl))
  obtain ⟨_, _, hx | hy⟩ := hl
  · have := (h.mem x).1 hx; constructor <;> omega
  · have := (h.mem y).1 hy; constructor <;> omega

/-! ## Counting sites and couplings -/

/-- The sites with both coordinates within `ρ` of those of `x`. -/
noncomputable def boxAt (pos : V → ℤ × ℤ) (a : ℤ × ℤ) (ρ : ℝ) : Finset V :=
  univ.filter fun z => |((pos z).1 : ℝ) - a.1| ≤ ρ ∧ |((pos z).2 : ℝ) - a.2| ≤ ρ

theorem card_line_le (a : ℤ) {ρ : ℝ} (hρ : 0 ≤ ρ) : ((Icc (a - ⌊ρ⌋) (a + ⌊ρ⌋)).card : ℝ) ≤ 2 * ρ + 1 := by
  have h0 : 0 ≤ ⌊ρ⌋ := Int.floor_nonneg.2 hρ
  have h1 := Int.floor_le ρ
  rw [Int.card_Icc, show a + ⌊ρ⌋ + 1 - (a - ⌊ρ⌋) = 2 * ⌊ρ⌋ + 1 by ring]
  have h2 : (((2 * ⌊ρ⌋ + 1).toNat : ℤ) : ℝ) = 2 * ⌊ρ⌋ + 1 := by rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
  have h3 : (((2 * ⌊ρ⌋ + 1).toNat : ℕ) : ℝ) = 2 * ⌊ρ⌋ + 1 := by rw [← h2]; norm_cast
  rw [h3]; linarith

theorem card_boxAt_le (hinj : Function.Injective pos) (a : ℤ × ℤ) {ρ : ℝ} (hρ : 0 ≤ ρ) : ((boxAt pos a ρ).card : ℝ) ≤ (2 * ρ + 1) ^ 2 := by
  have h1 : (boxAt pos a ρ).card ≤ ((Icc (a.1 - ⌊ρ⌋) (a.1 + ⌊ρ⌋)) ×ˢ (Icc (a.2 - ⌊ρ⌋) (a.2 + ⌊ρ⌋))).card := by
    refine card_le_card_of_injOn pos (fun z hz => ?_) hinj.injOn
    have hz' := (mem_filter.1 (mem_coe.1 hz)).2
    have aux : ∀ u v : ℤ, |(u : ℝ) - v| ≤ ρ → u ∈ Icc (v - ⌊ρ⌋) (v + ⌊ρ⌋) := fun u v h => by
      rw [abs_le] at h
      have h1 : u - v ≤ ⌊ρ⌋ := Int.le_floor.2 (by push_cast; linarith)
      have h2 : v - u ≤ ⌊ρ⌋ := Int.le_floor.2 (by push_cast; linarith)
      rw [mem_Icc]; omega
    exact mem_coe.2 (mem_product.2 ⟨aux _ _ hz'.1, aux _ _ hz'.2⟩)
  rw [card_product] at h1
  calc ((boxAt pos a ρ).card : ℝ) ≤ ((Icc (a.1 - ⌊ρ⌋) (a.1 + ⌊ρ⌋)).card : ℝ) * ((Icc (a.2 - ⌊ρ⌋) (a.2 + ⌊ρ⌋)).card : ℝ) := by exact_mod_cast h1
    _ ≤ (2 * ρ + 1) * (2 * ρ + 1) := mul_le_mul (card_line_le _ hρ) (card_line_le _ hρ) (Nat.cast_nonneg _) (by linarith)
    _ = _ := by ring

/-- **A sum over the couplings** of a function that is at most `B` on the couplings starting in `S` and zero elsewhere. -/
theorem Ann.wS_le (h : Ann J β M pos N) (hβ : 0 ≤ β) {φ : V → V → ℝ} (S : Finset V) {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ x y, x ≠ y → J x y ≠ 0 → φ x y ≤ if Lnk J M x y ∧ x ∈ S then B else 0) : wS J φ ≤ 5 * β * B * S.card := by
  classical
  have h1 : ∀ x y, (if x = y then 0 else J x y / 2 * φ x y) ≤ if x ∈ S ∧ y ∈ boxAt pos (pos x) 1 then β / 2 * B else 0 := by
    intro x y
    have h0 : 0 ≤ if x ∈ S ∧ y ∈ boxAt pos (pos x) 1 then β / 2 * B else 0 := by split_ifs <;> positivity
    by_cases hxy : x = y
    · rw [if_pos hxy]; exact h0
    rw [if_neg hxy]
    by_cases hJ : J x y = 0
    · rw [hJ]; simpa using h0
    have h2 := hφ x y hxy hJ
    by_cases hl : Lnk J M x y ∧ x ∈ S
    · rw [if_pos hl] at h2
      have hn := h.near' hl.1
      have hy : y ∈ boxAt pos (pos x) 1 := by
        refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
        · rw [abs_sub_comm]; exact_mod_cast hn.1
        · rw [abs_sub_comm]; exact_mod_cast hn.2
      rw [if_pos ⟨hl.2, hy⟩]
      exact (mul_le_mul_of_nonneg_left h2 (div_nonneg (h.nonneg x y) two_pos.le)).trans
        (mul_le_mul_of_nonneg_right (by linarith [h.le x y]) hB)
    · rw [if_neg hl] at h2
      exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (h.nonneg x y) two_pos.le) h2).trans h0
  calc wS J φ ≤ ∑ x, ∑ y, if x ∈ S ∧ y ∈ boxAt pos (pos x) 1 then β / 2 * B else 0 := sum_le_sum fun x _ => sum_le_sum fun y _ => h1 x y
    _ ≤ ∑ x, if x ∈ S then 9 * (β / 2 * B) else 0 := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ S
        · simp only [hx, true_and, if_true]
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          have h3 := card_boxAt_le h.inj (pos x) (zero_le_one' ℝ)
          have h4 : (univ.filter fun y => y ∈ boxAt pos (pos x) 1) = boxAt pos (pos x) 1 := by ext; simp
          rw [h4]
          exact mul_le_mul_of_nonneg_right (h3.trans (by norm_num)) (by positivity)
        · simp [hx]
    _ = S.card * (9 * (β / 2 * B)) := by rw [← sum_filter, sum_const, nsmul_eq_mul]; simp
    _ ≤ _ := by
        have : 0 ≤ (S.card : ℝ) * (β * B) := by positivity
        nlinarith

/-- The sites with `rad ≤ 2N`. -/
def disc (pos : V → ℤ × ℤ) (N : ℕ) : Finset V := univ.filter fun v => rad pos v ≤ 2 * N

theorem card_disc_le (h : Ann J β M pos N) (hN : 1 ≤ N) : ((disc pos N).card : ℝ) ≤ 25 * (N : ℝ) ^ 2 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : disc pos N ⊆ boxAt pos (0, 0) (2 * N) := fun v hv => by
    have hv' := (mem_filter.1 hv).2
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · simp only [Int.cast_zero, sub_zero]
      exact_mod_cast (le_max_left _ _).trans hv'
    · simp only [Int.cast_zero, sub_zero]
      exact_mod_cast (le_max_right _ _).trans hv'
  calc ((disc pos N).card : ℝ) ≤ (boxAt pos (0, 0) (2 * N)).card := by exact_mod_cast card_le_card h1
    _ ≤ (2 * (2 * N) + 1) ^ 2 := card_boxAt_le h.inj _ (by positivity)
    _ ≤ (5 * N) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = _ := by ring

theorem Lnk.mem_disc (h : Ann J β M pos N) {x y : V} (hl : Lnk J M x y) : x ∈ disc pos N ∧ y ∈ disc pos N :=
  ⟨mem_filter.2 ⟨mem_univ _, (h.rad_le hl).1⟩, mem_filter.2 ⟨mem_univ _, (h.rad_le hl).2⟩⟩

/-- A sum over all the couplings with a free end of a function at most `B`. -/
theorem Ann.wS_le_all (h : Ann J β M pos N) (hβ : 0 ≤ β) (hN : 1 ≤ N) {φ : V → V → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ x y, Lnk J M x y → φ x y ≤ B) (hφ0 : ∀ x y, x ≠ y → J x y ≠ 0 → x ∉ M → y ∉ M → φ x y ≤ 0) :
    wS J φ ≤ 125 * β * B * (N : ℝ) ^ 2 := by
  have h1 := h.wS_le hβ (φ := φ) (disc pos N) hB fun x y hxy hJ => by
    by_cases hl : Lnk J M x y
    · rw [if_pos ⟨hl, (hl.mem_disc h).1⟩]; exact hφ x y hl
    · rw [if_neg fun hc => hl hc.1]
      have : ¬ (x ∈ M ∨ y ∈ M) := fun hc => hl ⟨hxy, hJ, hc⟩
      exact hφ0 x y hxy hJ (fun hx => this (Or.inl hx)) fun hy => this (Or.inr hy)
  refine h1.trans ?_
  have h2 := card_disc_le h hN
  have h3 : 0 ≤ 5 * β * B := by positivity
  calc _ ≤ 5 * β * B * (25 * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 h3
    _ = _ := by ring

/-! ## The functions -/

/-- The angle: `1` for `rad ≤ 5N/4`, `0` for `rad ≥ 7N/4`. -/
noncomputable def ang (pos : V → ℤ × ℤ) (N : ℕ) (v : V) : ℝ := max 0 (min 1 (7 / 2 - 2 * ((rad pos v : ℝ) / N)))

/-- The cut-off: `0` for `rad ≤ N` and for `rad ≥ 2N`, and `1` between `9N/8` and `15N/8`. -/
noncomputable def cut (pos : V → ℤ × ℤ) (N : ℕ) (v : V) : ℝ :=
  max 0 (min 1 (min (8 * ((rad pos v : ℝ) / N - 1)) (8 * (2 - (rad pos v : ℝ) / N))))

/-- The cell `q` of the scale `2^j`. -/
noncomputable def cell (pos : V → ℤ × ℤ) (N j : ℕ) (q : ℤ × ℤ) (v : V) : ℝ :=
  win (2 ^ j * ((pos v).1 : ℝ) / N - q.1) * win (2 ^ j * ((pos v).2 : ℝ) / N - q.2)

/-- The function of the cell `q` of the scale `2^j`. -/
noncomputable def fam (pos : V → ℤ × ℤ) (N : ℕ) (i : ℕ × (ℤ × ℤ)) (v : V) : ℂ :=
  ((√((1 / 2) ^ i.1) * (cut pos N v * cell pos N i.1 i.2 v) : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 ^ i.1 * ang pos N v : ℝ) : ℂ))

/-- The cells of one scale. -/
noncomputable def cells (n : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 ^ (n + 1) + 1)) (2 ^ (n + 1) + 1) ×ˢ Icc (-(2 ^ (n + 1) + 1)) (2 ^ (n + 1) + 1)

/-- The indices of the family. -/
noncomputable def idx (n : ℕ) : Finset (ℕ × (ℤ × ℤ)) := range n ×ˢ cells n

theorem clamp_sub_le (a b : ℝ) : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have h1 := abs_max_sub_max_le_max 0 (min 1 a) 0 (min 1 b)
  have h2 := abs_min_sub_min_le_max 1 a 1 b
  simp only [sub_self, abs_zero] at h1 h2
  rw [max_eq_right (abs_nonneg (min 1 a - min 1 b))] at h1
  rw [max_eq_right (abs_nonneg (a - b))] at h2
  exact h1.trans h2

theorem rad_div_sub_le (hN : 1 ≤ N) {x y : V} (h : |(pos x).1 - (pos y).1| ≤ 1 ∧ |(pos x).2 - (pos y).2| ≤ 1) :
    |(rad pos x : ℝ) / N - (rad pos y : ℝ) / N| ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← sub_div, abs_div, abs_of_pos hN']
  refine div_le_div_of_nonneg_right ?_ hN'.le
  exact_mod_cast rad_sub_le h

theorem ang_sub_le (hN : 1 ≤ N) {x y : V} (h : |(pos x).1 - (pos y).1| ≤ 1 ∧ |(pos x).2 - (pos y).2| ≤ 1) :
    |ang pos N y - ang pos N x| ≤ 2 / N := by
  refine (clamp_sub_le _ _).trans ?_
  rw [show 7 / 2 - 2 * ((rad pos y : ℝ) / N) - (7 / 2 - 2 * ((rad pos x : ℝ) / N)) = 2 * ((rad pos x : ℝ) / N - (rad pos y : ℝ) / N) by ring,
    abs_mul, abs_two]
  have := rad_div_sub_le hN h
  calc _ ≤ 2 * (1 / (N : ℝ)) := by linarith
    _ = _ := by ring

theorem cut_sub_le (hN : 1 ≤ N) {x y : V} (h : |(pos x).1 - (pos y).1| ≤ 1 ∧ |(pos x).2 - (pos y).2| ≤ 1) :
    |cut pos N y - cut pos N x| ≤ 8 / N := by
  refine (clamp_sub_le _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  have h1 := rad_div_sub_le hN h
  have e : (8 : ℝ) / N = 8 * (1 / N) := by ring
  rw [e]
  refine max_le ?_ ?_
  · rw [show 8 * ((rad pos y : ℝ) / N - 1) - 8 * ((rad pos x : ℝ) / N - 1) = -(8 * ((rad pos x : ℝ) / N - (rad pos y : ℝ) / N)) by ring,
      abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  · rw [show 8 * (2 - (rad pos y : ℝ) / N) - 8 * (2 - (rad pos x : ℝ) / N) = 8 * ((rad pos x : ℝ) / N - (rad pos y : ℝ) / N) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith

theorem cut_nonneg (v : V) : 0 ≤ cut pos N v := le_max_left _ _

theorem cut_le_one (v : V) : cut pos N v ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cut_eq_zero (h : Ann J β M pos N) (hN : 1 ≤ N) {v : V} (hv : v ∉ M) : cut pos N v = 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [h.mem, not_and_or, not_lt, not_lt] at hv
  refine max_eq_left ((min_le_right _ _).trans ?_)
  rcases hv with hv | hv
  · refine (min_le_left _ _).trans ?_
    have h1 : (rad pos v : ℝ) ≤ N := by exact_mod_cast hv
    have h2 : (rad pos v : ℝ) / N ≤ 1 := (div_le_one hN').2 h1
    linarith
  · refine (min_le_right _ _).trans ?_
    have h1 : (2 : ℝ) * N ≤ rad pos v := by exact_mod_cast hv
    have h2 : 2 ≤ (rad pos v : ℝ) / N := (le_div_iff₀ hN').2 h1
    linarith

theorem ang_eq_one (hN : 1 ≤ N) {v : V} (hv : rad pos v ≤ N) : ang pos N v = 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (rad pos v : ℝ) ≤ N := by exact_mod_cast hv
  have h2 : (rad pos v : ℝ) / N ≤ 1 := (div_le_one hN').2 h1
  rw [ang, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem ang_eq_zero (hN : 1 ≤ N) {v : V} (hv : 2 * (N : ℤ) ≤ rad pos v) : ang pos N v = 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (2 : ℝ) * N ≤ rad pos v := by exact_mod_cast hv
  have h2 : 2 ≤ (rad pos v : ℝ) / N := (le_div_iff₀ hN').2 h1
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- Where the angle changes, the cut-off is one. -/
theorem cut_eq_one (hN : 8 ≤ N) {x y : V} (h : |(pos x).1 - (pos y).1| ≤ 1 ∧ |(pos x).2 - (pos y).2| ≤ 1)
    (hne : ang pos N x ≠ ang pos N y) : cut pos N x = 1 ∧ cut pos N y = 1 := by
  have hN' : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 := rad_div_sub_le (N := N) (le_trans (by norm_num) hN) h
  have h2 : 1 / (N : ℝ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hN'
  rw [abs_le] at h1
  unfold ang at hne
  unfold cut
  set t := (rad pos x : ℝ) / N
  set u := (rad pos y : ℝ) / N
  have h3 : ¬ (t ≤ 5 / 4 ∧ u ≤ 5 / 4) := fun hc => hne (by
    rw [min_eq_left (by linarith [hc.1] : (1 : ℝ) ≤ 7 / 2 - 2 * t), min_eq_left (by linarith [hc.2] : (1 : ℝ) ≤ 7 / 2 - 2 * u)])
  have h4 : ¬ (7 / 4 ≤ t ∧ 7 / 4 ≤ u) := fun hc => hne (by
    rw [max_eq_left ((min_le_right _ _).trans (by linarith [hc.1])), max_eq_left ((min_le_right _ _).trans (by linarith [hc.2]))])
  have h5 : 9 / 8 ≤ t ∧ 9 / 8 ≤ u := by
    rw [not_and_or, not_le, not_le] at h3
    rcases h3 with h3 | h3 <;> constructor <;> linarith
  have h6 : t ≤ 15 / 8 ∧ u ≤ 15 / 8 := by
    rw [not_and_or, not_le, not_le] at h4
    rcases h4 with h4 | h4 <;> constructor <;> linarith
  constructor
  · rw [min_eq_left (le_min (by linarith [h5.1]) (by linarith [h6.1])), max_eq_right zero_le_one]
  · rw [min_eq_left (le_min (by linarith [h5.2]) (by linarith [h6.2])), max_eq_right zero_le_one]

theorem fam_eq_zero (h : Ann J β M pos N) (hN : 1 ≤ N) (i : ℕ × (ℤ × ℤ)) : ∀ v ∉ M, fam pos N i v = 0 := fun v hv => by
  rw [fam, cut_eq_zero h hN hv]; simp

/-! ## The sums over the cells of one scale -/

theorem sum_cell_sq_le (n j : ℕ) (v : V) : ∑ q ∈ cells n, cell pos N j q v ^ 2 ≤ 1 := by
  simp only [cells, cell, sum_product, mul_pow]
  simp only [← mul_sum]
  rw [← sum_mul]
  exact mul_le_one₀ (sum_win_sq_le _ _) (sum_nonneg fun _ _ => sq_nonneg _) (sum_win_sq_le _ _)

theorem abs_scaled_le {j n : ℕ} (hj : j < n) (hN : 1 ≤ N) {a : ℤ} (ha : |a| ≤ 2 * N) : |2 ^ j * (a : ℝ) / N| ≤ ((2 ^ (n + 1) + 1 : ℤ) : ℝ) - 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : |(a : ℝ)| ≤ 2 * N := by exact_mod_cast ha
  rw [abs_div, abs_mul, abs_of_pos hN', abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j), div_le_iff₀ hN']
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hj.le
  push_cast
  rw [pow_succ]
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) j]

theorem sum_cell_sq {n j : ℕ} (hj : j < n) (hN : 1 ≤ N) {v : V} (hv : rad pos v ≤ 2 * N) : ∑ q ∈ cells n, cell pos N j q v ^ 2 = 1 := by
  simp only [cells, cell, sum_product, mul_pow]
  simp only [← mul_sum]
  rw [← sum_mul, sum_win_sq (abs_scaled_le hj hN ((le_max_left _ _).trans hv)), sum_win_sq (abs_scaled_le hj hN ((le_max_right _ _).trans hv)), one_mul]

theorem scaled_sub_le {j : ℕ} (hN : 1 ≤ N) {a b : ℤ} (h : |a - b| ≤ 1) : |2 ^ j * (b : ℝ) / N - 2 ^ j * (a : ℝ) / N| ≤ 2 ^ j / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : |(a : ℝ) - b| ≤ 1 := by exact_mod_cast h
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hN', abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j), abs_sub_comm]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) h1) hN'.le

theorem sum_cell_diff (n : ℕ) {j : ℕ} (hN : 1 ≤ N) (hj : 2 ^ j ≤ N) {x y : V} (h : |(pos x).1 - (pos y).1| ≤ 1 ∧ |(pos x).2 - (pos y).2| ≤ 1) :
    ∑ q ∈ cells n, (cell pos N j q y - cell pos N j q x) ^ 2 ≤ 40 * (4 ^ j / N ^ 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hj' : (2 : ℝ) ^ j / N ≤ 1 := (div_le_one hN').2 (by exact_mod_cast hj)
  set Q := Icc (-(2 ^ (n + 1) + 1 : ℤ)) (2 ^ (n + 1) + 1)
  set a1 := 2 ^ j * ((pos x).1 : ℝ) / N
  set a2 := 2 ^ j * ((pos x).2 : ℝ) / N
  set b1 := 2 ^ j * ((pos y).1 : ℝ) / N
  set b2 := 2 ^ j * ((pos y).2 : ℝ) / N
  have h1 : |b1 - a1| ≤ 2 ^ j / N := scaled_sub_le hN h.1
  have h2 : |b2 - a2| ≤ 2 ^ j / N := scaled_sub_le hN h.2
  have e4 : ((2 : ℝ) ^ j / N) ^ 2 = 4 ^ j / N ^ 2 := by rw [div_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
  have d1 : ∑ q ∈ Q, (win (b1 - q) - win (a1 - q)) ^ 2 ≤ 10 * (4 ^ j / N ^ 2) :=
    (sum_win_diff Q (h1.trans hj')).trans (by rw [← e4, ← sq_abs (b1 - a1)]; gcongr)
  have d2 : ∑ q ∈ Q, (win (b2 - q) - win (a2 - q)) ^ 2 ≤ 10 * (4 ^ j / N ^ 2) :=
    (sum_win_diff Q (h2.trans hj')).trans (by rw [← e4, ← sq_abs (b2 - a2)]; gcongr)
  have pt : ∀ q : ℤ × ℤ, (cell pos N j q y - cell pos N j q x) ^ 2
      ≤ 2 * (win (b1 - q.1) ^ 2 * (win (b2 - q.2) - win (a2 - q.2)) ^ 2) + 2 * ((win (b1 - q.1) - win (a1 - q.1)) ^ 2 * win (a2 - q.2) ^ 2) := by
    intro q
    simp only [cell]
    nlinarith [sq_nonneg (win (b1 - q.1) * (win (b2 - q.2) - win (a2 - q.2)) - (win (b1 - q.1) - win (a1 - q.1)) * win (a2 - q.2))]
  calc _ ≤ ∑ q ∈ cells n, (2 * (win (b1 - q.1) ^ 2 * (win (b2 - q.2) - win (a2 - q.2)) ^ 2) + 2 * ((win (b1 - q.1) - win (a1 - q.1)) ^ 2 * win (a2 - q.2) ^ 2)) :=
        sum_le_sum fun q _ => pt q
    _ = 2 * ((∑ q ∈ Q, win (b1 - q) ^ 2) * ∑ q ∈ Q, (win (b2 - q) - win (a2 - q)) ^ 2)
        + 2 * ((∑ q ∈ Q, (win (b1 - q) - win (a1 - q)) ^ 2) * ∑ q ∈ Q, win (a2 - q) ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_mul_sum, sum_mul_sum, cells, sum_product, sum_product]
    _ ≤ 2 * (1 * (10 * (4 ^ j / N ^ 2))) + 2 * ((10 * (4 ^ j / N ^ 2)) * 1) := by
        have p1 := sum_win_sq_le Q b1
        have p2 := sum_win_sq_le Q a2
        have n1 : 0 ≤ ∑ q ∈ Q, (win (b2 - q) - win (a2 - q)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        have n2 : 0 ≤ ∑ q ∈ Q, win (a2 - q) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        have n3 : (0 : ℝ) ≤ 4 ^ j / N ^ 2 := by positivity
        gcongr
    _ = _ := by ring

theorem norm_fam_sq (j : ℕ) (q : ℤ × ℤ) (v : V) : ‖fam pos N (j, q) v‖ ^ 2 = (1 / 2) ^ j * (cut pos N v * cell pos N j q v) ^ 2 := by
  have e : ‖Complex.exp (Complex.I * ((2 ^ j * ang pos N v : ℝ) : ℂ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rw [fam, norm_mul, e, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]

theorem sum_fam_sq (n j : ℕ) (v : V) : ∑ q ∈ cells n, ‖fam pos N (j, q) v‖ ^ 2 ≤ (1 / 2) ^ j := by
  simp only [norm_fam_sq, ← mul_sum]
  refine mul_le_of_le_one_right (by positivity) (le_trans (sum_le_sum fun q _ => ?_) (sum_cell_sq_le (pos := pos) (N := N) n j v))
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (cut_nonneg v) (cut_le_one v))

/-- **The gradients of the functions of one scale.** -/
theorem sum_grd_fam_sq (n : ℕ) {j : ℕ} (hN : 1 ≤ N) (hj : 2 ^ j ≤ N) {x y : V} (h : |(pos x).1 - (pos y).1| ≤ 1 ∧ |(pos x).2 - (pos y).2| ≤ 1) :
    ∑ q ∈ cells n, ‖grd (fam pos N (j, q)) x y‖ ^ 2 ≤ 324 * (2 ^ j / N ^ 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set A := cut pos N x
  set B := cut pos N y
  set θ := ang pos N x
  set θ' := ang pos N y
  have hAB : |B - A| ≤ 8 / N := cut_sub_le hN h
  have hθ : |θ' - θ| ≤ 2 / N := ang_sub_le hN h
  have pt : ∀ q : ℤ × ℤ, ‖grd (fam pos N (j, q)) x y‖ ^ 2 ≤ (1 / 2) ^ j * (3 * (64 / N ^ 2 * cell pos N j q y ^ 2
      + (cell pos N j q y - cell pos N j q x) ^ 2 + 4 * 4 ^ j / N ^ 2 * cell pos N j q x ^ 2)) := by
    intro q
    set P := cell pos N j q x
    set Q := cell pos N j q y
    set e := Complex.exp (Complex.I * ((2 ^ j * θ : ℝ) : ℂ)) with he
    set e' := Complex.exp (Complex.I * ((2 ^ j * θ' : ℝ) : ℂ)) with he'
    have ne : ‖e‖ = 1 := by rw [he, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have ne' : ‖e'‖ = 1 := by rw [he', mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have hee : ‖e' - e‖ ≤ 2 ^ j * (2 / N) := by
      have h1 : e' - e = e * (Complex.exp (Complex.I * ((2 ^ j * (θ' - θ) : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, he, he', ← Complex.exp_add]; congr 2; push_cast; ring
      rw [h1, norm_mul, ne, one_mul]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)]
      gcongr
    have h1 : grd (fam pos N (j, q)) x y = ((√((1 / 2) ^ j) : ℝ) : ℂ) * (((B - A) * Q : ℝ) * e' + (A * (Q - P) : ℝ) * e' + (A * P : ℝ) * (e' - e)) := by
      have g1 : fam pos N (j, q) y = ((√((1 / 2) ^ j) * (B * Q) : ℝ) : ℂ) * e' := rfl
      have g2 : fam pos N (j, q) x = ((√((1 / 2) ^ j) * (A * P) : ℝ) : ℂ) * e := rfl
      rw [grd, g1, g2]; push_cast; ring
    have h2 : ‖(((B - A) * Q : ℝ) : ℂ) * e' + ((A * (Q - P) : ℝ) : ℂ) * e' + ((A * P : ℝ) : ℂ) * (e' - e)‖
        ≤ 8 / N * |Q| + |Q - P| + 2 ^ j * (2 / N) * |P| := by
      refine norm_add_le_of_le (norm_add_le_of_le ?_ ?_) ?_
      · rw [norm_mul, ne', mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]; gcongr
      · rw [norm_mul, ne', mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (cut_nonneg x)]
        exact mul_le_of_le_one_left (abs_nonneg _) (cut_le_one x)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (cut_nonneg x), mul_comm (2 ^ j * (2 / (N : ℝ)))]
        exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (cut_le_one x)) hee (norm_nonneg _) (abs_nonneg _)
    rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_) (by positivity)
    have h3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
    refine (h3 _ _ _).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
    have h4 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
    rw [h4]; field_simp; ring
  have hs1 := sum_cell_sq_le (pos := pos) (N := N) n j y
  have hs2 := sum_cell_sq_le (pos := pos) (N := N) n j x
  have hs3 := sum_cell_diff n hN hj h
  have h41 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  calc _ ≤ ∑ q ∈ cells n, (1 / 2 : ℝ) ^ j * (3 * (64 / N ^ 2 * cell pos N j q y ^ 2
          + (cell pos N j q y - cell pos N j q x) ^ 2 + 4 * 4 ^ j / N ^ 2 * cell pos N j q x ^ 2)) := sum_le_sum fun q _ => pt q
    _ = (1 / 2) ^ j * (3 * (64 / N ^ 2 * ∑ q ∈ cells n, cell pos N j q y ^ 2
          + ∑ q ∈ cells n, (cell pos N j q y - cell pos N j q x) ^ 2 + 4 * 4 ^ j / N ^ 2 * ∑ q ∈ cells n, cell pos N j q x ^ 2)) := by
        rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ (1 / 2) ^ j * (3 * (64 / N ^ 2 * 1 + 40 * (4 ^ j / N ^ 2) + 4 * 4 ^ j / N ^ 2 * 1)) := by gcongr
    _ ≤ (1 / 2) ^ j * (324 * (4 ^ j / N ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h5 : (64 : ℝ) / N ^ 2 ≤ 64 * (4 ^ j / N ^ 2) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h6 : (4 : ℝ) * 4 ^ j / N ^ 2 = 4 * (4 ^ j / N ^ 2) := by ring
        rw [h6]; linarith
    _ = 324 * (2 ^ j / N ^ 2) := by
        have h7 : (1 / 2 : ℝ) ^ j * 4 ^ j = 2 ^ j := by rw [← mul_pow]; norm_num
        rw [← h7]; ring

end RH.RotorGap
