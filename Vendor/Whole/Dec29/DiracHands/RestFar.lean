import Vendor.Whole.Dec29.DiracHands.RestClog

/-!
# The walls recede: the price of a clog at rest falls to its far price

Tom, 2026-12-29: "Prove price → π²", "its going to be gravities pull I bet", "its the word contraction the pull back, you start making mass
and gravity is going to pull you back likely what gives us pi".

The tile of `RestClog.lean` has its walls `5l` apart. Here the tile has any side `b` and the clog any place `p` inside it.

* `restB`, **`priceB`**: the fields of the tile of side `b` that are at rest off its inside, and the price of a clog at `p` among them.
  `priceB (5l) l (spot l)` is `restPrice l`.
* `inside`, `shiftF`, **`act_shift`**: a field that is at rest off the inside of its tile, put at any offset in a larger tile with rest round
  it, has the same action, the clog carried along. The faces that see only links at rest cost nothing (`fc_rest`).
* **`priceB_mono`**: so moving the walls out never raises the price.
* **`farPrice`**: the price of a clog at rest on any tile, the walls anywhere; at most `restPrice l < 461`.
* **`recede_tendsto`**: round any place, moving every wall out one place at a time, the price falls to `farPrice l` (`recede_anti`).

**The pull.** The walls cost because a clog's field comes back to rest only in the limit. The flat sheet with one unit of flux is rigid
(`tile_rigid`), and a field near it is pulled back at the rate of the sheet's lowest mode: its two lines round the sheet anticommute, so
every mode turns by half a turn round one of the sheet's sides and the least momentum is `π/l`. That is where the `π` comes from. On the
lattice the rate is `m = 2 arsinh(sin(π/2l))`. It is the contraction of `RH.SpinSlip.one_value`: one start, and only one, settles onto the
one-handed field, and as there it reaches rest only for ever. So with the walls a fixed number of `l` from the clog the price stays a hair
above its far value, by about `e^{−2m d}` for walls `d` places off.

**Computed, not proved** (the cheapest field run down the slope of the action as in `compute/thick_clog.py`, with `2l` places of rest added
round the tile of side `5l`, forces converged to `10⁻¹¹`). The action density along `3` from the clog falls by a factor `e^{3.1}`, then
`e^{2.8}` a place at `l = 2` and `e^{2.14}`, then `e^{1.98}` at `l = 3`, towards `e^{2m}` = `e^{2.63}`, `e^{1.93}` (`e^{2π/l}` in the limit).
Moving the walls out lowers the price from `6.673517` to `6.673485` at `l = 2` and from `9.072504` to `9.072493` at `l = 3`.

**Not here.** That `farPrice l` tends to `π²` as `l` grows. Its lower half is `RH.ClogLimit.clog_low` on a block of the tile's shape, which
the tree has only for four equal sides. Its upper half is a field at rest that is one-handed except in its tail: the self-dual fractional
instanton on `T² × R²`, which has no closed form. `RH.ThickClog.trial` has 't Hooft's abelian core, and its join to the walls costs about
`2π²(R/l + R²/l²)` (join 374). With the walls a fixed `5l` apart the limit is above `π²` by the tail.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ThickClog

open Real Finset Filter Topology StatementsV3 RH.ClogString

variable {l : ℕ} [NeZero l]

/-! ## The price on a tile of any side -/

/-- The fields of the tile of side `b` that are at rest off its inside. -/
def restB (b l : ℕ) [NeZero l] : Set (Lk b l → G) :=
  {V | ∀ a : Lk b l, used b a.1.2.1 a.1.2.2.1 a.1.2.2.2 → ¬isIn a → V a = std (E0 l) (E1 l) a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2}

theorem restB_five : restB (5 * l) l = restSet l := rfl

/-- The tile at rest. -/
def stdV (b l : ℕ) [NeZero l] : Lk b l → G := fun a => std (E0 l) (E1 l) a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2

theorem stdV_rest (b : ℕ) : stdV b l ∈ restB b l := fun _ _ _ => rfl

/-- **The price of a clog at `p` on the tile of side `b`.** -/
def priceB (b l : ℕ) [NeZero l] (p : ℕ × ℕ) : ℝ := sInf (sT b l p 1 '' restB b l)

theorem priceB_five : priceB (5 * l) l (spot l) = restPrice l := rfl

lemma bdd_priceB (b : ℕ) (p : ℕ × ℕ) : BddBelow (sT b l p 1 '' restB b l) := ⟨0, by rintro _ ⟨W, -, rfl⟩; exact act_nonneg _ _ _ _⟩

theorem priceB_le {b : ℕ} {p : ℕ × ℕ} {V : Lk b l → G} (hV : V ∈ restB b l) : priceB b l p ≤ sT b l p 1 V := csInf_le (bdd_priceB b p) ⟨V, hV, rfl⟩

theorem le_priceB {b : ℕ} {p : ℕ × ℕ} {a : ℝ} (h : ∀ V ∈ restB b l, a ≤ sT b l p 1 V) : a ≤ priceB b l p :=
  le_csInf ⟨_, stdV b l, stdV_rest b, rfl⟩ (by rintro _ ⟨V, hV, rfl⟩; exact h V hV)

theorem priceB_nonneg (b : ℕ) (p : ℕ × ℕ) : 0 ≤ priceB b l p := le_priceB fun _ _ => act_nonneg _ _ _ _

/-! ## Faces at rest cost nothing -/

/-- A face whose four links are at rest costs nothing, unless it is the clog's. -/
lemma fc_rest {p : ℕ × ℕ} {σ : ZMod 2} {H : Fld l} {x : Sh l} {i j : ℕ} {μ ν : Fin 4} (hμν : μ < ν)
    (h1 : H x i j μ = std (E0 l) (E1 l) x i j μ) (h2 : H (sx μ x) (si μ i) (sj μ j) ν = std (E0 l) (E1 l) (sx μ x) (si μ i) (sj μ j) ν)
    (h3 : H (sx ν x) (si ν i) (sj ν j) μ = std (E0 l) (E1 l) (sx ν x) (si ν i) (sj ν j) μ) (h4 : H x i j ν = std (E0 l) (E1 l) x i j ν)
    (hp : μ = 2 → ν = 3 → (i, j) ≠ p) : fc p σ H x i j μ ν = 0 := by
  have hr : rnd H x i j μ ν = rnd (std (E0 l) (E1 l)) x i j μ ν := by unfold rnd; rw [h1, h2, h3, h4]
  have hb : bit p σ x i j μ ν = bit p 0 x i j μ ν := by
    unfold bit
    split_ifs <;> simp_all
  rw [fc_far, hr, std_rnd p flat_end x i j hμν, hb, RH.Clog.far_self]
  norm_num

/-- The four links of a face that is not one of the tile's are off its inside. -/
lemma face_out {b i j : ℕ} {μ ν : Fin 4} (hμν : μ < ν) (h : ¬(i < b ∧ j < b ∧ tf i j (μ, ν))) :
    ¬inn b i j μ ∧ ¬inn b (si μ i) (sj μ j) ν ∧ ¬inn b (si ν i) (sj ν j) μ ∧ ¬inn b i j ν := by
  unfold inn si sj
  unfold tf at h
  rcases four μ with rfl | rfl | rfl | rfl <;> rcases four ν with rfl | rfl | rfl | rfl <;> simp at hμν h ⊢ <;> omega

/-! ## Putting a tile into a larger one -/

/-- The field of a tile with every link off its inside at rest. -/
def inside (b : ℕ) (V : Lk b l → G) : Fld l := fun x i j μ => if inn b i j μ then emb V x i j μ else std (E0 l) (E1 l) x i j μ

lemma inside_out {b : ℕ} (V : Lk b l → G) {x : Sh l} {i j : ℕ} {μ : Fin 4} (h : ¬inn b i j μ) : inside b V x i j μ = std (E0 l) (E1 l) x i j μ :=
  if_neg h

theorem sT_inside {b : ℕ} (p : ℕ × ℕ) (σ : ZMod 2) {V : Lk b l → G} (hV : V ∈ restB b l) : sT b l p σ V = act b p σ (inside b V) := by
  show act b p σ (emb V) = _
  refine act_congr p σ (emb_used _ fun a hu => ?_)
  unfold inside
  by_cases ha : inn b (a.1.2.1 : ℕ) (a.1.2.2.1 : ℕ) a.1.2.2.2
  · rw [if_pos ha, emb_val]
  · rw [if_neg ha]; exact hV a hu ha

/-- A field put at the offset `k`, with rest round it. -/
def shiftF (k : ℕ × ℕ) (F : Fld l) : Fld l := fun x i j μ => if k.1 ≤ i ∧ k.2 ≤ j then F x (i - k.1) (j - k.2) μ else std (E0 l) (E1 l) x i j μ

lemma shift_rest {b : ℕ} {k : ℕ × ℕ} {F : Fld l} (hF : ∀ x i j μ, ¬inn b i j μ → F x i j μ = std (E0 l) (E1 l) x i j μ) {x : Sh l} {i j : ℕ}
    {μ : Fin 4} (h : ¬(k.1 ≤ i ∧ k.2 ≤ j ∧ inn b (i - k.1) (j - k.2) μ)) : shiftF k F x i j μ = std (E0 l) (E1 l) x i j μ := by
  unfold shiftF
  split_ifs with h1
  · rw [hF _ _ _ _ fun h2 => h ⟨h1.1, h1.2, h2⟩]; rfl
  · rfl

/-- The four links of a face off the offset are at rest. -/
lemma face_off {b i j : ℕ} {k : ℕ × ℕ} {μ ν : Fin 4} (hμν : μ < ν) (h : ¬(k.1 ≤ i ∧ k.2 ≤ j)) :
    ¬(k.1 ≤ i ∧ k.2 ≤ j ∧ inn b (i - k.1) (j - k.2) μ) ∧ ¬(k.1 ≤ si μ i ∧ k.2 ≤ sj μ j ∧ inn b (si μ i - k.1) (sj μ j - k.2) ν) ∧
      ¬(k.1 ≤ si ν i ∧ k.2 ≤ sj ν j ∧ inn b (si ν i - k.1) (sj ν j - k.2) μ) ∧ ¬(k.1 ≤ i ∧ k.2 ≤ j ∧ inn b (i - k.1) (j - k.2) ν) := by
  unfold inn si sj
  rcases four μ with rfl | rfl | rfl | rfl <;> rcases four ν with rfl | rfl | rfl | rfl <;> simp at hμν h ⊢ <;> omega

lemma sum_shift {k b b' : ℕ} (h : k + b ≤ b') (g : ℕ → ℝ) : ∑ i ∈ range b', (if k ≤ i ∧ i - k < b then g (i - k) else 0) = ∑ i ∈ range b, g i := by
  rw [← sum_filter]
  have e : (range b').filter (fun i => k ≤ i ∧ i - k < b) = Ico k (k + b) := by ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [e, sum_Ico_eq_sum_range]
  simp

/-- One face of the larger tile: it is the face of the smaller one under it, or it costs nothing. -/
lemma face_shift {b : ℕ} {k : ℕ × ℕ} {p : ℕ × ℕ} (hp1 : p.1 < b) (hp2 : p.2 < b) (σ : ZMod 2) {F : Fld l}
    (hF : ∀ x i j μ, ¬inn b i j μ → F x i j μ = std (E0 l) (E1 l) x i j μ) (x : Sh l) (i j : ℕ) {q : Fin 4 × Fin 4} (hq : q ∈ pl) :
    (if tf i j q then fc (p.1 + k.1, p.2 + k.2) σ (shiftF k F) x i j q.1 q.2 else 0) =
      if k.1 ≤ i ∧ i - k.1 < b then (if k.2 ≤ j ∧ j - k.2 < b then (if tf (i - k.1) (j - k.2) q then fc p σ F x (i - k.1) (j - k.2) q.1 q.2 else 0) else 0) else 0 := by
  obtain ⟨μ, ν⟩ := q
  have hμν : μ < ν := (mem_filter.1 hq).2
  simp only
  by_cases hk : k.1 ≤ i ∧ k.2 ≤ j
  · have s : ∀ (y : Sh l) (i' j' : ℕ) (ρ : Fin 4), k.1 ≤ i' → k.2 ≤ j' → shiftF k F y i' j' ρ = F y (i' - k.1) (j' - k.2) ρ :=
      fun y i' j' ρ h1 h2 => if_pos ⟨h1, h2⟩
    have a1 : ∀ ρ : Fin 4, k.1 ≤ si ρ i ∧ si ρ i - k.1 = si ρ (i - k.1) := fun ρ => by unfold si; split_ifs <;> omega
    have a2 : ∀ ρ : Fin 4, k.2 ≤ sj ρ j ∧ sj ρ j - k.2 = sj ρ (j - k.2) := fun ρ => by unfold sj; split_ifs <;> omega
    have hr : rnd (shiftF k F) x i j μ ν = rnd F x (i - k.1) (j - k.2) μ ν := by
      unfold rnd
      rw [s _ _ _ μ hk.1 hk.2, s _ _ _ ν hk.1 hk.2, s _ _ _ _ (a1 μ).1 (a2 μ).1, s _ _ _ _ (a1 ν).1 (a2 ν).1, (a1 μ).2, (a2 μ).2, (a1 ν).2, (a2 ν).2]
    have hb : bit (p.1 + k.1, p.2 + k.2) σ x i j μ ν = bit p σ x (i - k.1) (j - k.2) μ ν := by
      have e : ((i, j) = (p.1 + k.1, p.2 + k.2)) ↔ ((i - k.1, j - k.2) = p) := by
        constructor <;> intro h <;> simp only [Prod.ext_iff] at h ⊢ <;> omega
      unfold bit
      simp only [e]
    have hf : fc (p.1 + k.1, p.2 + k.2) σ (shiftF k F) x i j μ ν = fc p σ F x (i - k.1) (j - k.2) μ ν := by unfold fc; rw [hr, hb]
    rw [hf]
    by_cases hin : i - k.1 < b ∧ j - k.2 < b ∧ tf (i - k.1) (j - k.2) (μ, ν)
    · have htf : tf i j (μ, ν) := ⟨fun h1 h2 => by have := hin.2.2.1 h1 h2; omega, fun h1 h2 => by have := hin.2.2.2 h1 h2; omega⟩
      rw [if_pos htf, if_pos ⟨hk.1, hin.1⟩, if_pos ⟨hk.2, hin.2.1⟩, if_pos hin.2.2]
    · obtain ⟨o1, o2, o3, o4⟩ := face_out hμν hin
      have h0 : fc p σ F x (i - k.1) (j - k.2) μ ν = 0 := by
        refine fc_rest hμν (hF _ _ _ _ o1) (hF _ _ _ _ o2) (hF _ _ _ _ o3) (hF _ _ _ _ o4) fun h2 h3 h4 => hin ?_
        subst h2 h3
        simp only [Prod.ext_iff] at h4
        exact ⟨by omega, by omega, by unfold tf; simp⟩
      rw [h0]; simp
  · obtain ⟨o1, o2, o3, o4⟩ := face_off (b := b) hμν hk
    have h0 : fc (p.1 + k.1, p.2 + k.2) σ (shiftF k F) x i j μ ν = 0 :=
      fc_rest hμν (shift_rest hF o1) (shift_rest hF o2) (shift_rest hF o3) (shift_rest hF o4) fun _ _ h4 => by
        simp only [Prod.ext_iff] at h4; exact hk ⟨by omega, by omega⟩
    rw [h0, ite_self]
    by_cases hA : k.1 ≤ i ∧ i - k.1 < b
    · rw [if_pos hA, if_neg fun hC => hk ⟨hA.1, hC.1⟩]
    · rw [if_neg hA]

/-- **A tile put into a larger one, with rest round it, keeps its action**, the clog carried along. -/
theorem act_shift {b b' : ℕ} {k : ℕ × ℕ} (hb1 : k.1 + b ≤ b') (hb2 : k.2 + b ≤ b') {p : ℕ × ℕ} (hp1 : p.1 < b) (hp2 : p.2 < b) (σ : ZMod 2)
    {F : Fld l} (hF : ∀ x i j μ, ¬inn b i j μ → F x i j μ = std (E0 l) (E1 l) x i j μ) :
    act b' (p.1 + k.1, p.2 + k.2) σ (shiftF k F) = act b p σ F := by
  unfold act
  refine sum_congr rfl fun x _ => ?_
  set S : ℕ → ℕ → ℝ := fun i0 j0 => ∑ q ∈ pl.filter (tf i0 j0), fc p σ F x i0 j0 q.1 q.2 with hS
  have key : ∀ i j : ℕ, ∑ q ∈ pl.filter (tf i j), fc (p.1 + k.1, p.2 + k.2) σ (shiftF k F) x i j q.1 q.2 =
      if k.1 ≤ i ∧ i - k.1 < b then (if k.2 ≤ j ∧ j - k.2 < b then S (i - k.1) (j - k.2) else 0) else 0 := by
    intro i j
    rw [sum_filter, hS]
    simp only [sum_filter]
    have e : (if k.1 ≤ i ∧ i - k.1 < b then (if k.2 ≤ j ∧ j - k.2 < b then ∑ q ∈ pl, (if tf (i - k.1) (j - k.2) q then fc p σ F x (i - k.1) (j - k.2) q.1 q.2 else 0) else 0) else 0)
        = ∑ q ∈ pl, (if k.1 ≤ i ∧ i - k.1 < b then (if k.2 ≤ j ∧ j - k.2 < b then (if tf (i - k.1) (j - k.2) q then fc p σ F x (i - k.1) (j - k.2) q.1 q.2 else 0) else 0) else 0) := by
      split_ifs <;> simp
    rw [e]
    exact sum_congr rfl fun q hq => face_shift hp1 hp2 σ hF x i j hq
  calc ∑ i ∈ range b', ∑ j ∈ range b', ∑ q ∈ pl.filter (tf i j), fc (p.1 + k.1, p.2 + k.2) σ (shiftF k F) x i j q.1 q.2
      = ∑ i ∈ range b', (if k.1 ≤ i ∧ i - k.1 < b then ∑ j ∈ range b', (if k.2 ≤ j ∧ j - k.2 < b then S (i - k.1) (j - k.2) else 0) else 0) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_congr rfl fun j _ => key i j]
        split_ifs <;> simp
    _ = ∑ i ∈ range b', (if k.1 ≤ i ∧ i - k.1 < b then ∑ j ∈ range b, S (i - k.1) j else 0) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_shift hb2 (S (i - k.1))]
    _ = ∑ i ∈ range b, ∑ j ∈ range b, S i j := sum_shift hb1 fun i => ∑ j ∈ range b, S i j

/-- The tile put at an offset is at rest off the larger inside. -/
theorem shift_restB {b b' : ℕ} {k : ℕ × ℕ} (hb1 : k.1 + b ≤ b') (hb2 : k.2 + b ≤ b') (V : Lk b l → G) :
    (fun a : Lk b' l => shiftF k (inside b V) a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2) ∈ restB b' l := by
  intro a _ ha
  refine shift_rest (fun x i j μ h => inside_out V h) fun h => ha ?_
  obtain ⟨h1, h2, h3⟩ := h
  unfold inn at h3
  show inn b' _ _ _
  unfold inn
  obtain ⟨h4, h5, h6, h7⟩ := h3
  exact ⟨by omega, by omega, fun hμ => by have := h6 hμ; omega, fun hμ => by have := h7 hμ; omega⟩

/-- **Moving the walls out never raises the price.** -/
theorem priceB_mono {b b' : ℕ} {k : ℕ × ℕ} (hb1 : k.1 + b ≤ b') (hb2 : k.2 + b ≤ b') {p : ℕ × ℕ} (hp1 : p.1 < b) (hp2 : p.2 < b) :
    priceB b' l (p.1 + k.1, p.2 + k.2) ≤ priceB b l p := by
  refine le_priceB fun V hV => ?_
  calc priceB b' l (p.1 + k.1, p.2 + k.2) ≤ sT b' l (p.1 + k.1, p.2 + k.2) 1 (fun a : Lk b' l => shiftF k (inside b V) a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2) :=
        priceB_le (shift_restB hb1 hb2 V)
    _ = act b' (p.1 + k.1, p.2 + k.2) 1 (shiftF k (inside b V)) := act_congr _ _ (emb_used _ fun _ _ => rfl)
    _ = act b p 1 (inside b V) := act_shift hb1 hb2 hp1 hp2 1 fun x i j μ h => inside_out V h
    _ = sT b l p 1 V := (sT_inside p 1 hV).symm

/-! ## The far price -/

/-- **The far price**: of a clog at rest on any tile, the walls anywhere. -/
def farPrice (l : ℕ) [NeZero l] : ℝ := sInf {a | ∃ b : ℕ, ∃ p : ℕ × ℕ, p.1 < b ∧ p.2 < b ∧ a = priceB b l p}

lemma far_bdd : BddBelow {a | ∃ b : ℕ, ∃ p : ℕ × ℕ, p.1 < b ∧ p.2 < b ∧ a = priceB b l p} :=
  ⟨0, by rintro _ ⟨b, p, -, -, rfl⟩; exact priceB_nonneg b p⟩

lemma spot_in : (spot l).1 < 5 * l ∧ (spot l).2 < 5 * l := by
  have := NeZero.pos l
  unfold spot
  constructor <;> dsimp only <;> omega

theorem farPrice_le_priceB {b : ℕ} {p : ℕ × ℕ} (h1 : p.1 < b) (h2 : p.2 < b) : farPrice l ≤ priceB b l p := csInf_le far_bdd ⟨b, p, h1, h2, rfl⟩

theorem farPrice_le_rest : farPrice l ≤ restPrice l := farPrice_le_priceB spot_in.1 spot_in.2

theorem farPrice_lt : farPrice l < 461 := farPrice_le_rest.trans_lt restPrice_lt

theorem farPrice_nonneg : 0 ≤ farPrice l :=
  le_csInf ⟨_, 5 * l, spot l, spot_in.1, spot_in.2, rfl⟩ (by rintro _ ⟨b, p, -, -, rfl⟩; exact priceB_nonneg b p)

/-- Round any place, moving every wall out one place never raises the price. -/
theorem recede_anti {b : ℕ} {p : ℕ × ℕ} (h1 : p.1 < b) (h2 : p.2 < b) : Antitone fun n : ℕ => priceB (b + 2 * n) l (p.1 + n, p.2 + n) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have := priceB_mono (l := l) (k := (1, 1)) (b := b + 2 * n) (b' := b + 2 * (n + 1)) (by dsimp only; omega) (by dsimp only; omega)
    (p := (p.1 + n, p.2 + n)) (by dsimp only; omega) (by dsimp only; omega)
  dsimp only at this
  rwa [show p.1 + n + 1 = p.1 + (n + 1) by ring, show p.2 + n + 1 = p.2 + (n + 1) by ring] at this

/-- **The walls recede**: round any place, as every wall moves out the price falls to the far price. -/
theorem recede_tendsto {b : ℕ} {p : ℕ × ℕ} (h1 : p.1 < b) (h2 : p.2 < b) :
    Tendsto (fun n : ℕ => priceB (b + 2 * n) l (p.1 + n, p.2 + n)) atTop (𝓝 (farPrice l)) := by
  have hB : BddBelow (Set.range fun n : ℕ => priceB (b + 2 * n) l (p.1 + n, p.2 + n)) := ⟨0, by rintro _ ⟨n, rfl⟩; exact priceB_nonneg _ _⟩
  convert tendsto_atTop_ciInf (recede_anti (l := l) h1 h2) hB using 2
  refine le_antisymm (le_ciInf fun n => farPrice_le_priceB (by dsimp only; omega) (by dsimp only; omega))
    (le_csInf ⟨_, 5 * l, spot l, spot_in.1, spot_in.2, rfl⟩ ?_)
  rintro _ ⟨b', p', h1', h2', rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = b' + p'.1 + p'.2 + p.1 + p.2 := ⟨_, rfl⟩
  have hm := priceB_mono (l := l) (b := b') (b' := b + 2 * n) (k := (p.1 + n - p'.1, p.2 + n - p'.2)) (by dsimp only; omega) (by dsimp only; omega) h1' h2'
  dsimp only at hm
  rw [show p'.1 + (p.1 + n - p'.1) = p.1 + n by omega, show p'.2 + (p.2 + n - p'.2) = p.2 + n by omega] at hm
  exact (ciInf_le hB n).trans hm

/-- From the tile of `RestClog.lean`: `restPrice l` falls to the far price as the walls move out round the clog. -/
theorem rest_recedes : Tendsto (fun n : ℕ => priceB (5 * l + 2 * n) l ((spot l).1 + n, (spot l).2 + n)) atTop (𝓝 (farPrice l)) ∧
    priceB (5 * l) l (spot l) = restPrice l :=
  ⟨recede_tendsto spot_in.1 spot_in.2, rfl⟩

end RH.ThickClog

end

#print axioms RH.ThickClog.act_shift
#print axioms RH.ThickClog.priceB_mono
#print axioms RH.ThickClog.recede_tendsto
#print axioms RH.ThickClog.farPrice_lt
