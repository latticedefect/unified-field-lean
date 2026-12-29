import Vendor.Whole.Dec29.FractalFabric.TilePays

/-!
# A block cut into tiles

The block has the sides `l, l, 5l·n, 5l·m`: `n × m` tiles of `5l` places each way, one unit of flux through the short sheet.

* `own`: a link inside a tile is seen by no other tile.
* `site_sum`: the sites of the block are those of the tiles.
* `split`: the action of the block is that of the walls and of the tiles.
* `low`: the block with no clog weighs at least `v` for each tile, up to a small price: there is a flat field, and a ball round it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ThickClog

open Real Finset MeasureTheory StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP YMIRBasin.ConcreteHaar RH.SharedLink RH.TwinObjects RH.ClogString RH.GlugRest RH.WeakCoupling

/-- The sides of the block. -/
def sides (l n m : ℕ) : Fin 4 → ℕ
  | 0 => l
  | 1 => l
  | 2 => 5 * l * n
  | 3 => 5 * l * m

variable {l n m : ℕ} [NeZero l] [NeZero n] [NeZero m]

instance : ∀ i, NeZero (sides l n m i) := fun i => by
  have hl := NeZero.ne l
  have hn := NeZero.ne n
  have hm := NeZero.ne m
  match i with
  | 0 => exact ⟨hl⟩
  | 1 => exact ⟨hl⟩
  | 2 => exact ⟨by show 5 * l * n ≠ 0; positivity⟩
  | 3 => exact ⟨by show 5 * l * m ≠ 0; positivity⟩

/-- A site from its places. -/
def mk (x : Sh l) (c : ZMod (5 * l * n)) (d : ZMod (5 * l * m)) : Site (sides l n m)
  | 0 => x.1
  | 1 => x.2
  | 2 => c
  | 3 => d

/-- The place `i` of the tile `u`. -/
def cell (b n u i : ℕ) : ZMod (b * n) := ((b * u + i : ℕ) : ZMod (b * n))

omit [NeZero l] [NeZero n] [NeZero m] in
lemma cell_succ (b n u i : ℕ) : cell b n u (i + 1) = cell b n u i + 1 := by unfold cell; push_cast; ring

omit [NeZero l] [NeZero n] [NeZero m] in
/-- A place is in one tile only, but for the walls. -/
lemma cell_inj {b n u u' i i' : ℕ} (hb : 0 < b) (hu : u < n) (hu' : u' < n) (hi : i ≤ b) (hi' : i' < b) (h : i < b ∨ 1 ≤ i') (e : cell b n u i = cell b n u' i') : u = u' ∧ i = i' := by
  unfold cell at e
  rw [ZMod.natCast_eq_natCast_iff] at e
  have k1 : b * u + b ≤ b * n := by calc b * u + b = b * (u + 1) := by ring
    _ ≤ b * n := Nat.mul_le_mul_left b hu
  have k2 : b * u' + b ≤ b * n := by calc b * u' + b = b * (u' + 1) := by ring
    _ ≤ b * n := Nat.mul_le_mul_left b hu'
  have l2 : b * u' + i' < b * n := by omega
  have key : b * u + i = b * u' + i' := by
    rcases lt_or_eq_of_le (show b * u + i ≤ b * n by omega) with l1 | l1
    · exact Nat.ModEq.eq_of_lt_of_lt e l1 l2
    · exfalso
      rw [l1] at e
      have : (b * u' + i') % (b * n) = 0 := by
        have := e.symm; unfold Nat.ModEq at this; rwa [Nat.mod_self] at this
      rw [Nat.mod_eq_of_lt l2] at this
      omega
  have d2 : (b * u' + i') / b = u' := by rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hi', add_zero]
  rcases lt_or_eq_of_le hi with h1 | h1
  · have d1 : (b * u + i) / b = u := by rw [Nat.mul_add_div hb, Nat.div_eq_of_lt h1, add_zero]
    have : u = u' := by rw [← d1, ← d2, key]
    subst this; exact ⟨rfl, by omega⟩
  · exfalso
    have d1 : (b * u + i) / b = u + 1 := by rw [Nat.mul_add_div hb, h1, Nat.div_self hb]
    have h3 : u + 1 = u' := by rw [← d1, ← d2, key]
    subst h3
    have : b * (u + 1) = b * u + b := by ring
    omega

/-- The links of the block. -/
abbrev Ln (l n m : ℕ) : Type := Site (sides l n m) × Fin 4

/-- The tiles. -/
abbrev Ti (n m : ℕ) : Type := Fin n × Fin m

/-- What a tile sees of the block. -/
def pull (q : Ti n m) (a : Lk (5 * l) l) : Ln l n m := (mk a.1.1 (cell (5 * l) n q.1 a.1.2.1) (cell (5 * l) m q.2 a.1.2.2.1), a.1.2.2.2)

omit [NeZero n] [NeZero m] in
lemma mk_inj {x x' : Sh l} {c c' : ZMod (5 * l * n)} {d d' : ZMod (5 * l * m)} (h : mk x c d = mk x' c' d') : x = x' ∧ c = c' ∧ d = d' := by
  have h0 : x.1 = x'.1 := congrFun h 0
  have h1 : x.2 = x'.2 := congrFun h 1
  have h2 : c = c' := congrFun h 2
  have h3 : d = d' := congrFun h 3
  exact ⟨Prod.ext h0 h1, h2, h3⟩

/-- **An inside is seen by its own tile only.** -/
theorem own : Own (isIn (b := 5 * l) (l := l)) (pull (l := l) (n := n) (m := m)) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ ⟨⟨x, ⟨i, hi⟩, ⟨j, hj⟩, μ⟩, h2, h3⟩ ⟨⟨x', ⟨i', hi'⟩, ⟨j', hj'⟩, μ'⟩, h2', h3'⟩ hin e
  have hb : 0 < 5 * l := by have := NeZero.pos l; omega
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨ex, ec, ed⟩ := mk_inj e1
  simp only at ex ec ed e2 h2 h3 h2' h3'
  subst ex; subst e2
  obtain ⟨k1, k2, k3, k4⟩ := hin
  simp only at k1 k2 k3 k4
  have a1 := cell_inj hb u.2 u'.2 (by omega) k1 (by
    by_cases h : μ = 2
    · exact Or.inl (h2 h)
    · exact Or.inr (k3 h)) ec
  have a2 := cell_inj hb v.2 v'.2 (by omega) k2 (by
    by_cases h : μ = 3
    · exact Or.inl (h3 h)
    · exact Or.inr (k4 h)) ed
  obtain ⟨b1, b2⟩ := a1
  obtain ⟨b3, b4⟩ := a2
  subst b2; subst b4
  exact ⟨Prod.ext (Fin.ext b1) (Fin.ext b3), rfl⟩

/-! ## The sum over the sites -/

omit [NeZero l] [NeZero n] [NeZero m] in
lemma range_mul (b n : ℕ) (g : ℕ → ℝ) : ∑ t ∈ range (b * n), g t = ∑ u ∈ range n, ∑ i ∈ range b, g (b * u + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

omit [NeZero l] [NeZero m] in
lemma long_sum (b : ℕ) [NeZero b] (f : ZMod (b * n) → ℝ) : ∑ z, f z = ∑ u : Fin n, ∑ i ∈ range b, f (cell b n u i) := by
  have : NeZero (b * n) := ⟨mul_ne_zero (NeZero.ne b) (NeZero.ne n)⟩
  rw [← RH.Clog.sum_circle f 0, range_mul b n fun t => f (0 + (t : ZMod (b * n))), ← Fin.sum_univ_eq_sum_range fun u => ∑ i ∈ range b, f (0 + ((b * u + i : ℕ) : ZMod (b * n)))]
  exact sum_congr rfl fun u _ => sum_congr rfl fun i _ => by rw [zero_add]; rfl

/-- The sites are quadruples. -/
def siteEquiv : (Sh l × ZMod (5 * l * n) × ZMod (5 * l * m)) ≃ Site (sides l n m) where
  toFun p := mk p.1 p.2.1 p.2.2
  invFun x := ((x 0, x 1), x 2, x 3)
  left_inv p := rfl
  right_inv x := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl

/-- **The sites of the block are those of the tiles.** -/
theorem site_sum (f : Site (sides l n m) → ℝ) : ∑ x, f x = ∑ q : Ti n m, ∑ x : Sh l, ∑ i ∈ range (5 * l), ∑ j ∈ range (5 * l), f (mk x (cell (5 * l) n q.1 i) (cell (5 * l) m q.2 j)) := by
  have hb : NeZero (5 * l) := ⟨by have := NeZero.ne l; positivity⟩
  have n2 : NeZero (5 * l * n) := ⟨mul_ne_zero hb.ne (NeZero.ne n)⟩
  have n3 : NeZero (5 * l * m) := ⟨mul_ne_zero hb.ne (NeZero.ne m)⟩
  rw [← Equiv.sum_comp (siteEquiv (l := l) (n := n) (m := m)) f, Fintype.sum_prod_type]
  have e : ∀ x : Sh l, ∑ p : ZMod (5 * l * n) × ZMod (5 * l * m), f (siteEquiv (x, p)) = ∑ u : Fin n, ∑ v : Fin m, ∑ i ∈ range (5 * l), ∑ j ∈ range (5 * l), f (mk x (cell (5 * l) n u i) (cell (5 * l) m v j)) := fun x => by
    rw [Fintype.sum_prod_type]
    show ∑ c, ∑ d, f (mk x c d) = _
    rw [long_sum (5 * l) fun c => ∑ d, f (mk x c d)]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_congr rfl fun i _ => long_sum (5 * l) fun d => f (mk x (cell (5 * l) n u i) d), sum_comm]
  simp only [e]
  rw [sum_comm, Fintype.sum_prod_type]
  exact sum_congr rfl fun u _ => sum_comm

/-! ## The action, cut -/

/-- The signs of one unit of flux through the short sheet. -/
def unit1 (x : Site (sides l n m)) (μ ν : Fin 4) : ZMod 2 := if μ = 0 ∧ ν = 1 ∧ x 0 = 0 ∧ x 1 = 0 then 1 else 0

/-- The field as the tile `q` sees it. -/
def loc (U : Ln l n m → G) (q : Ti n m) : Fld l := fun x i j μ => U (mk x (cell (5 * l) n q.1 i) (cell (5 * l) m q.2 j), μ)

omit [NeZero n] [NeZero m] in
lemma mk_go (q : Ti n m) (x : Sh l) (i j : ℕ) (μ : Fin 4) : go (mk x (cell (5 * l) n q.1 i) (cell (5 * l) m q.2 j)) μ = mk (n := n) (m := m) (sx μ x) (cell (5 * l) n q.1 (si μ i)) (cell (5 * l) m q.2 (sj μ j)) := by
  funext k
  unfold go sx si sj
  rcases four μ with rfl | rfl | rfl | rfl <;> match k with
    | 0 => simp [mk] <;> first | rfl | exact add_zero _
    | 1 => simp [mk] <;> first | rfl | exact add_zero _
    | 2 => simp [mk, cell_succ] <;> first | rfl | exact add_zero _
    | 3 => simp [mk, cell_succ] <;> first | rfl | exact add_zero _

omit [NeZero n] [NeZero m] in
lemma turn_loc (U : Ln l n m → G) (q : Ti n m) (x : Sh l) (i j : ℕ) (μ ν : Fin 4) : ClogString.turn (fun y μ => U (y, μ)) (mk x (cell (5 * l) n q.1 i) (cell (5 * l) m q.2 j)) μ ν = rnd (loc U q) x i j μ ν := by
  unfold ClogString.turn rnd loc
  rw [mk_go, mk_go]

/-- The action of the walls. -/
def wall (U : Ln l n m → G) : ℝ := ∑ q : Ti n m, ∑ x : Sh l, ∑ i ∈ range (5 * l), ∑ j ∈ range (5 * l), ∑ r ∈ pl.filter (fun r => ¬tf i j r), fc (spot l) 0 (loc U q) x i j r.1 r.2

lemma act_emb (U : Ln l n m → G) (q : Ti n m) (σ : ZMod 2) : sT (5 * l) l (spot l) σ (U ∘ pull q) = act (5 * l) (spot l) σ (loc U q) :=
  act_congr _ _ (emb_used _ fun _ _ => rfl)

/-- The insides are not in the walls. -/
lemma wall_redo (q : Ti n m) (U : Ln l n m → G) (c : Inn (isIn (b := 5 * l) (l := l)) → G) : wall (redoAt isIn pull q U c) = wall U := by
  refine sum_congr rfl fun q' _ => sum_congr rfl fun x _ => sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun r hr => ?_
  have hi := mem_range.1 hi
  have hj := mem_range.1 hj
  obtain ⟨μ, ν⟩ := r
  obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
  have hμν : μ < ν := (mem_filter.1 hr1).2
  have k : ∀ (y : Sh l) (i j : ℕ) (μ : Fin 4), (i ≤ 5 * l ∧ j ≤ 5 * l ∧ (μ = 2 → i < 5 * l) ∧ (μ = 3 → j < 5 * l)) → ¬inn (5 * l) i j μ → loc (redoAt isIn pull q U c) q' y i j μ = loc U q' y i j μ := fun y i j μ hv hn => by
    let a : Lk (5 * l) l := ⟨(y, ⟨i, by omega⟩, ⟨j, by omega⟩, μ), hv.2.2.1, hv.2.2.2⟩
    show redoAt isIn pull q U c (pull q' a) = U (pull q' a)
    unfold redoAt
    exact RH.WeakCoupling.ovr_out _ _ fun (d : Inn isIn) hd => hn (by
      have := (own (l := l) (n := n) (m := m) q' q a d.1 d.2 hd.symm).2
      have h2 : isIn a := by rw [this]; exact d.2
      exact h2)
  have key : rnd (loc (redoAt isIn pull q U c) q') x i j μ ν = rnd (loc U q') x i j μ ν := by
    unfold tf at hr2
    simp only at hr2
    have u : (∀ i' j' μ', ((i', j', μ') = (i, j, μ) ∨ (i', j', μ') = (si μ i, sj μ j, ν) ∨ (i', j', μ') = (si ν i, sj ν j, μ) ∨ (i', j', μ') = (i, j, ν)) →
        (i' ≤ 5 * l ∧ j' ≤ 5 * l ∧ (μ' = 2 → i' < 5 * l) ∧ (μ' = 3 → j' < 5 * l)) ∧ ¬inn (5 * l) i' j' μ') := by
      intro i' j' μ' hh
      unfold inn
      have c1 := four μ
      have c2 := four ν
      rcases c1 with rfl | rfl | rfl | rfl <;> rcases c2 with rfl | rfl | rfl | rfl <;> simp [si, sj] at hμν hr2 hh ⊢ <;>
        rcases hh with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp <;> omega
    unfold rnd
    rw [k _ _ _ _ (u _ _ _ (Or.inl rfl)).1 (u _ _ _ (Or.inl rfl)).2, k _ _ _ _ (u _ _ _ (Or.inr (Or.inl rfl))).1 (u _ _ _ (Or.inr (Or.inl rfl))).2,
      k _ _ _ _ (u _ _ _ (Or.inr (Or.inr (Or.inl rfl)))).1 (u _ _ _ (Or.inr (Or.inr (Or.inl rfl)))).2, k _ _ _ _ (u _ _ _ (Or.inr (Or.inr (Or.inr rfl)))).1 (u _ _ _ (Or.inr (Or.inr (Or.inr rfl)))).2]
  unfold fc
  rw [key]

/-- Clogs only at the spots of the tiles. -/
def ext (s : Ti n m → ZMod 2) : Place (sides l n m) → ZMod 2 := ∑ q, s q • (at' (cell (5 * l) n q.1 (spot l).1, cell (5 * l) m q.2 (spot l).2) : Place (sides l n m) → ZMod 2)

lemma ext_at (s : Ti n m → ZMod 2) (q : Ti n m) {i j : ℕ} (hi : i < 5 * l) (hj : j < 5 * l) :
    ext (l := l) s (cell (5 * l) n q.1 i, cell (5 * l) m q.2 j) = if (i, j) = spot l then s q else 0 := by
  have hl := NeZero.pos l
  have hb : 0 < 5 * l := by omega
  have s1 : (spot l).1 < 5 * l := by unfold spot; simp; omega
  have s2 : (spot l).2 < 5 * l := by unfold spot; simp; omega
  unfold ext
  rw [Finset.sum_apply]
  have e : ∀ q' : Ti n m, (s q' • (at' (cell (5 * l) n q'.1 (spot l).1, cell (5 * l) m q'.2 (spot l).2) : Place (sides l n m) → ZMod 2)) (cell (5 * l) n q.1 i, cell (5 * l) m q.2 j) = if q' = q ∧ (i, j) = spot l then s q' else 0 := fun q' => by
    have iff1 : ((cell (5 * l) n q.1 i, cell (5 * l) m q.2 j) = ((cell (5 * l) n q'.1 (spot l).1, cell (5 * l) m q'.2 (spot l).2) : Place (sides l n m))) ↔ (q' = q ∧ (i, j) = spot l) := by
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have a := cell_inj hb q.1.2 q'.1.2 hi.le s1 (Or.inl hi) h1
        have c := cell_inj hb q.2.2 q'.2.2 hj.le s2 (Or.inl hj) h2
        exact ⟨Prod.ext (Fin.ext a.1.symm) (Fin.ext c.1.symm), Prod.ext a.2 c.2⟩
      · rintro ⟨rfl, h⟩
        rw [← h]; rfl
    have val : (at' (cell (5 * l) n q'.1 (spot l).1, cell (5 * l) m q'.2 (spot l).2) : Place (sides l n m) → ZMod 2) (cell (5 * l) n q.1 i, cell (5 * l) m q.2 j) = if q' = q ∧ (i, j) = spot l then 1 else 0 := by
      unfold at'
      by_cases hh : q' = q ∧ (i, j) = spot l
      · rw [if_pos hh]
        have h := iff1.2 hh
        exact (congrArg _ h).trans (Pi.single_eq_same _ _)
      · rw [if_neg hh]; exact Pi.single_eq_of_ne (fun h => hh (iff1.1 h)) _
    rw [Pi.smul_apply, val]
    by_cases hh : q' = q ∧ (i, j) = spot l
    · rw [if_pos hh, if_pos hh]; simp
    · rw [if_neg hh, if_neg hh]; simp
  rw [sum_congr rfl fun q' _ => e q']
  by_cases h : (i, j) = spot l
  · simp [h]
  · simp [h]

/-- **The action of the block is that of its walls and its tiles.** -/
theorem split (U : Ln l n m → G) (s : Ti n m → ZMod 2) :
    rest unit1 (fun y μ => U (y, μ)) + ∑ p, sg (ext (l := l) s p) * pile unit1 (fun y μ => U (y, μ)) p = 6 * Fintype.card (Site (sides l n m)) - (wall U + ∑ q, sT (5 * l) l (spot l) (s q) (U ∘ pull q)) := by
  rw [total unit1 (ext s)]
  have one : ∀ x : Site (sides l n m), ∑ r ∈ pl, (1 : ℝ) = 6 := fun x => by rw [sum_const, show pl.card = 6 by decide]; norm_num
  have e1 : ∑ x : Site (sides l n m), ∑ r ∈ univ.filter (fun r : Fin 4 × Fin 4 => r.1 < r.2), sg (unit1 x r.1 r.2 + if r = (2, 3) then ext s (under x) else 0) * c0 (ClogString.turn (fun y μ => U (y, μ)) x r.1 r.2) =
      6 * Fintype.card (Site (sides l n m)) - ∑ x : Site (sides l n m), ∑ r ∈ pl, (1 - sg (unit1 x r.1 r.2 + if r = (2, 3) then ext s (under x) else 0) * c0 (ClogString.turn (fun y μ => U (y, μ)) x r.1 r.2)) := by
    simp only [sum_sub_distrib]
    rw [sum_congr rfl fun x _ => one x, sum_const, card_univ, nsmul_eq_mul]
    unfold pl; ring
  rw [e1]
  congr 1
  rw [site_sum]
  unfold wall
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [act_emb]
  unfold act
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hi := mem_range.1 hi
  have hj := mem_range.1 hj
  have face : ∀ r ∈ pl, 1 - sg (unit1 (mk (n := n) (m := m) x (cell (5 * l) n q.1 i) (cell (5 * l) m q.2 j)) r.1 r.2 + if r = (2, 3) then ext s (under (mk x (cell (5 * l) n q.1 i) (cell (5 * l) m q.2 j))) else 0) *
      c0 (ClogString.turn (fun y μ => U (y, μ)) (mk x (cell (5 * l) n q.1 i) (cell (5 * l) m q.2 j)) r.1 r.2) = fc (spot l) (s q) (loc U q) x i j r.1 r.2 := fun r hr => by
    have hr := (mem_filter.1 hr).2
    rw [turn_loc]
    unfold fc
    congr 3
    have h23 : ext (l := l) s (under (mk (n := n) (m := m) x (cell (5 * l) n q.1 i) (cell (5 * l) m q.2 j))) = if (i, j) = spot l then s q else 0 := ext_at s q hi hj
    rw [h23]
    have h01 : unit1 (mk (n := n) (m := m) x (cell (5 * l) n q.1 i) (cell (5 * l) m q.2 j)) r.1 r.2 = if r.1 = 0 ∧ r.2 = 1 then (if x = (0, 0) then 1 else 0) else 0 := by
      unfold unit1
      have : (x = (0, 0)) ↔ (x.1 = 0 ∧ x.2 = 0) := Prod.ext_iff
      by_cases h : r.1 = 0 ∧ r.2 = 1
      · rw [if_pos h]
        simp only [h.1, h.2, true_and, this]; rfl
      · rw [if_neg h, if_neg fun hh => h ⟨hh.1, hh.2.1⟩]
    rw [h01]
    unfold bit
    obtain ⟨μ, ν⟩ := r
    simp only [Prod.mk.injEq]
    by_cases h : μ = 0 ∧ ν = 1
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp [h]
  rw [sum_congr rfl face, ← sum_filter_add_sum_filter_not pl (tf i j), add_comm]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  have h2 := (mem_filter.1 hr).2
  have hne : ¬(r.1 = 2 ∧ r.2 = 3) := fun h => h2 (by unfold tf; rw [h.1, h.2]; simp)
  unfold fc bit
  simp [hne]

end RH.ThickClog

end

#print axioms RH.ThickClog.own
#print axioms RH.ThickClog.site_sum
#print axioms RH.ThickClog.wall_redo
#print axioms RH.ThickClog.split
