import Vendor.Whole.Dec23.CubeGlue.LatticeCode

/-!
# The toric code: the code of the edges of the 2D lattice torus

A word gives an element of a ring `R` to each edge of the periodic lattice `(ℤ/L)²`. The rule at a site: what the word
sends out of the site along its two edges, less what comes in, is zero. `edgeCode R L` is the code of the words that obey
the rule at every site. Over `ℤ/2` these are the `Z` operators that commute with every vertex check `A_v` of Kitaev's toric
code, and the boundaries of the faces are the face checks `B_f` (H. Zhou, *Toric and Surface Codes in Space and Time*,
MIT 6.S980 Lecture 5, 2026-09-24, section 2). Everything here is for every commutative ring `R` and every `L ≥ 1`.

* `bdy₁`, `bdy₂`, `bdy₁_bdy₂`: the rule at the sites, the boundary of a word on the faces, and "a boundary obeys the rule".
  `faces R L` is the code of the boundaries, `faces_le : faces R L ≤ edgeCode R L`.
* `windAt μ a`: the total of a word through the edges along `μ` at the place `a`; `wind μ` is the one at `0`.
  **`windAt_eq_wind`**: on the code the total is the same through every place.
* `loopWord R μ`: the loop along `μ` through the origin. `loopWord_mem`, `wind_loop`: it is a codeword, with one unit of
  winding along its own direction and none along the other.
* **`codeword_decomp`**: every codeword is a boundary of faces plus its two windings times the two loops.
  `mem_faces_iff`, `loops_free`, `edgeCode_eq`.
* **`homology`**: the code modulo the faces is `R²`, by the two windings: two encoded letters.
* **`le_weight`**: a codeword that is not a boundary of faces has at least `L` nonzero edges; `loopWord_weight`: a loop
  has exactly `L`. With `card_edge : 2 * L ^ 2` edges these are the parameters `[[2L², 2, L]]` on this side
  (`edgeCode_parameters`); the other side, the `X` operators, is `Vendor.Whole.Dec25.ToricCode.EdgeDual`.

Why it is here: `RH.CubeGlue.faceCode` is the same code one dimension up (words on the faces of `(ℤ/L)⁴`, the rule at the
links, the cubes, six wrapped planes), and `Vendor.Whole.Dec25.ToricCode.TensorSquare` shows it is the tensor square of this
one. The proofs follow that file: `prim` is its `later` on one circle, and `RH.CubeGlue.val_sub_one`, `val_neg_one` are
used by name.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open RH.CubeGlue (val_sub_one val_neg_one)

variable {R : Type} [CommRing R] {L : ℕ}

/-! ## Words, the rule at a site, and the boundaries of faces -/

/-- A site of the periodic lattice `(ℤ/L)²`. -/
abbrev Site (L : ℕ) : Type := ZMod L × ZMod L

/-- An edge: the site it leaves and its direction, `0` along the first coordinate and `1` along the second. -/
abbrev Edge (L : ℕ) : Type := Site L × Fin 2

/-- The coordinate of a site along the direction `μ`. -/
def along (μ : Fin 2) (x : Site L) : ZMod L := if μ = 0 then x.1 else x.2

/-- The coordinate of a site across the direction `μ`. -/
def across (μ : Fin 2) (x : Site L) : ZMod L := if μ = 0 then x.2 else x.1

@[simp] theorem along_zero (x : Site L) : along 0 x = x.1 := by simp [along]
@[simp] theorem along_one (x : Site L) : along 1 x = x.2 := by simp [along]
@[simp] theorem across_zero (x : Site L) : across 0 x = x.2 := by simp [across]
@[simp] theorem across_one (x : Site L) : across 1 x = x.1 := by simp [across]

/-- The rule at a site: what the word sends out along the two edges that leave the site, less what comes in along the
two edges that end there. -/
def bdy₁ : (Edge L → R) →ₗ[R] (Site L → R) where
  toFun c x := (c (x, 0) - c ((x.1 - 1, x.2), 0)) + (c (x, 1) - c ((x.1, x.2 - 1), 1))
  map_add' c d := by funext x; simp only [Pi.add_apply]; ring
  map_smul' a c := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem bdy₁_apply (c : Edge L → R) (a b : ZMod L) :
    bdy₁ c (a, b) = (c ((a, b), 0) - c ((a - 1, b), 0)) + (c ((a, b), 1) - c ((a, b - 1), 1)) := rfl

/-- The boundary of a word on the faces, the face at `x` being the square with corners `x` and `x + (1, 1)`: an edge
along `0` is on the face above it and the face below it, an edge along `1` on the face to its left and the one to its right. -/
def bdy₂ : (Site L → R) →ₗ[R] (Edge L → R) where
  toFun f e := if e.2 = 0 then f e.1 - f (e.1.1, e.1.2 - 1) else f (e.1.1 - 1, e.1.2) - f e.1
  map_add' f g := by funext e; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' a f := by funext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem bdy₂_zero (f : Site L → R) (a b : ZMod L) : bdy₂ f ((a, b), 0) = f (a, b) - f (a, b - 1) := by
  simp [bdy₂]

theorem bdy₂_one (f : Site L → R) (a b : ZMod L) : bdy₂ f ((a, b), 1) = f (a - 1, b) - f (a, b) := by
  simp [bdy₂]

/-- **A boundary of faces obeys the rule at every site.** -/
theorem bdy₁_bdy₂ (f : Site L → R) : bdy₁ (bdy₂ f) = 0 := by
  funext ⟨a, b⟩
  rw [bdy₁_apply, bdy₂_zero, bdy₂_zero, bdy₂_one, bdy₂_one]
  simp only [Pi.zero_apply]; ring

/-- **The code of the edges**: the words that obey the rule at every site. -/
def edgeCode (R : Type) [CommRing R] (L : ℕ) : Submodule R (Edge L → R) := LinearMap.ker bdy₁

/-- The words that are boundaries of faces. -/
def faces (R : Type) [CommRing R] (L : ℕ) : Submodule R (Edge L → R) := LinearMap.range bdy₂

theorem faces_le : faces R L ≤ edgeCode R L := by
  rintro _ ⟨f, rfl⟩; exact bdy₁_bdy₂ f

variable [NeZero L]

/-! ## One circle: a function with no step is constant, and the sum up to a place -/

/-- A function on the circle that does not change from one place to the next is constant. -/
theorem const_of_step {α : Type} {f : ZMod L → α} (h : ∀ a, f a = f (a - 1)) (a : ZMod L) : f a = f 0 := by
  have key : ∀ n : ℕ, f (n : ZMod L) = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [h, Nat.cast_succ, add_sub_cancel_right, ih]
  have := key a.val
  rwa [ZMod.natCast_zmod_val] at this

/-- The sum of `g` over the places up to `a`. -/
def prim (g : ZMod L → R) (a : ZMod L) : R := ∑ k : ZMod L, if k.val ≤ a.val then g k else 0

/-- One step changes the sum by one term, except at the origin, where the whole circle comes off. -/
theorem prim_step (g : ZMod L → R) (a : ZMod L) :
    prim g a - prim g (a - 1) = g a - if a = 0 then ∑ k, g k else 0 := by
  have ha : g a = ∑ k : ZMod L, if k = a then g k else 0 := by simp
  unfold prim
  by_cases h : a = 0
  · subst h
    have h1 : ∀ k : ZMod L, k.val ≤ (0 - 1 : ZMod L).val := fun k => by
      rw [zero_sub]; have := val_neg_one (L := L); have := ZMod.val_lt k; omega
    simp only [h1, if_true]
    congr 1
    rw [ha]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : k.val ≤ (0 : ZMod L).val ↔ k = 0 := by rw [ZMod.val_zero, Nat.le_zero, ZMod.val_eq_zero]
    simp only [this]
  · rw [if_neg h, sub_zero, ha, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := val_sub_one h
    by_cases hk : k = a
    · rw [hk, if_pos le_rfl, if_neg (by omega), if_pos rfl, sub_zero]
    · have h2 : k.val ≠ a.val := fun e => hk (ZMod.val_injective L e)
      by_cases h3 : k.val ≤ a.val
      · rw [if_pos h3, if_pos (by omega), if_neg hk, sub_self]
      · rw [if_neg h3, if_neg (by omega), if_neg hk, sub_self]

/-! ## The winding of a word -/

/-- The total of a word through the edges along `μ` that leave the sites at the place `a` of the direction `μ`. -/
def windAt (μ : Fin 2) (a : ZMod L) : (Edge L → R) →ₗ[R] R :=
  ∑ x : Site L, (if along μ x = a then (1 : R) else 0) • LinearMap.proj (x, μ)

theorem windAt_apply (μ : Fin 2) (a : ZMod L) (c : Edge L → R) :
    windAt μ a c = ∑ x : Site L, if along μ x = a then c (x, μ) else 0 := by
  simp only [windAt, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, ite_mul, one_mul,
    zero_mul]

/-- **The winding** of a word along `μ`: its total through the edges along `μ` at the origin of `μ`. -/
def wind (μ : Fin 2) : (Edge L → R) →ₗ[R] R := windAt μ 0

theorem windAt_zero_dir (a : ZMod L) (c : Edge L → R) : windAt 0 a c = ∑ b, c ((a, b), 0) := by
  rw [windAt_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro x _ hx; simp [hx]
  · simp

theorem windAt_one_dir (b : ZMod L) (c : Edge L → R) : windAt 1 b c = ∑ a, c ((a, b), 1) := by
  rw [windAt_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

/-- On the code the total through one place is the total through the place before: the rule, summed over a line of sites. -/
theorem windAt_step {c : Edge L → R} (hc : c ∈ edgeCode R L) (μ : Fin 2) (a : ZMod L) :
    windAt μ a c = windAt μ (a - 1) c := by
  have h0 : bdy₁ c = 0 := hc
  fin_cases μ
  · have h : ∑ b : ZMod L, ((c ((a, b), 0) - c ((a - 1, b), 0)) + (c ((a, b), 1) - c ((a, b - 1), 1))) = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [← bdy₁_apply, h0]; rfl
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h
    have hs := Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun b => c ((a, b), 1)
    simp only [Equiv.subRight_apply] at hs
    show windAt 0 a c = windAt 0 (a - 1) c
    rw [windAt_zero_dir, windAt_zero_dir]
    linear_combination h + hs
  · have h : ∑ b : ZMod L, ((c ((b, a), 0) - c ((b - 1, a), 0)) + (c ((b, a), 1) - c ((b, a - 1), 1))) = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [← bdy₁_apply, h0]; rfl
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h
    have hs := Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun b => c ((b, a), 0)
    simp only [Equiv.subRight_apply] at hs
    show windAt 1 a c = windAt 1 (a - 1) c
    rw [windAt_one_dir, windAt_one_dir]
    linear_combination h + hs

/-- **On the code the winding is the same through every place.** -/
theorem windAt_eq_wind {c : Edge L → R} (hc : c ∈ edgeCode R L) (μ : Fin 2) (a : ZMod L) : windAt μ a c = wind μ c :=
  const_of_step (f := fun a => windAt μ a c) (fun a => windAt_step hc μ a) a

/-- A boundary of faces has no winding, through any place. -/
theorem windAt_bdy₂ (μ : Fin 2) (a : ZMod L) (f : Site L → R) : windAt μ a (bdy₂ f) = 0 := by
  fin_cases μ
  · show windAt 0 a (bdy₂ f) = 0
    rw [windAt_zero_dir]
    simp only [bdy₂_zero, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact (Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun b => f (a, b)).symm
  · show windAt 1 a (bdy₂ f) = 0
    rw [windAt_one_dir]
    simp only [bdy₂_one, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun a' => f (a', a)

theorem wind_faces {c : Edge L → R} (hc : c ∈ faces R L) (μ : Fin 2) : wind μ c = 0 := by
  obtain ⟨f, rfl⟩ := hc; exact windAt_bdy₂ μ 0 f

/-- **A codeword with no winding is a boundary of faces.** The word on the faces is built in two steps: the sum of the
edges along `0` up each line, which leaves a word on the edges along `1` that is constant up each line; then the sum of
that word along the origin line. -/
theorem mem_faces_of_wind_zero {c : Edge L → R} (hc : c ∈ edgeCode R L) (h0 : wind 0 c = 0) (h1 : wind 1 c = 0) :
    c ∈ faces R L := by
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Site L → R, ∀ a b, f₀ (a, b) = prim (fun k => c ((a, k), 0)) b :=
    ⟨fun x => prim (fun k => c ((x.1, k), 0)) x.2, fun _ _ => rfl⟩
  have e0 : ∀ a b, bdy₂ f₀ ((a, b), 0) = c ((a, b), 0) := fun a b => by
    rw [bdy₂_zero, hf₀, hf₀, prim_step, ← windAt_zero_dir, windAt_eq_wind hc, h0]; simp
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Edge L → R, c₁ = c - bdy₂ f₀ := ⟨_, rfl⟩
  have m1 : c₁ ∈ edgeCode R L := hc₁ ▸ Submodule.sub_mem _ hc (faces_le ⟨f₀, rfl⟩)
  have z0 : ∀ a b, c₁ ((a, b), 0) = 0 := fun a b => by rw [hc₁, Pi.sub_apply, e0, sub_self]
  have hstep : ∀ a b, c₁ ((a, b), 1) = c₁ ((a, b - 1), 1) := fun a b => by
    have h := congrFun (show bdy₁ c₁ = 0 from m1) (a, b)
    rw [bdy₁_apply, z0, z0] at h
    simpa [sub_eq_zero] using h
  have hconst : ∀ a b, c₁ ((a, b), 1) = c₁ ((a, 0), 1) := fun a b =>
    const_of_step (f := fun b => c₁ ((a, b), 1)) (hstep a) b
  have hsum : ∑ a, c₁ ((a, 0), 1) = 0 := by
    rw [← windAt_one_dir, hc₁, map_sub, windAt_bdy₂, sub_zero]; exact h1
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : Site L → R, ∀ a b, f₁ (a, b) = -prim (fun k => c₁ ((k, 0), 1)) a :=
    ⟨fun x => -prim (fun k => c₁ ((k, 0), 1)) x.1, fun _ _ => rfl⟩
  have e1 : c₁ = bdy₂ f₁ := by
    funext ⟨⟨a, b⟩, μ⟩
    fin_cases μ
    · show c₁ ((a, b), 0) = bdy₂ f₁ ((a, b), 0)
      rw [z0, bdy₂_zero, hf₁, hf₁, sub_self]
    · show c₁ ((a, b), 1) = bdy₂ f₁ ((a, b), 1)
      rw [bdy₂_one, hconst, hf₁, hf₁]
      have := prim_step (fun k => c₁ ((k, 0), 1)) a
      rw [hsum] at this
      simp only [ite_self, sub_zero] at this
      linear_combination (-1 : R) * this
  have e : c = bdy₂ (f₀ + f₁) := by rw [map_add, ← e1, hc₁]; abel
  rw [e]; exact LinearMap.mem_range_self _ _

/-- A codeword is a boundary of faces exactly when its two windings vanish. -/
theorem mem_faces_iff {c : Edge L → R} (hc : c ∈ edgeCode R L) : c ∈ faces R L ↔ ∀ μ, wind μ c = 0 :=
  ⟨fun h μ => wind_faces h μ, fun h => mem_faces_of_wind_zero hc (h 0) (h 1)⟩

/-! ## The two loops -/

/-- The loop along `μ` through the origin: the edges along `μ` that leave the sites of the origin line of `μ`. -/
def loopWord (R : Type) [CommRing R] (μ : Fin 2) : Edge L → R := fun e =>
  if e.2 = μ ∧ across μ e.1 = 0 then 1 else 0

omit [NeZero L] in
/-- **A loop that winds round the lattice is a codeword.** -/
theorem loopWord_mem (μ : Fin 2) : loopWord R μ ∈ edgeCode R L := by
  show bdy₁ (loopWord R μ) = 0
  funext ⟨a, b⟩
  rw [bdy₁_apply]
  fin_cases μ <;> simp [loopWord]

/-- A loop crosses each place of its own direction once, and no place of the other direction. -/
theorem windAt_loop (μ ν : Fin 2) (a : ZMod L) :
    windAt μ a (loopWord R ν : Edge L → R) = if μ = ν then 1 else 0 := by
  fin_cases μ <;> fin_cases ν
  · show windAt 0 a (loopWord R 0 : Edge L → R) = _
    rw [windAt_zero_dir]; simp [loopWord]
  · show windAt 0 a (loopWord R 1 : Edge L → R) = _
    rw [windAt_zero_dir]; simp [loopWord]
  · show windAt 1 a (loopWord R 0 : Edge L → R) = _
    rw [windAt_one_dir]; simp [loopWord]
  · show windAt 1 a (loopWord R 1 : Edge L → R) = _
    rw [windAt_one_dir]; simp [loopWord]

/-- **The two loops carry one unit of winding each**, along their own direction. -/
theorem wind_loop (μ ν : Fin 2) : wind μ (loopWord R ν : Edge L → R) = if μ = ν then 1 else 0 := windAt_loop μ ν 0

/-! ## The code -/

/-- **Every codeword is a boundary of faces plus its two windings times the two loops.** -/
theorem codeword_decomp {c : Edge L → R} (hc : c ∈ edgeCode R L) :
    c - ∑ μ, wind μ c • loopWord R μ ∈ faces R L := by
  have hm : c - ∑ μ, wind μ c • loopWord R μ ∈ edgeCode R L :=
    Submodule.sub_mem _ hc (Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (loopWord_mem μ))
  have hw : ∀ ν, wind ν (c - ∑ μ, wind μ c • loopWord R μ) = 0 := fun ν => by
    rw [map_sub, map_sum, Finset.sum_eq_single ν]
    · rw [map_smul, wind_loop, if_pos rfl, smul_eq_mul, mul_one, sub_self]
    · intro μ _ hμ; rw [map_smul, wind_loop, if_neg (Ne.symm hμ), smul_zero]
    · simp
  exact mem_faces_of_wind_zero hm (hw 0) (hw 1)

/-- **No combination of the two loops is a boundary of faces**, except zero. -/
theorem loops_free {a : Fin 2 → R} (h : ∑ μ, a μ • loopWord R μ ∈ faces R L) : a = 0 := by
  funext ν
  have h1 := wind_faces h ν
  rw [map_sum, Finset.sum_eq_single ν] at h1
  · simpa [wind_loop] using h1
  · intro μ _ hμ; rw [map_smul, wind_loop, if_neg (Ne.symm hμ), smul_zero]
  · simp

/-- **The code is generated by the boundaries of the faces and the two loops.** -/
theorem edgeCode_eq :
    edgeCode R L = faces R L ⊔ Submodule.span R (Set.range fun μ : Fin 2 => (loopWord R μ : Edge L → R)) := by
  refine le_antisymm (fun c hc => ?_) (sup_le faces_le (Submodule.span_le.2 ?_))
  · rw [← sub_add_cancel c (∑ μ, wind μ c • loopWord R μ)]
    exact Submodule.add_mem_sup (codeword_decomp hc)
      (Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩))
  · rintro _ ⟨μ, rfl⟩; exact loopWord_mem μ

/-- The two windings of a codeword. -/
def windMap (R : Type) [CommRing R] (L : ℕ) [NeZero L] : edgeCode R L →ₗ[R] (Fin 2 → R) :=
  (LinearMap.pi fun μ => wind μ) ∘ₗ (edgeCode R L).subtype

theorem windMap_apply (c : edgeCode R L) (μ : Fin 2) : windMap R L c μ = wind μ (c : Edge L → R) := rfl

theorem windMap_surjective : Function.Surjective (windMap R L) := fun a =>
  ⟨⟨∑ μ, a μ • loopWord R μ, Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (loopWord_mem μ)⟩, by
    funext ν
    rw [windMap_apply]
    simp only [map_sum, map_smul, wind_loop, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp⟩

theorem ker_windMap : LinearMap.ker (windMap R L) = (faces R L).comap (edgeCode R L).subtype := by
  ext c
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_faces_iff c.2]
  constructor
  · intro h μ; exact congrFun h μ
  · intro h; funext μ; exact h μ

/-- **The code modulo the boundaries of the faces is `R²`**, by the two windings: two encoded letters. -/
def homology (R : Type) [CommRing R] (L : ℕ) [NeZero L] :
    (edgeCode R L ⧸ (faces R L).comap (edgeCode R L).subtype) ≃ₗ[R] (Fin 2 → R) :=
  (Submodule.quotEquivOfEq _ _ ker_windMap.symm).trans ((windMap R L).quotKerEquivOfSurjective windMap_surjective)

/-! ## Length and distance -/

/-- The lattice has `2L²` edges. -/
theorem card_edge : Fintype.card (Edge L) = 2 * L ^ 2 := by
  simp [Fintype.card_prod, ZMod.card]; ring

/-- A codeword with winding along `μ` has a nonzero edge along `μ` at every place of `μ`. -/
theorem exists_edge_of_wind_ne {c : Edge L → R} (hc : c ∈ edgeCode R L) {μ : Fin 2} (h : wind μ c ≠ 0) (a : ZMod L) :
    ∃ x : Site L, along μ x = a ∧ c (x, μ) ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  rw [← windAt_eq_wind hc μ a, windAt_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : along μ x = a
  · rw [if_pos hx, hn x hx]
  · rw [if_neg hx]

/-- **The distance of the code.** A codeword that is not a boundary of faces has at least `L` nonzero edges. -/
theorem le_weight [DecidableEq R] {c : Edge L → R} (hc : c ∈ edgeCode R L) (h : c ∉ faces R L) :
    L ≤ (Finset.univ.filter fun e => c e ≠ 0).card := by
  obtain ⟨μ, hμ⟩ : ∃ μ, wind μ c ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h (mem_faces_of_wind_zero hc (hn 0) (hn 1))
  choose φ hφ1 hφ2 using exists_edge_of_wind_ne hc hμ
  have hinj : Function.Injective fun a : ZMod L => ((φ a, μ) : Edge L) := fun a b hab => by
    have := congrArg (fun e : Edge L => along μ e.1) hab
    simpa [hφ1] using this
  calc L = Fintype.card (ZMod L) := (ZMod.card L).symm
    _ = (Finset.univ.image fun a : ZMod L => ((φ a, μ) : Edge L)).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ _ := Finset.card_le_card fun e he => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 he
        simp [hφ2 a]

/-- A codeword with fewer than `L` nonzero edges is a boundary of faces. -/
theorem mem_faces_of_weight_lt [DecidableEq R] {c : Edge L → R} (hc : c ∈ edgeCode R L)
    (h : (Finset.univ.filter fun e => c e ≠ 0).card < L) : c ∈ faces R L := by
  by_contra hn; exact absurd (le_weight hc hn) (not_le.2 h)

/-- The edge of the loop along `μ` at the place `a`. -/
def loopEdge (μ : Fin 2) (a : ZMod L) : Edge L := (if μ = 0 then (a, 0) else (0, a), μ)

/-- **A loop has exactly `L` nonzero edges.** -/
theorem loopWord_weight [Nontrivial R] [DecidableEq R] (μ : Fin 2) :
    (Finset.univ.filter fun e : Edge L => loopWord R μ e ≠ 0).card = L := by
  have e : (Finset.univ.filter fun e : Edge L => loopWord R μ e ≠ 0) = Finset.univ.image (loopEdge μ) := by
    ext ⟨⟨a, b⟩, ν⟩
    fin_cases μ <;> fin_cases ν <;> simp [loopWord, loopEdge, eq_comm]
  rw [e, Finset.card_image_of_injective, Finset.card_univ, ZMod.card]
  intro a b h
  fin_cases μ <;> simpa [loopEdge] using h

/-- A loop is not a boundary of faces. -/
theorem loopWord_not_mem_faces [Nontrivial R] (μ : Fin 2) : (loopWord R μ : Edge L → R) ∉ faces R L := fun h => by
  have := wind_faces h μ
  rw [wind_loop, if_pos rfl] at this
  exact one_ne_zero this

/-- **`[[2L², 2, L]]` on this side**: `2L²` edges, the code modulo the faces is `R²`, a codeword that is not a boundary of
faces has at least `L` nonzero edges, and one has exactly `L`. -/
theorem edgeCode_parameters [Nontrivial R] [DecidableEq R] :
    Fintype.card (Edge L) = 2 * L ^ 2 ∧
      Nonempty ((edgeCode R L ⧸ (faces R L).comap (edgeCode R L).subtype) ≃ₗ[R] (Fin 2 → R)) ∧
      (∀ c ∈ edgeCode R L, c ∉ faces R L → L ≤ (Finset.univ.filter fun e => c e ≠ 0).card) ∧
      ∃ c ∈ edgeCode R L, c ∉ faces R L ∧ (Finset.univ.filter fun e => c e ≠ 0).card = L :=
  ⟨card_edge, ⟨homology R L⟩, fun _ hc h => le_weight hc h,
    loopWord R 0, loopWord_mem 0, loopWord_not_mem_faces 0, loopWord_weight 0⟩

end RH.ToricCode
