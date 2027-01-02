import Vendor.Whole.Dec24.WittEight.Mordell

/-!
# A step of `E₈` is `E₈`: for every similitude `x` of norm `n` and every `ℓ ∣ n` prime to `n/ℓ`, `xE₈ + ℓE₈` is `E₈` again

Tom, 2027-01-02: "Prove it", of the walk of the network at 167 on `E₈` (`RH.CuspDressing.NetworkOnE8`, join 991) for every prime and degree.

**What the tree had**, used by name. Mordell's theorem: `E₈` is the only even unimodular lattice of rank 8 (`RH.WittEight.mordellR8`). The walk at 167, with its 39 steps found by a search and checked by the kernel (join 991).

**In plain words.** A similitude of `E₈` is a map `x` of the lattice to itself that multiplies every length squared by one number `n`: `xᵀ G x = n G`. Take a divisor `ℓ` of `n` prime to `n/ℓ` and the lattice `xE₈ + ℓE₈`. With its form divided by `ℓ` it is even, and its own dual; so, by Mordell, it is `E₈`. That is the step of the network at every prime, of every degree: no search, no particular prime.

* `lat ℓ A`: the lattice `A ℤ^κ` in `ℝ⁸` with the form divided by `ℓ`, for any whole matrix `A` with 8 rows.
* **`even_unimodular`**: it is even and its own dual if `ℓ` divides the products of the columns of `A`, `2ℓ` their lengths squared, and `A D Aᵀ G = ℓ` for a whole matrix `D`. The last is what makes the dual no larger.
* `even_quad`: a symmetric whole matrix with an even diagonal gives even values.
* `right_of_left`: if `y x = n` with `n ≠ 0` then `x y = n`.
* **`step_even_unimodular`**, **`step_is_E8`**: for every similitude `x` of norm `n > 0` and every `ℓ > 0` with `ℓ ∣ n` and `gcd(ℓ, n/ℓ) = 1`, the lattice `xE₈ + ℓE₈`, form over `ℓ`, is even unimodular, and an isometry of `ℝ⁸` carries `E₈` onto it.

**What it teaches.** The step on `E₈` is not a property of 167 or of the network: every similitude of `E₈` has it. What the network adds is the quaternions that act.

**What it is not.** It does not say why matter goes by the roots of `E₈`, or give the price `1/240`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.StepE8

open Matrix

/-! ## 1. `E₈` in a basis -/

abbrev M8 := Matrix (Fin 8) (Fin 8) ℤ

def mat (l : List ℤ) : M8 := fun a b => l.getD (8 * a.val + b.val) 0

/-- The products of a basis of `E₈`. -/
def G : M8 := mat [2, -1, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2, -1, -1, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, -1, 0, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2]

/-- Its inverse. -/
def Gi : M8 := mat [2, 3, 4, 5, 6, 3, 4, 2, 3, 6, 8, 10, 12, 6, 8, 4, 4, 8, 12, 15, 18, 9, 12, 6, 5, 10, 15, 20, 24, 12, 16, 8, 6, 12, 18, 24, 30, 15, 20, 10, 3, 6, 9, 12, 15, 8, 10, 5, 4, 8, 12, 16, 20, 10, 14, 7, 2, 4, 6, 8, 10, 5, 7, 4]

/-- The basis, in its columns, in doubled coordinates. -/
def B : M8 := mat [2, 0, 0, 0, 0, 0, 0, -1, -2, 2, 0, 0, 0, 0, 0, -1, 0, -2, 2, 0, 0, 0, 0, -1, 0, 0, -2, 2, 0, 0, 0, -1, 0, 0, 0, -2, 2, 0, 0, -1, 0, 0, 0, 0, -2, 2, 2, -1, 0, 0, 0, 0, 0, -2, 2, -1, 0, 0, 0, 0, 0, 0, 0, -1]

theorem BtB : Bᵀ * B = (4 : ℤ) • G := by decide +kernel
theorem BGiBt : B * Gi * Bᵀ = (4 : ℤ) • 1 := by decide +kernel
theorem GiG : Gi * G = 1 := by decide +kernel
theorem G_symm : Gᵀ = G := by decide +kernel
theorem G_even : ∀ p, (2 : ℤ) ∣ G p p := by decide +kernel

/-! ## 2. Over the reals -/

def rr {m n : Type*} (M : Matrix m n ℤ) : Matrix m n ℝ := M.map (Int.castRingHom ℝ)
def cv {ι : Type*} (v : ι → ℤ) : ι → ℝ := fun i => (v i : ℝ)

theorem rr_mul {m n o : Type*} [Fintype n] (M : Matrix m n ℤ) (N : Matrix n o ℤ) : rr (M * N) = rr M * rr N := Matrix.map_mul
theorem rr_transpose {m n : Type*} (M : Matrix m n ℤ) : rr Mᵀ = (rr M)ᵀ := (Matrix.transpose_map).symm
theorem rr_smul {m n : Type*} (c : ℤ) (M : Matrix m n ℤ) : rr (c • M) = (c : ℝ) • rr M := by ext i j; simp [rr]
theorem rr_one {n : Type*} [DecidableEq n] : rr (1 : Matrix n n ℤ) = 1 := by ext i j; simp [rr, Matrix.one_apply]
theorem rr_mulVec {m n : Type*} [Fintype n] (M : Matrix m n ℤ) (v : n → ℤ) : rr M *ᵥ cv v = cv (M *ᵥ v) := by
  funext i; simp [rr, cv, Matrix.mulVec, dotProduct]
theorem cv_zero {ι : Type*} : cv (0 : ι → ℤ) = 0 := by funext i; simp [cv]
theorem cv_neg {ι : Type*} (v : ι → ℤ) : cv (-v) = -cv v := by funext i; simp [cv]
theorem cv_add {ι : Type*} (v w : ι → ℤ) : cv (v + w) = cv v + cv w := by funext i; simp [cv]
theorem cv_smul {ι : Type*} (c : ℤ) (v : ι → ℤ) : cv (c • v) = (c : ℝ) • cv v := by funext i; simp [cv]
theorem cv_dot {ι : Type*} [Fintype ι] (v w : ι → ℤ) : cv v ⬝ᵥ cv w = ((v ⬝ᵥ w : ℤ) : ℝ) := by simp [cv, dotProduct]

/-- The scale: `√(2ℓ)`. -/
def sc (ℓ : ℕ) : ℝ := Real.sqrt (2 * ℓ)

theorem sc_sq {ℓ : ℕ} : sc ℓ ^ 2 = 2 * ℓ := Real.sq_sqrt (by positivity)
theorem sc_ne {ℓ : ℕ} (h : 0 < ℓ) : sc ℓ ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)

/-- A point of the lattice in `ℝ⁸`, with the form divided by `ℓ`. -/
def emb (ℓ : ℕ) (w : Fin 8 → ℝ) : Fin 8 → ℝ := (sc ℓ)⁻¹ • (rr B *ᵥ w)

theorem emb_add (ℓ : ℕ) (v w : Fin 8 → ℝ) : emb ℓ (v + w) = emb ℓ v + emb ℓ w := by simp [emb, Matrix.mulVec_add, smul_add]
theorem emb_neg (ℓ : ℕ) (v : Fin 8 → ℝ) : emb ℓ (-v) = -emb ℓ v := by simp [emb, Matrix.mulVec_neg, smul_neg]
theorem emb_zero (ℓ : ℕ) : emb ℓ 0 = 0 := by simp [emb]

theorem BtB_r : (rr B)ᵀ * rr B = (4 : ℝ) • rr G := by rw [← rr_transpose, ← rr_mul, BtB, rr_smul]; norm_num

theorem G_symm_r : (rr G)ᵀ = rr G := by rw [← rr_transpose, G_symm]

/-- **The form.** -/
theorem emb_dot {ℓ : ℕ} (h : 0 < ℓ) (p q : Fin 8 → ℝ) : emb ℓ p ⬝ᵥ emb ℓ q = 2 / ℓ * (p ⬝ᵥ (rr G *ᵥ q)) := by
  have e : (rr B *ᵥ p) ⬝ᵥ (rr B *ᵥ q) = 4 * (p ⬝ᵥ (rr G *ᵥ q)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, BtB_r, Matrix.vecMul_smul, smul_dotProduct,
      ← Matrix.dotProduct_mulVec, smul_eq_mul]
  simp only [emb]
  rw [smul_dotProduct, dotProduct_smul, e, smul_eq_mul, smul_eq_mul]
  have s := sc_sq (ℓ := ℓ)
  have s0 := sc_ne h
  have l0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  field_simp
  rw [s]; ring

theorem dot_symm (p q : Fin 8 → ℝ) : p ⬝ᵥ (rr G *ᵥ q) = q ⬝ᵥ (rr G *ᵥ p) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, G_symm_r, dotProduct_comm]

/-! ## 3. The lattice of a whole matrix -/

/-- **Even and its own dual**, for the form `½ x · y`: word for word `RH.GlobalShtuka.IsEvenUnimodular`, the hypothesis of `RH.WittEight.mordellR8`. -/
def EvenSelfDual (L : AddSubgroup (Fin 8 → ℝ)) : Prop :=
  (∀ x ∈ L, ∃ z : ℤ, x ⬝ᵥ x = 4 * z) ∧ ∀ x : Fin 8 → ℝ, (∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) ↔ x ∈ L

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The lattice `A ℤ^κ`**, in `ℝ⁸`, with the form divided by `ℓ`. -/
def lat (ℓ : ℕ) (A : Matrix (Fin 8) κ ℤ) : AddSubgroup (Fin 8 → ℝ) where
  carrier := {x | ∃ V : κ → ℤ, x = emb ℓ (cv (A *ᵥ V))}
  add_mem' := by
    rintro _ _ ⟨V, rfl⟩ ⟨W, rfl⟩
    exact ⟨V + W, by rw [Matrix.mulVec_add, cv_add, emb_add]⟩
  zero_mem' := ⟨0, by rw [Matrix.mulVec_zero, cv_zero, emb_zero]⟩
  neg_mem' := by
    rintro _ ⟨V, rfl⟩
    exact ⟨-V, by rw [Matrix.mulVec_neg, cv_neg, emb_neg]⟩

/-- The products of two points of the lattice. -/
theorem lat_dot {ℓ : ℕ} (h : 0 < ℓ) (A : Matrix (Fin 8) κ ℤ) (V W : κ → ℤ) :
    emb ℓ (cv (A *ᵥ V)) ⬝ᵥ emb ℓ (cv (A *ᵥ W)) = 2 / ℓ * ((V ⬝ᵥ ((Aᵀ * G * A) *ᵥ W) : ℤ) : ℝ) := by
  have k : (A *ᵥ V) ⬝ᵥ (G *ᵥ (A *ᵥ W)) = V ⬝ᵥ ((Aᵀ * G * A) *ᵥ W) := by
    rw [eq_comm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [emb_dot h, rr_mulVec, cv_dot, k]

/-- A symmetric whole matrix with an even diagonal gives even values. -/
theorem even_quad {ι : Type*} [Fintype ι] [LinearOrder ι] (N : Matrix ι ι ℤ) (hs : Nᵀ = N) (hd : ∀ p, (2 : ℤ) ∣ N p p) (V : ι → ℤ) :
    (2 : ℤ) ∣ V ⬝ᵥ (N *ᵥ V) := by
  let T : Matrix ι ι ℤ := Matrix.of fun p q => if p < q then N p q else 0
  have sym : ∀ p q, N q p = N p q := fun p q => by simpa using congrFun (congrFun hs p) q
  have e : N = T + Tᵀ + Matrix.diagonal (fun p => N p p) := by
    ext p q
    rcases lt_trichotomy p q with k | rfl | k
    · simp [T, Matrix.add_apply, k, not_lt.2 k.le, Matrix.diagonal_apply_ne _ k.ne]
    · simp [T, Matrix.add_apply]
    · simp only [T, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, if_pos k, if_neg (not_lt.2 k.le), Matrix.diagonal_apply_ne _ k.ne', zero_add, add_zero]
      exact (sym p q).symm
  have t : V ⬝ᵥ (Tᵀ *ᵥ V) = V ⬝ᵥ (T *ᵥ V) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have d : (2 : ℤ) ∣ V ⬝ᵥ (Matrix.diagonal (fun p => N p p) *ᵥ V) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.dvd_sum fun p _ => Dvd.dvd.mul_left (Dvd.dvd.mul_right (hd p) _) _
  obtain ⟨c, hc⟩ := d
  rw [e, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add, t, hc]
  exact ⟨V ⬝ᵥ (T *ᵥ V) + c, by ring⟩

/-- **The lattice of `A` is even and its own dual**, if `ℓ` divides the products of its columns, `2ℓ` their lengths squared, and `A D Aᵀ G = ℓ`. -/
theorem even_unimodular {ℓ : ℕ} (hℓ : 0 < ℓ) (A : Matrix (Fin 8) κ ℤ) (D : Matrix κ κ ℤ)
    (h1 : ∀ p q, (ℓ : ℤ) ∣ (Aᵀ * G * A) p q) (h2 : ∀ p, (2 * ℓ : ℤ) ∣ (Aᵀ * G * A) p p) (h3 : A * D * Aᵀ * G = (ℓ : ℤ) • 1) :
    EvenSelfDual (lat ℓ A) := by
  classical
  set S := Aᵀ * G * A with hS
  choose N hN using h1
  have l0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have lR : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have SN : S = (ℓ : ℤ) • Matrix.of N := by ext p q; simp [hN p q]
  have Nsym : (Matrix.of N)ᵀ = Matrix.of N := by
    have : Sᵀ = S := by rw [hS, Matrix.transpose_mul, Matrix.transpose_mul, G_symm, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [SN, Matrix.transpose_smul] at this
    ext p q
    have := congrFun (congrFun this p) q
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ l0 this
  have Neven : ∀ p, (2 : ℤ) ∣ Matrix.of N p p := fun p => by
    obtain ⟨c, hc⟩ := h2 p
    refine ⟨c, mul_left_cancel₀ l0 ?_⟩
    rw [Matrix.of_apply, ← hN p p, hc]; ring
  have VSW : ∀ V W : κ → ℤ, V ⬝ᵥ (S *ᵥ W) = ℓ * (V ⬝ᵥ (Matrix.of N *ᵥ W)) := fun V W => by
    rw [SN, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have integral : ∀ V W : κ → ℤ, ∃ z : ℤ, emb ℓ (cv (A *ᵥ V)) ⬝ᵥ emb ℓ (cv (A *ᵥ W)) = 2 * z := fun V W => by
    refine ⟨V ⬝ᵥ (Matrix.of N *ᵥ W), ?_⟩
    rw [lat_dot hℓ, VSW]; push_cast; field_simp
  refine ⟨?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · rintro _ ⟨V, rfl⟩
    letI : LinearOrder κ := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
    obtain ⟨c, hc⟩ := even_quad (Matrix.of N) Nsym Neven V
    refine ⟨c, ?_⟩
    rw [lat_dot hℓ, VSW, hc]; push_cast; field_simp; ring
  · -- the dual is no larger
    let w : Fin 8 → ℝ := sc ℓ • (((1 / 4 : ℝ) • (rr Gi * (rr B)ᵀ)) *ᵥ x)
    have hw : emb ℓ w = x := by
      have k : rr B * rr Gi * (rr B)ᵀ = (4 : ℝ) • 1 := by rw [← rr_transpose, ← rr_mul, ← rr_mul, BGiBt, rr_smul, rr_one]; norm_num
      simp only [w, emb, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, k, smul_smul]
      have c1 : (sc ℓ)⁻¹ * (sc ℓ * (1 / 4) * 4) = 1 := by have := sc_ne hℓ; field_simp
      rw [Matrix.one_mulVec, c1, one_smul]
    have hz : ∀ p : κ, ∃ z : ℤ, (rr A)ᵀ *ᵥ (rr G *ᵥ w) = (rr A)ᵀ *ᵥ (rr G *ᵥ w) ∧ ((rr A)ᵀ *ᵥ (rr G *ᵥ w)) p = ℓ * z := fun p => by
      obtain ⟨z, hz⟩ := hx _ ⟨Pi.single p 1, rfl⟩
      refine ⟨z, rfl, ?_⟩
      rw [← hw, emb_dot hℓ, dot_symm] at hz
      have e : ((rr A)ᵀ *ᵥ (rr G *ᵥ w)) p = cv (A *ᵥ Pi.single p 1) ⬝ᵥ (rr G *ᵥ w) := by
        simp [cv, Matrix.mulVec, dotProduct, Matrix.transpose_apply, rr, Pi.single_apply]
      rw [e]
      field_simp at hz
      linarith
    choose z hz using hz
    have u : (rr A)ᵀ *ᵥ (rr G *ᵥ w) = (ℓ : ℝ) • cv z := by funext p; rw [(hz p).2]; simp [cv]
    have h3r : rr A * rr D * (rr A)ᵀ * rr G = (ℓ : ℝ) • 1 := by
      rw [← rr_transpose, ← rr_mul, ← rr_mul, ← rr_mul, h3, rr_smul, rr_one]; norm_num
    have lw : (ℓ : ℝ) • w = (ℓ : ℝ) • cv (A *ᵥ (D *ᵥ z)) := by
      have : ((ℓ : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) *ᵥ w = rr A *ᵥ (rr D *ᵥ ((rr A)ᵀ *ᵥ (rr G *ᵥ w))) := by
        rw [← h3r]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, u, Matrix.mulVec_smul, Matrix.mulVec_smul, rr_mulVec, rr_mulVec] at this
      exact this
    have ww : w = cv (A *ᵥ (D *ᵥ z)) := smul_right_injective _ lR lw
    exact ⟨D *ᵥ z, by rw [← hw, ww]⟩
  · rintro ⟨V, rfl⟩ y ⟨W, rfl⟩
    exact integral V W

/-! ## 4. The step of a similitude -/

/-- If `y x = n` with `n ≠ 0` then `x y = n`. -/
theorem right_of_left {x y : M8} {n : ℤ} (hn : n ≠ 0) (h : y * x = n • 1) : x * y = n • 1 := by
  have hd : x.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at this
    have h8 : n ^ 8 = 0 := by simpa using this.symm
    exact hn ((pow_eq_zero_iff (by norm_num : (8 : ℕ) ≠ 0)).1 h8)
  have e : (x * y - n • 1) * x = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, sub_self]
  have e2 : (x * y - n • 1) * x * x.adjugate = 0 := by rw [e, Matrix.zero_mul]
  rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at e2
  exact sub_eq_zero.1 ((smul_eq_zero.1 e2).resolve_left hd)

/-- The matrix of `xE₈ + ℓE₈`. -/
def stepMat (x : M8) (ℓ : ℕ) : Matrix (Fin 8) (Fin 8 ⊕ Fin 8) ℤ := Matrix.fromCols x ((ℓ : ℤ) • 1)

/-- **The step of a similitude is even unimodular.** For `xᵀ G x = n G`, `n > 0`, `ℓ > 0`, `ℓ ∣ n`, `gcd(ℓ, n/ℓ) = 1`: `xE₈ + ℓE₈`, form over `ℓ`. -/
theorem step_even_unimodular {x : M8} {n ℓ : ℕ} (hx : xᵀ * G * x = (n : ℤ) • G) (hn : 0 < n) (hℓ : 0 < ℓ) (hd : ℓ ∣ n) (hc : Nat.Coprime ℓ (n / ℓ)) :
    EvenSelfDual (lat ℓ (stepMat x ℓ)) := by
  obtain ⟨m, rfl⟩ := hd
  have hm : (ℓ * m) / ℓ = m := Nat.mul_div_cancel_left m hℓ
  rw [hm] at hc
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hc
  have bar : Gi * xᵀ * G * x = ((ℓ * m : ℕ) : ℤ) • 1 := by rw [Matrix.mul_assoc Gi, Matrix.mul_assoc Gi, hx, Matrix.mul_smul, GiG]
  have xbar : x * (Gi * xᵀ * G) = ((ℓ * m : ℕ) : ℤ) • 1 := right_of_left (by exact_mod_cast hn.ne') bar
  have S : (stepMat x ℓ)ᵀ * G * stepMat x ℓ = Matrix.fromBlocks (xᵀ * G * x) ((ℓ : ℤ) • (xᵀ * G)) ((ℓ : ℤ) • (G * x)) (((ℓ : ℤ) * ℓ) • G) := by
    rw [stepMat, Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  refine even_unimodular hℓ (stepMat x ℓ) (Matrix.fromBlocks (b • Gi) 0 0 (a • Gi)) (fun p q => ?_) (fun p => ?_) ?_
  · rw [S, hx]
    rcases p with p | p <;> rcases q with q | q <;> simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] <;>
      first | exact Dvd.dvd.mul_right (dvd_mul_right _ _) _ | exact dvd_mul_right _ _
  · rw [S, hx]
    obtain ⟨c, hc'⟩ := G_even (Sum.elim id id p)
    rcases p with p | p <;> simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Sum.elim_inl, Sum.elim_inr, id] at hc' ⊢ <;> rw [hc']
    · exact ⟨m * c, by ring⟩
    · exact ⟨ℓ * c, by ring⟩
  · rw [stepMat, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.add_mul, smul_smul]
    rw [show x * Gi * xᵀ * G = x * (Gi * xᵀ * G) by simp only [Matrix.mul_assoc], xbar, GiG, smul_smul, ← add_smul]
    congr 1
    push_cast
    linear_combination (ℓ : ℤ) * hab

/-- **A step of `E₈` is `E₈`.** For every similitude `x` of `E₈` of norm `n` and every `ℓ ∣ n` prime to `n/ℓ`, an isometry of `ℝ⁸` carries `E₈` onto `xE₈ + ℓE₈`, form over `ℓ`. -/
theorem step_is_E8 {x : M8} {n ℓ : ℕ} (hx : xᵀ * G * x = (n : ℤ) • G) (hn : 0 < n) (hℓ : 0 < ℓ) (hd : ℓ ∣ n) (hc : Nat.Coprime ℓ (n / ℓ)) :
    ∃ g : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ), (∀ u v, g u ⬝ᵥ g v = u ⬝ᵥ v) ∧ lat ℓ (stepMat x ℓ) = RH.WittEight.e8R.map (g : (Fin 8 → ℝ) →+ (Fin 8 → ℝ)) :=
  let h := step_even_unimodular hx hn hℓ hd hc
  RH.WittEight.mordellR8 h.1 h.2

/-- The lattice itself, `ℓ = 1`, `x = 1`: `E₈` with its own form. -/
theorem base_is_E8 : EvenSelfDual (lat 1 (stepMat 1 1)) :=
  step_even_unimodular (x := 1) (n := 1) (by simp) one_pos one_pos (dvd_refl 1) (by norm_num)

end RH.StepE8

end

#print axioms RH.StepE8.even_quad
#print axioms RH.StepE8.even_unimodular
#print axioms RH.StepE8.right_of_left
#print axioms RH.StepE8.step_even_unimodular
#print axioms RH.StepE8.step_is_E8
#print axioms RH.StepE8.base_is_E8
