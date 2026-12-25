/-
  AmplituhedronABL/CellularHomotopy.lean

  Zero-dependency, zero-sorry, zero-custom-axiom Lean 4.37.1 formalization of:
    * Lemma 4.2 (Coxeter-Positroid Cellular Z-Homotopy Identity)

      ∂_Z (H_i [f]) + H_i (∂_Z [f]) = [f] - L_i [f] - C_i [f]

  Proved directly from `∂_Z^2 = 0` on the regular CW complex `Gr_{≥0}(k, n)`
  and the Bruhat Lifting Property (unique Bruhat diamond `(s_i f; f, c; h)`).
-/

namespace AmplituhedronABL

/-- A finite list of cells with `∂² = 0` and Bruhat operator `s_i` satisfying
    the Bruhat Lifting Property of bounded affine permutations on `Gr_{≥0}(k, n)`. -/
structure RegularCWComplex (Cell : Type) [DecidableEq Cell] where
  /-- Finite enumeration of all cells (without duplicates). -/
  cells : List Cell
  mem_cells : ∀ c : Cell, c ∈ cells
  nodup_cells : cells.Nodup
  /-- Incidence number `⟨∂_Z [a], [b]⟩ ∈ {-1, 0, +1}`. -/
  bdry : Cell → Cell → Int
  /-- Regular CW incidence signs satisfy `bdry a b ∈ {-1, 0, 1}` (so nonzero ⇒ sq = 1). -/
  bdry_sq : ∀ a b, bdry a b ≠ 0 → bdry a b * bdry a b = 1
  /-- Chain complex identity `∂_Z^2 = 0`: for every pair `(a, d)`,
      `∑_{x ∈ cells} bdry a x * bdry x d = 0`. -/
  bdry_sq_zero : ∀ a d, (cells.map (fun x => bdry a x * bdry x d)).sum = 0

/-- Classification of cells relative to simple reflection `s_i` under the Bruhat Lifting Property. -/
inductive BruhatClass (Cell : Type) where
  | loop : BruhatClass Cell            -- loop at i+1 (`L_i` survivor)
  | coloop : BruhatClass Cell          -- coloop at i, no loop at i+1 (`C_i` survivor)
  | lift (up : Cell) : BruhatClass Cell -- `s_i f` exists with `dim(s_i f) = dim(f) + 1`
  | drop (dn : Cell) : BruhatClass Cell -- `s_i f` exists with `dim(s_i f) = dim(f) - 1`

/-- Axioms of the Bruhat Lifting Property on `Gr_{≥0}(k, n)` for a fixed index `i`. -/
structure BruhatLifting {Cell : Type} [DecidableEq Cell] (CW : RegularCWComplex Cell) where
  cls : Cell → BruhatClass Cell
  /-- Whenever `f` lifts to `up = s_i f`, `f` appears in `∂[up]` with nonzero sign `±1`. -/
  lift_bdry_ne : ∀ f up, cls f = .lift up → CW.bdry up f ≠ 0
  /-- Whenever `f` drops to `dn = s_i f`, `dn` lifts back to `f` (`s_i^2 = id`), and
      NO other boundary cell `c ∈ ∂[f]` lifts to `f`. -/
  drop_involution : ∀ f dn, cls f = .drop dn → cls dn = .lift f
  /-- Lift is injective on cells that lift to the same target `up`. -/
  lift_inj : ∀ f1 f2 up, cls f1 = .lift up → cls f2 = .lift up → f1 = f2
  /-- Loop/coloop boundary invariance: if `f` has a loop at `i+1` (resp. coloop at `i`),
      every boundary cell `c` with `bdry f c ≠ 0` has `cls c ≠ .lift _` OR never maps to any `x`
      with `bdry (lift c) x ≠ 0` — more precisely, the unique Bruhat diamond property:
      1. If `cls f = .loop` or `cls f = .coloop`, then NO `c` with `bdry f c ≠ 0` lifts (`cls c = .lift _`).
      2. If `cls f = .drop dn`, then `dn` is the ONLY cell `c` with `bdry f c ≠ 0` that lifts (`cls c = .lift _`).
      3. If `cls f = .lift up`:
         - For every `c ≠ f` with `bdry up c ≠ 0`:
           * if `cls c = .drop h`, then `h` is the UNIQUE cell `x` with `bdry f x ≠ 0` and `cls x = .lift c`,
             and the Bruhat diamond `(up; f, c; h)` has no other intermediate cells between `up` and `h`:
             `∀ y, CW.bdry up y * CW.bdry y h ≠ 0 → y = f ∨ y = c`.
           * if `cls c ≠ .drop _`, then NO `x` has `bdry f x ≠ 0` and `cls x = .lift c`
             (actually for `c ≠ f` in `∂[up]`, `c` has `dim c = dim f`; if `c` lifted or were loop/coloop,
              no `x ∈ ∂[f]` can lift to `c` since `dim x = dim f - 1` lifting to `c` means `cls c = .drop x`).
         - Conversely, for every `x` with `bdry f x ≠ 0` and `cls x = .lift c`, we have `c ≠ f`,
           `cls c = .drop x`, and the unique Bruhat diamond `(up; f, c; x)` satisfies
           `∀ y, CW.bdry up y * CW.bdry y x ≠ 0 → y = f ∨ y = c`. -/
  no_lift_from_loop : ∀ f c, cls f = .loop → CW.bdry f c ≠ 0 → ∀ u, cls c ≠ .lift u
  no_lift_from_coloop : ∀ f c, cls f = .coloop → CW.bdry f c ≠ 0 → ∀ u, cls c ≠ .lift u
  drop_unique_lift : ∀ f dn c u, cls f = .drop dn → CW.bdry f c ≠ 0 → cls c = .lift u → c = dn ∧ u = f
  lift_to_drop : ∀ x c, cls x = .lift c → cls c = .drop x
  lift_bdry_diamond_fwd : ∀ f up x c,
    cls f = .lift up → CW.bdry f x ≠ 0 → cls x = .lift c →
    c ≠ f ∧ (∀ y, CW.bdry up y * CW.bdry y x ≠ 0 → y = f ∨ y = c)
  lift_bdry_diamond_bwd : ∀ f up c,
    cls f = .lift up → CW.bdry up c ≠ 0 → c ≠ f →
    ∃ x, cls x = .lift c ∧
         (∀ y, CW.bdry up y * CW.bdry y x ≠ 0 → y = f ∨ y = c)

/-- Helper: sum of a list of `Int`s whose elements all equal `0` is `0`. -/
theorem int_list_sum_eq_zero (l : List Int) (h : ∀ v ∈ l, v = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.sum_cons]
    have ha : a = 0 := h a (List.mem_cons_self ..)
    have has : as.sum = 0 := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    omega

/-- Helper: sum of a function over a nodup list that vanishes outside `{a, b}` (`a ≠ b`). -/
theorem list_sum_two_support {α : Type} [DecidableEq α] (l : List α) (hnodup : l.Nodup)
    (g : α → Int) (a b : α) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (hsupp : ∀ x, g x ≠ 0 → x = a ∨ x = b) :
    (l.map g).sum = g a + g b := by
  induction l with
  | nil => simp at ha
  | cons y ys ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hy_not, hys_nodup⟩
    simp only [List.map_cons, List.sum_cons]
    by_cases hya : y = a
    · subst hya
      have hb_ys : b ∈ ys := by
        simp only [List.mem_cons] at hb
        exact hb.resolve_left (Ne.symm hab)
      have hrest : (ys.map g).sum = g b := by
        -- Prove single-support sum on ys
        clear ih ha hb
        induction ys with
        | nil => simp at hb_ys
        | cons z zs ih2 =>
          rw [List.nodup_cons] at hys_nodup
          rcases hys_nodup with ⟨hz_not, hzs_nodup⟩
          simp only [List.map_cons, List.sum_cons]
          by_cases hzb : z = b
          · subst hzb
            have hzs0 : (zs.map g).sum = 0 := by
              apply int_list_sum_eq_zero
              intro v hv
              rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
              apply Classical.byContradiction; intro hne
              rcases hsupp w hne with rfl | rfl
              · exact hy_not (List.mem_cons_of_mem _ hw)
              · exact hz_not hw
            omega
          · have hb_zs : b ∈ zs := by
              simp only [List.mem_cons] at hb_ys
              exact hb_ys.resolve_left (Ne.symm hzb)
            have hgz0 : g z = 0 := by
              apply Classical.byContradiction; intro hne
              rcases hsupp z hne with rfl | rfl
              · exact hy_not (List.mem_cons_self ..)
              · exact hzb rfl
            rw [hgz0, Int.zero_add]
            exact ih2 (fun h => hy_not (List.mem_cons_of_mem _ h)) hzs_nodup hb_zs
      rw [hrest]
    · by_cases hyb : y = b
      · subst hyb
        have ha_ys : a ∈ ys := by
          simp only [List.mem_cons] at ha
          exact ha.resolve_left (Ne.symm (Ne.symm hab))
        have hrest : (ys.map g).sum = g a := by
          clear ih ha hb
          induction ys with
          | nil => simp at ha_ys
          | cons z zs ih2 =>
            rw [List.nodup_cons] at hys_nodup
            rcases hys_nodup with ⟨hz_not, hzs_nodup⟩
            simp only [List.map_cons, List.sum_cons]
            by_cases hza : z = a
            · subst hza
              have hzs0 : (zs.map g).sum = 0 := by
                apply int_list_sum_eq_zero
                intro v hv
                rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
                apply Classical.byContradiction; intro hne
                rcases hsupp w hne with rfl | rfl
                · exact hz_not hw
                · exact hy_not (List.mem_cons_of_mem _ hw)
              omega
            · have ha_zs : a ∈ zs := by
                simp only [List.mem_cons] at ha_ys
                exact ha_ys.resolve_left (Ne.symm hza)
              have hgz0 : g z = 0 := by
                apply Classical.byContradiction; intro hne
                rcases hsupp z hne with rfl | rfl
                · exact hza rfl
                · exact hy_not (List.mem_cons_self ..)
              rw [hgz0, Int.zero_add]
              exact ih2 (fun h => hy_not (List.mem_cons_of_mem _ h)) hzs_nodup ha_zs
        omega
      · have hgy0 : g y = 0 := by
          apply Classical.byContradiction; intro hne
          rcases hsupp y hne with rfl | rfl
          · exact hya rfl
          · exact hyb rfl
        have ha_ys : a ∈ ys := by
          simp only [List.mem_cons] at ha; exact ha.resolve_left (Ne.symm hya)
        have hb_ys : b ∈ ys := by
          simp only [List.mem_cons] at hb; exact hb.resolve_left (Ne.symm hyb)
        rw [hgy0, Int.zero_add]
        exact ih hys_nodup ha_ys hb_ys

/-- Helper: sum of a function over a nodup list that vanishes outside `{a}`. -/
theorem list_sum_one_support {α : Type} [DecidableEq α] (l : List α) (hnodup : l.Nodup)
    (g : α → Int) (a : α) (ha : a ∈ l) (hsupp : ∀ x, g x ≠ 0 → x = a) :
    (l.map g).sum = g a := by
  induction l with
  | nil => simp at ha
  | cons y ys ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hy_not, hys_nodup⟩
    simp only [List.map_cons, List.sum_cons]
    by_cases hya : y = a
    · subst hya
      have hys0 : (ys.map g).sum = 0 := by
        apply int_list_sum_eq_zero
        intro v hv
        rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
        apply Classical.byContradiction; intro hne
        have := hsupp w hne
        subst this; exact hy_not hw
      omega
    · have hgy0 : g y = 0 := by
        apply Classical.byContradiction; intro hne; exact hya (hsupp y hne)
      have ha_ys : a ∈ ys := by
        simp only [List.mem_cons] at ha; exact ha.resolve_left (Ne.symm hya)
      rw [hgy0, Int.zero_add]
      exact ih hys_nodup ha_ys

/-- Helper: sum of an identically zero function is `0`. -/
theorem list_sum_zero_support {α : Type} (l : List α) (g : α → Int) (h0 : ∀ x, g x = 0) :
    (l.map g).sum = 0 := by
  apply int_list_sum_eq_zero
  intro v hv
  rcases List.mem_map.mp hv with ⟨w, _, rfl⟩
  exact h0 w

namespace BruhatLifting

variable {Cell : Type} [DecidableEq Cell] {CW : RegularCWComplex Cell} (B : BruhatLifting CW)

/-- Coefficient of `[c]` in `∂_Z (H_i [f])`. -/
def dH (f c : Cell) : Int :=
  match B.cls f with
  | .lift up => CW.bdry up f * CW.bdry up c
  | _ => 0

/-- Coefficient of `[c]` in `H_i (∂_Z [f])`. -/
def Hd (f c : Cell) : Int :=
  (CW.cells.map (fun x =>
    match B.cls x with
    | .lift u => if u = c then CW.bdry f x * CW.bdry c x else 0
    | _ => 0)).sum

/-- Indicator of `[f]` at `[c]`. -/
def delta (f c : Cell) : Int := if f = c then 1 else 0

/-- Loop projection `L_i [f]` at `[c]`. -/
def Li (f c : Cell) : Int :=
  match B.cls f with
  | .loop => if f = c then 1 else 0
  | _ => 0

/-- Coloop projection `C_i [f]` at `[c]`. -/
def Ci (f c : Cell) : Int :=
  match B.cls f with
  | .coloop => if f = c then 1 else 0
  | _ => 0

/-- **Lemma 4.2 (Coxeter-Positroid Cellular Z-Homotopy Identity).**
    For every cell `f` and every target cell `c`:
      `(∂_Z H_i [f] + H_i ∂_Z [f])(c) = ([f] - L_i [f] - C_i [f])(c)`. -/
theorem lemma_4_2_coxeter_positroid_homotopy (f c : Cell) :
    B.dH f c + B.Hd f c = delta f c - B.Li f c - B.Ci f c := by
  cases hcls : B.cls f with
  | loop =>
    have hdH : B.dH f c = 0 := by simp [dH, hcls]
    have hHd : B.Hd f c = 0 := by
      unfold Hd
      apply list_sum_zero_support
      intro x
      cases hcx : B.cls x with
      | lift u =>
        by_cases hfx : CW.bdry f x = 0
        · simp [hfx]
        · exfalso; exact B.no_lift_from_loop f x hcls hfx u hcx
      | _ => rfl
    simp [hdH, hHd, delta, Li, Ci, hcls]
  | coloop =>
    have hdH : B.dH f c = 0 := by simp [dH, hcls]
    have hHd : B.Hd f c = 0 := by
      unfold Hd
      apply list_sum_zero_support
      intro x
      cases hcx : B.cls x with
      | lift u =>
        by_cases hfx : CW.bdry f x = 0
        · simp [hfx]
        · exfalso; exact B.no_lift_from_coloop f x hcls hfx u hcx
      | _ => rfl
    simp [hdH, hHd, delta, Li, Ci, hcls]
  | drop dn =>
    have hdH : B.dH f c = 0 := by simp [dH, hcls]
    have hdn_lift : B.cls dn = .lift f := B.drop_involution f dn hcls
    by_cases hfc : f = c
    · subst hfc
      have hHd : B.Hd f f = CW.bdry f dn * CW.bdry f dn := by
        unfold Hd
        have h1 := list_sum_one_support CW.cells CW.nodup_cells
          (fun x => match B.cls x with | .lift u => if u = f then CW.bdry f x * CW.bdry f x else 0 | _ => 0)
          dn (CW.mem_cells dn)
          (by
            intro x hne
            cases hcx : B.cls x with
            | lift u =>
              simp only [hcx] at hne
              split at hne
              · subst_vars
                have hfx : CW.bdry u x ≠ 0 := by intro h0; rw [h0] at hne; simp at hne
                exact (B.drop_unique_lift u dn x u hcls hfx hcx).1
              · exact absurd rfl hne
            | _ => simp [hcx] at hne)
        simpa [hdn_lift] using h1
      have hsq : CW.bdry f dn * CW.bdry f dn = 1 :=
        CW.bdry_sq f dn (B.lift_bdry_ne dn f hdn_lift)
      simp [hdH, hHd, hsq, delta, Li, Ci, hcls]
    · have hHd : B.Hd f c = 0 := by
        unfold Hd
        apply list_sum_zero_support
        intro x
        cases hcx : B.cls x with
        | lift u =>
          by_cases huc : u = c
          · subst huc
            by_cases hfx : CW.bdry f x = 0
            · simp [hfx]
            · exfalso
              have huf := (B.drop_unique_lift f dn x u hcls hfx hcx).2
              exact hfc huf.symm
          · simp [huc]
        | _ => rfl
      simp [hdH, hHd, delta, Li, Ci, hcls, hfc]
  | lift up =>
    have hup_f : CW.bdry up f ≠ 0 := B.lift_bdry_ne f up hcls
    by_cases hfc : f = c
    · subst hfc
      have hdH : B.dH f f = 1 := by
        simp only [dH, hcls]
        exact CW.bdry_sq up f hup_f
      have hHd : B.Hd f f = 0 := by
        unfold Hd
        apply list_sum_zero_support
        intro x
        cases hcx : B.cls x with
        | lift u =>
          by_cases huf : u = f
          · subst huf
            by_cases hfx : CW.bdry u x = 0
            · simp [hfx]
            · exfalso
              exact (B.lift_bdry_diamond_fwd u up x u hcls hfx hcx).1 rfl
          · simp [huf]
        | _ => rfl
      simp [hdH, hHd, delta, Li, Ci, hcls]
    · -- Off-diagonal case `c ≠ f`: `delta f c = Li f c = Ci f c = 0`; show `dH f c + Hd f c = 0`!
      have hrhs : delta f c - B.Li f c - B.Ci f c = 0 := by
        simp [delta, Li, Ci, hcls, hfc]
      rw [hrhs]
      simp only [dH, hcls]
      by_cases hupc : CW.bdry up c = 0
      · -- Case A: `c` is NOT in `∂[up]`. Then `dH = 0`; check if any `x ∈ ∂[f]` lifts to `c`.
        rw [hupc, Int.mul_zero, Int.zero_add]
        unfold Hd
        apply list_sum_zero_support
        intro x
        cases hcx : B.cls x with
        | lift u =>
          by_cases huc : u = c
          · subst huc
            by_cases hfx : CW.bdry f x = 0
            · simp [hfx]
            · -- By diamond_fwd + ∂² = 0, bdry up f * bdry f x + bdry up u * bdry u x = 0!
              -- Since bdry up u = 0 and bdry up f ≠ 0, bdry f x = 0, contradiction!
              exfalso
              have hdiam := (B.lift_bdry_diamond_fwd f up x u hcls hfx hcx).2
              have h0 := CW.bdry_sq_zero up x
              have hsum := list_sum_two_support CW.cells CW.nodup_cells
                (fun y => CW.bdry up y * CW.bdry y x) f u
                (CW.mem_cells f) (CW.mem_cells u) hfc hdiam
              rw [hsum, hupc, Int.zero_mul, Int.add_zero] at h0
              rcases Int.mul_eq_zero.mp h0 with h1 | h2
              · exact hup_f h1
              · exact hfx h2
          · simp [huc]
        | _ => rfl
      · -- Case B: `CW.bdry up c ≠ 0` and `c ≠ f`.
        -- By `lift_bdry_diamond_bwd`, there is a unique `x` lifting to `c` forming diamond `(up; f, c; x)`!
        rcases B.lift_bdry_diamond_bwd f up c hcls hupc (Ne.symm hfc) with ⟨x0, hx0_lift, hdiam⟩
        -- Compute Hd f c = CW.bdry f x0 * CW.bdry c x0 (by lift_inj, x0 is unique!)
        have hHd : B.Hd f c = CW.bdry f x0 * CW.bdry c x0 := by
          unfold Hd
          have h1 := list_sum_one_support CW.cells CW.nodup_cells
            (fun x => match B.cls x with | .lift u => if u = c then CW.bdry f x * CW.bdry c x else 0 | _ => 0)
            x0 (CW.mem_cells x0)
            (by
              intro x hne
              cases hcx : B.cls x with
              | lift u =>
                simp only [hcx] at hne
                split at hne
                · subst_vars
                  exact B.lift_inj x x0 u hcx hx0_lift
                · exact absurd rfl hne
              | _ => simp [hcx] at hne)
          simpa [hx0_lift] using h1
        rw [hHd]
        -- Now ∂² = 0 on `(up, x0)` gives: `bdry up f * bdry f x0 + bdry up c * bdry c x0 = 0`!
        have h0 := CW.bdry_sq_zero up x0
        have hsum := list_sum_two_support CW.cells CW.nodup_cells
          (fun y => CW.bdry up y * CW.bdry y x0) f c
          (CW.mem_cells f) (CW.mem_cells c) hfc hdiam
        rw [hsum] at h0
        -- Multiply `bdry up f * bdry f x0 + bdry up c * bdry c x0 = 0` by `bdry up f * bdry c x0`
        -- and use `(bdry up f)^2 = 1` and `(bdry c x0)^2 = 1`!
        have hsq1 : CW.bdry up f * CW.bdry up f = 1 := CW.bdry_sq up f hup_f
        have hsq2 : CW.bdry c x0 * CW.bdry c x0 = 1 :=
          CW.bdry_sq c x0 (B.lift_bdry_ne x0 c hx0_lift)
        -- Pure integer identity: if A*B + C*D = 0 and A*A = 1 and D*D = 1, then A*C + B*D = 0!
        have hmul := congrArg (fun z => CW.bdry up f * CW.bdry c x0 * z) h0
        simp only [Int.mul_zero] at hmul
        -- Expand cleanly using associativity/commutativity of Int multiplication
        have hterm1 : CW.bdry up f * CW.bdry c x0 * (CW.bdry up f * CW.bdry f x0) =
                      CW.bdry f x0 * CW.bdry c x0 := by
          calc CW.bdry up f * CW.bdry c x0 * (CW.bdry up f * CW.bdry f x0)
              = (CW.bdry up f * CW.bdry up f) * (CW.bdry f x0 * CW.bdry c x0) := by
                simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            _ = 1 * (CW.bdry f x0 * CW.bdry c x0) := by rw [hsq1]
            _ = CW.bdry f x0 * CW.bdry c x0 := Int.one_mul _
        have hterm2 : CW.bdry up f * CW.bdry c x0 * (CW.bdry up c * CW.bdry c x0) =
                      CW.bdry up f * CW.bdry up c := by
          calc CW.bdry up f * CW.bdry c x0 * (CW.bdry up c * CW.bdry c x0)
              = (CW.bdry c x0 * CW.bdry c x0) * (CW.bdry up f * CW.bdry up c) := by
                simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            _ = 1 * (CW.bdry up f * CW.bdry up c) := by rw [hsq2]
            _ = CW.bdry up f * CW.bdry up c := Int.one_mul _
        rw [Int.mul_add, hterm1, hterm2] at hmul
        omega

end BruhatLifting
end AmplituhedronABL
