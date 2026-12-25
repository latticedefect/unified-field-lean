import Vendor.Whole.Dec24.WittEight.Neighbour
import Vendor.Whole.Dec24.PlaneJoins.IcosianStep

/-!
# The traced icosian neighbours are `E8`

`RH.PlaneJoins.IcosianStep` left open that the neighbour of the icosians at a prime `π` of `ℤ[φ]`, read under the trace, is
isometric to `E8`: its evenness and integrality are there (`trace_nbr_even`), its self-duality is not. Here:

* **`nbrA`**: the neighbour `nbrO icoK OK Lic π v` as a subgroup.
* **`toDot`**: `V = GK⁴` with the trace form `TB = re ∘ icoK` is `ℚ⁸` with `½ x · y`, and the icosians go onto `e8`
  (`toDot_Lic`); so the icosians are self-dual for the trace (`Lic_dual`).
* **`nbr_dual`**: the neighbour is self-dual for the trace. The step at `π` is an isometry from `neighbour ⊕ OK²` onto
  `Lic ⊕ OK²` (`image_stepK`, `formK_stepK`), and `Lic ⊕ OK²` is self-dual under the trace.
* **`trace_nbr_isom`**: for every `π ≠ 0` in `ℤ[φ]`, inert, ramified or split, under the hypotheses of `trace_step`, the
  traced neighbour is `E8` (`mordell_halfDot`), and a `ℚ`-linear isometry of the trace form carries it onto the icosians.
* **`nbr_two_isom`** (at `2`), **`nbr_five_isom`** (at `2 + ω`, of norm 5, with the neighbour also as `kneserL' TB Lic 5`).
-/

set_option autoImplicit false

namespace RH.WittEight

open Matrix RH.AbsoluteShtuka RH.PlaneJoins RH.PlaneJoins.IcosianStep RH.PlaneJoins.RingStep RH.PlaneJoins.FieldPlane

/-- The neighbour of the icosians at `π` along `v`, as a subgroup. -/
def nbrA (π : GK) (v : V) : AddSubgroup V where
  carrier := nbrO icoK OK Lic π v
  add_mem' := by
    rintro _ _ ⟨m, hm, ⟨j, hj, hmj⟩, k, hk, rfl⟩ ⟨m', hm', ⟨j', hj', hmj'⟩, k', hk', rfl⟩
    refine ⟨m + m', Lic.add_mem hm hm', ⟨j + j', OK.add_mem hj hj', ?_⟩, k + k', OK.add_mem hk hk', ?_⟩
    · rw [map_add, LinearMap.add_apply, hmj, hmj', mul_add]
    · rw [add_smul]; abel
  zero_mem' := ⟨0, Lic.zero_mem, ⟨0, OK.zero_mem, by simp⟩, 0, OK.zero_mem, by simp⟩
  neg_mem' := by
    rintro _ ⟨m, hm, ⟨j, hj, hmj⟩, k, hk, rfl⟩
    refine ⟨-m, Lic.neg_mem hm, ⟨-j, OK.neg_mem hj, ?_⟩, -k, OK.neg_mem hk, ?_⟩
    · rw [map_neg, LinearMap.neg_apply, hmj, mul_neg]
    · rw [neg_smul]; abel

theorem coe_nbrA (π : GK) (v : V) : (nbrA π v : Set V) = nbrO icoK OK Lic π v := rfl

/-! ## 1. The trace form is `½ x · y` on `ℚ⁸` -/

/-- The simple-root coordinates, as an equivalence. -/
def kappaE : V ≃ₗ[ℚ] (Fin 8 → ℚ) where
  toFun := kappa
  map_add' := kappa_add
  map_smul' := kappa_smul
  invFun := iotaQ
  left_inv := iota_kappa
  right_inv := kappa_iota

/-- `V` with the trace form onto `ℚ⁸` with `½ x · y`. -/
noncomputable def toDot : V ≃ₗ[ℚ] (Fin 8 → ℚ) := kappaE.trans cartanCoords.symm

theorem cartan_toDot (x : V) : cartanCoords (toDot x) = kappa x := cartanCoords.apply_symm_apply _

theorem toDot_form (x y : V) : halfDot 8 (toDot x) (toDot y) = TB x y := by
  rw [← cartanQ_cartanCoords, cartan_toDot, cartan_toDot, cartanQ_apply, cartanM, ← cartan_eq, ← re_icoK, iota_kappa,
    iota_kappa, TB_apply]

theorem toDot_mem {x : V} : toDot x ∈ e8 ↔ x ∈ Lic := by
  have h1 : toDot x ∈ e8 ↔ kappa x ∈ intLat := by
    rw [← map_e8_cartanCoords, ← cartan_toDot]
    exact ⟨fun h => AddSubgroup.mem_map_of_mem _ h, fun ⟨z, hz, h⟩ => cartanCoords.injective h ▸ hz⟩
  rw [h1, mem_Lic]
  constructor
  · rintro ⟨c, hc⟩ i
    exact ⟨c i, by rw [← hc]; rfl⟩
  · intro h
    choose c hc using h
    exact ⟨c, funext fun i => (hc i).symm⟩

/-- **The icosians with the trace form are `e8`.** -/
theorem toDot_Lic : Lic.map (toDot : V →+ (Fin 8 → ℚ)) = e8 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact toDot_mem.2 hy
  · intro hx
    exact ⟨toDot.symm x, toDot_mem.1 (by rwa [LinearEquiv.apply_symm_apply]), toDot.apply_symm_apply x⟩

/-- **The icosians are self-dual for the trace form.** -/
theorem Lic_dual {x : V} (hx : ∀ m ∈ Lic, ∃ z : ℤ, TB x m = z) : x ∈ Lic := by
  refine toDot_mem.1 (e8_dual_halfDot _ fun y hy => ?_)
  obtain ⟨m, rfl⟩ := toDot.surjective y
  rw [toDot_form]
  exact hx m (toDot_mem.1 hy)

/-! ## 2. The neighbour is self-dual -/

/-- **The neighbour is self-dual for the trace form**, through the step. -/
theorem nbr_dual {π : GK} (hπ : π ∈ OK) (hπ0 : π ≠ 0) {v y : V} (hv : v ∈ Lic) (hy : y ∈ Lic) {z t : GK}
    (hz : z ∈ OK) (ht : t ∈ OK) (hyv : icoK y v = 1 + π * t) (hvv : icoK v v = 2 * π ^ 2 * z) {x : V}
    (hx : ∀ n ∈ nbrA π v, ∃ k : ℤ, TB x n = k) : x ∈ nbrA π v := by
  have himg := image_stepK icoK_symm ic_lattice ic_integral ic_even hπ hπ0 hv hy hz ht hyv hvv
  set W := stepK icoK π v y (x, 0, 0) with hW
  have hWZ : ∀ Z ∈ plusO OK (Lic : Set V), ∃ k : ℤ, (formK icoK W Z).re = k := by
    intro Z hZ
    rw [← himg] at hZ
    obtain ⟨Y, hY, rfl⟩ := hZ
    obtain ⟨k, hk⟩ := hx Y.1 hY.1
    refine ⟨k, ?_⟩
    rw [hW, formK_stepK icoK icoK_symm hπ0, ← hk, TB_apply]
    simp [formK, RH.ZQSwitch.hypB]
  have hW1 : W.1 ∈ Lic := Lic_dual fun m hm => by
    obtain ⟨k, hk⟩ := hWZ (m, 0, 0) ⟨hm, OK.zero_mem, OK.zero_mem⟩
    refine ⟨k, ?_⟩
    rw [← hk, TB_apply]
    simp [formK, RH.ZQSwitch.hypB]
  have hre : ∀ a b : GK, a ∈ OK → b ∈ OK → ∃ k : ℤ, (W.2.1 * b + W.2.2 * a).re = k := fun a b ha hb => by
    obtain ⟨k, hk⟩ := hWZ (0, a, b) ⟨Lic.zero_mem, ha, hb⟩
    refine ⟨k, ?_⟩
    rw [← hk]
    simp [formK, RH.ZQSwitch.hypB]
  have hW2 : W.2.1 ∈ OK := by
    obtain ⟨a, ha⟩ := hre 0 1 OK.zero_mem OK.one_mem
    obtain ⟨b, hb⟩ := hre 0 om OK.zero_mem om_mem
    rw [mul_zero, add_zero, mul_one] at ha
    rw [mul_zero, add_zero, mul_comm, re_om_mul] at hb
    exact ⟨⟨a, ha⟩, b, hb⟩
  have hW3 : W.2.2 ∈ OK := by
    obtain ⟨a, ha⟩ := hre 1 0 OK.one_mem OK.zero_mem
    obtain ⟨b, hb⟩ := hre om 0 om_mem OK.zero_mem
    rw [mul_zero, zero_add, mul_one] at ha
    rw [mul_zero, zero_add, mul_comm, re_om_mul] at hb
    exact ⟨⟨a, ha⟩, b, hb⟩
  have hWm : W ∈ plusO OK (Lic : Set V) := ⟨hW1, hW2, hW3⟩
  rw [← himg] at hWm
  obtain ⟨Y, hY, hYW⟩ := hWm
  have hYX : Y = (x, 0, 0) := by
    rw [← stepKInv_stepK icoK hπ0 v y Y, hYW, hW, stepKInv_stepK icoK hπ0]
  have h := hY.1
  rw [hYX] at h
  exact h

/-! ## 3. The neighbour is `E8` -/

/-- **The traced icosian neighbour is `E8`, at every `π`.** Under the hypotheses of `trace_step`: a `ℚ`-linear equivalence
`φ` from `GK⁴` with the trace form to `ℚ⁸` with `½ x · y` carries the neighbour onto `e8`; and a `ℚ`-linear isometry `ψ` of
the trace form carries the neighbour onto the icosians. -/
theorem trace_nbr_isom {π : GK} (hπ : π ∈ OK) (hπ0 : π ≠ 0) {v y : V} (hv : v ∈ Lic) (hy : y ∈ Lic) {z t : GK}
    (hz : z ∈ OK) (ht : t ∈ OK) (hyv : icoK y v = 1 + π * t) (hvv : icoK v v = 2 * π ^ 2 * z) :
    (∃ φ : V ≃ₗ[ℚ] (Fin 8 → ℚ), (∀ a b, halfDot 8 (φ a) (φ b) = TB a b) ∧
        φ '' nbrO icoK OK Lic π v = (e8 : Set (Fin 8 → ℚ))) ∧
      ∃ ψ : V ≃ₗ[ℚ] V, (∀ a b, TB (ψ a) (ψ b) = TB a b) ∧ ψ '' nbrO icoK OK Lic π v = (Lic : Set V) := by
  have hev := fun {x x' : V} => trace_nbr_even hπ hπ0 hv hy hz ht hyv hvv (x := x) (x' := x')
  obtain ⟨g, hg, hgA⟩ := mordell_halfDot (A := (nbrA π v).map (toDot : V →+ (Fin 8 → ℚ)))
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨n, hn⟩ := (hev ha hb).1
      exact ⟨n, (toDot_form a b).trans hn⟩)
    (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨n, hn⟩ := (hev ha ha).2
      exact ⟨n, (toDot_form a a).trans hn⟩)
    (fun x hx => by
      obtain ⟨a, rfl⟩ := toDot.surjective x
      refine AddSubgroup.mem_map_of_mem _ (nbr_dual hπ hπ0 hv hy hz ht hyv hvv fun n hn => ?_)
      obtain ⟨k, hk⟩ := hx _ (AddSubgroup.mem_map_of_mem _ hn)
      exact ⟨k, (toDot_form a n).symm.trans hk⟩)
  have hφ : ∀ a b, halfDot 8 ((toDot.trans g) a) ((toDot.trans g) b) = TB a b := fun a b => by
    rw [← toDot_form, halfDot_apply, halfDot_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply, hg]
  have himg : (toDot.trans g) '' nbrO icoK OK Lic π v = (e8 : Set (Fin 8 → ℚ)) := by
    rw [hgA, ← coe_nbrA, AddSubgroup.coe_map, AddSubgroup.coe_map, Set.image_image]
    rfl
  refine ⟨⟨toDot.trans g, hφ, himg⟩, (toDot.trans g).trans toDot.symm, fun a b => ?_, ?_⟩
  · rw [← toDot_form]
    show halfDot 8 (toDot (toDot.symm ((toDot.trans g) a))) (toDot (toDot.symm ((toDot.trans g) b))) = TB a b
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hφ]
  · have h : ((toDot.trans g).trans toDot.symm : V → V) = toDot.symm ∘ (toDot.trans g) := rfl
    rw [h, Set.image_comp, himg]
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact toDot_mem.1 (by rw [LinearEquiv.apply_symm_apply]; exact hw)
    · intro hx
      exact ⟨toDot x, toDot_mem.2 hx, toDot.symm_apply_apply x⟩

/-- **The traced neighbour of the icosians at `2` is `E8`** (`trace_step_two`, `nbr_two_eq`). -/
theorem nbr_two_isom :
    (∃ φ : V ≃ₗ[ℚ] (Fin 8 → ℚ), (∀ a b, halfDot 8 (φ a) (φ b) = TB a b) ∧
        φ '' nbrO icoK OK Lic 2 vI = (e8 : Set (Fin 8 → ℚ))) ∧
      ∃ ψ : V ≃ₗ[ℚ] V, (∀ a b, TB (ψ a) (ψ b) = TB a b) ∧ ψ '' nbrO icoK OK Lic 2 vI = (Lic : Set V) :=
  trace_nbr_isom two_mem two_ne_zero ⟨wV, rfl⟩ ⟨wY, rfl⟩ ⟨⟨1, by simp⟩, 1, by simp⟩ ⟨⟨-2, by simp⟩, -1, by simp⟩
    icoK_yI icoK_vI

/-- **The traced neighbour of the icosians at `π = 2 + ω`, of norm 5, is `E8`**, and it is Kneser's `5`-neighbour of `E8`
(`split_step_five`). -/
theorem nbr_five_isom :
    (∃ φ : V ≃ₗ[ℚ] (Fin 8 → ℚ), (∀ a b, halfDot 8 (φ a) (φ b) = TB a b) ∧
        (kneserL' TB Lic 5 (star piP • vP)).map (φ : V →+ (Fin 8 → ℚ)) = e8) ∧
      ∃ ψ : V ≃ₗ[ℚ] V, (∀ a b, TB (ψ a) (ψ b) = TB a b) ∧
        (kneserL' TB Lic 5 (star piP • vP)).map (ψ : V →+ V) = Lic := by
  have hK := split_step_five.2.2.2.2.1
  obtain ⟨⟨φ, hφ, h1⟩, ψ, hψ, h2⟩ := trace_nbr_isom (v := vP) (y := yP) piP_mem piP_ne ⟨wP, rfl⟩
    ⟨wQ, rfl⟩ (z := ⟨2, -1⟩) (t := ⟨0, -1⟩) ⟨⟨2, by simp⟩, -1, by simp⟩ ⟨⟨0, by simp⟩, -1, by simp⟩ icoK_yP icoK_vP
  rw [← hK] at h1 h2
  exact ⟨⟨φ, hφ, SetLike.coe_injective h1⟩, ψ, hψ, SetLike.coe_injective h2⟩

end RH.WittEight

#print axioms RH.WittEight.coe_nbrA
#print axioms RH.WittEight.cartan_toDot
#print axioms RH.WittEight.toDot_form
#print axioms RH.WittEight.toDot_mem
#print axioms RH.WittEight.toDot_Lic
#print axioms RH.WittEight.Lic_dual
#print axioms RH.WittEight.nbr_dual
#print axioms RH.WittEight.trace_nbr_isom
#print axioms RH.WittEight.nbr_two_isom
#print axioms RH.WittEight.nbr_five_isom
