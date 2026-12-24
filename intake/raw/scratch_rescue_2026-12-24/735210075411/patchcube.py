S='/private/tmp/claude-501/s/735210075411/scratchpad/'
g=open(S+'geo2.txt').read()
def r(a,b,n=1):
    global g
    assert g.count(a)==n,(a[:110],g.count(a)); g=g.replace(a,b)
T="  have c := fun y α γ => (continuous_r.char).comp (continuous_hol (N := N) (L := L) y α γ)\n  exact (c _ _ _).mul ((c _ _ _).mul ((c _ _ _).mul ((c _ _ _).mul (c _ _ _))))\n"
i=g.index(T); D="  have c := fun y α γ => r.continuous_char.comp (continuous_hol (N := N) (L := L) y α γ)\n  have d := fun y α γ => r.continuous_char.comp (continuous_hol (N := N) (L := L) y α γ).inv\n"
g=g[:i]+D+"  exact (c _ _ _).mul ((c _ _ _).mul ((c _ _ _).mul ((d _ _ _).mul (d _ _ _))))\n"+g[i+len(T):]
i=g.index(T); g=g[:i]+D+"  exact (c _ _ _).mul ((d _ _ _).mul ((d _ _ _).mul ((c _ _ _).mul (c _ _ _))))\n"+g[i+len(T):]
one="(F := fun _ : Unit => r) (fun _ _ h => absurd rfl h)"
r("cap_up hL hμν hμ hν x cG hG a a a a a",f"cap_up {one} hL hμν hμ hν x cG hG () () () () ()")
r("cap_down hL hμν hμ hν y cG hG a a a a a",f"cap_down {one} hL hμν hμ hν y cG hG () () () () ()")
g=g.replace("  rw [if_pos ⟨rfl, rfl, rfl, rfl⟩] at h\n  rw [← h]\n","  rw [if_pos ⟨rfl, rfl, rfl, rfl⟩] at h\n  refine Eq.trans ?_ h\n")
# levels of the reversed faces
r("""    (((levelFree_perp hν hσ (by rwa [shift_of_ne _ hμ.symm])).comp _).mul (((levelFree_perp hμ hσ (by rwa [shift_of_ne _ hν.symm])).comp _).mul
      ((levelFree_perp hν hσ hx).comp _))))

omit [NeZero L] in
theorem levelFree_tentDown {σ""","""    (((levelFree_perp hν hσ (by rwa [shift_of_ne _ hμ.symm])).comp _).mul (((levelFree_perp hμ hσ (by rwa [shift_of_ne _ hν.symm])).inv.comp _).mul
      ((levelFree_perp hν hσ hx).inv.comp _))))

omit [NeZero L] in
theorem levelFree_tentDown {σ""")
r("""  ((levelFree_perp hμ hν hx).comp _).mul (((levelFree_perp hμ hσ hx).comp _).mul
    (((levelFree_perp hν hσ (by rwa [shift_of_ne _ hμ.symm])).comp _)""","""  ((levelFree_perp hμ hν hx).comp _).mul (((levelFree_perp hμ hσ hx).inv.comp _).mul
    (((levelFree_perp hν hσ (by rwa [shift_of_ne _ hμ.symm])).inv.comp _)""")
r("""(((levelFree_side hμ hy hy').comp _).mul
    (((levelFree_side hν (by rwa [shift_of_ne _ hμ.symm]) (by rwa [shift_of_ne _ hμ.symm])).comp _)""","""(((levelFree_side hμ hy hy').inv.comp _).mul
    (((levelFree_side hν (by rwa [shift_of_ne _ hμ.symm]) (by rwa [shift_of_ne _ hμ.symm])).inv.comp _)""")
g=g.replace("(r.continuous_char).comp","r.continuous_char.comp")
import re
g=re.sub(r"have cc : ∀ a, Continuous fun U : LatticeConfig N L => r\.char \(plaquetteHolonomy U x μ ν\) := fun a => r\.continuous_char\.comp","have cc : ∀ r : Flux N, Continuous fun U : LatticeConfig N L => r.char (plaquetteHolonomy U x μ ν) := fun r => r.continuous_char.comp",g)
g=re.sub(r"have cu : ∀ a σ', .*\n","have cu : ∀ (r : Flux N) σ', Continuous (tentUp (L := L) r x μ ν σ') := fun r σ' => continuous_tentUp r x μ ν σ'\n",g)
g=re.sub(r"have cd : ∀ .*\n","have cd : ∀ (r : Flux N) (y' : LatticeSite L) σ', Continuous (tentDown r y' μ ν σ') := fun r y' σ' => continuous_tentDown r y' μ ν σ'\n",g)
b=g.index("end Cube")
g=g[:b]+'''/-- **Three cubes of one colour each end on a face that carries nothing.** On the 4D `SU(3)` lattice, one unit of colour through each of three of the four
cubes that meet at a face, and none through the fourth or the face: the integral over all links is `1/81³`. For `SU(2)` an odd number of units cannot
end like this (`RH.CubeGlue.triple`). -/
theorem three_cubes_baryon (hL : 3 ≤ L) {σ : Fin 4} (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hνρ : ν ≠ ρ) (hμσ : μ ≠ σ) (hνσ : ν ≠ σ) (hρσ : ρ ≠ σ)
    {x y : LatticeSite L} (hy : latticeShift y ρ = x) :
    ∫ U, tentUp (quark 3) x μ ν ρ U * (tentUp (quark 3) x μ ν σ U * tentDown (quark 3) y μ ν ρ U) ∂latticeHaar 3 L = 1 / 81 ^ 3 := by
  have h := four_cubes hL hμν hμρ hνρ hμσ hνσ hρσ (w := x - Pi.single σ 1) hy (sub_add_cancel x _) (f := fun _ => 1) continuous_const
    (quark 3) (quark 3) (quark 3) (vacuum 3)
  have e : ∀ U : LatticeConfig 3 L, tentDown (vacuum 3) (x - Pi.single σ 1) μ ν σ U = 1 := fun U => by simp only [tentDown, char_vacuum, mul_one]
  simp only [e, mul_one, char_vacuum, baryon] at h
  rw [h]
  show 1 / (((3 : ℕ) : ℂ) ^ 4 * ((3 : ℕ) : ℂ) ^ 4 * ((3 : ℕ) : ℂ) ^ 4 * ((1 : ℕ) : ℂ) ^ 4) = _
  norm_num

'''+g[b:]
p='Vendor/Whole/Dec23/CubeGlue/ColourCube.lean'
s=open(p).read(); mark="/-! ## The cube -/" if "/-! ## The cube -/" in s else "end RH.ColourGlue"
s=s[:s.index(mark)]+g.rstrip()+"\n\nend RH.ColourGlue\n"
open(p,'w').write(s)
