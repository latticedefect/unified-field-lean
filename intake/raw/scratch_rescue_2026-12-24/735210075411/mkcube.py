import re
S='/private/tmp/claude-501/s/735210075411/scratchpad/'
g=open(S+'geo.txt').read()
P='plaquetteHolonomy U '
def rr(t,a,b,n=1):
    assert t.count(a)==n,(a[:100],t.count(a)); return t.replace(a,b)
i=g.index("/-- **The top of a cube glues"); j=g.index("/-- **The holonomy of one face"); k=g.index("/-- **The six faces of a cube carry"); l=g.index("/-! ## Cubes that share a face -/")
caps=g[i:j]; haar=g[j:k]
def common(t):
    t=t.replace('LatticeConfig 2 L','LatticeConfig N L').replace('latticeHaar 2 L','latticeHaar N L').replace('sunHaar 2','sunHaar N').replace('SUN 2','SUN N').replace('(N := 2)','(N := N)').replace('→ ℝ','→ ℂ')
    t=t.replace('(a a₁ a₂ a₃ a₄ : ℕ)','(a a₁ a₂ a₃ a₄ : ι)').replace('((a : ℝ) + 1) ^ 4','((F a).dim : ℂ) ^ 4')
    t=re.sub(r'chiK (a[₁₂₃₄]?) ',r'(F \1).char ',t)
    return t
caps=common(caps)
up,down=caps.split("/-- **The bottom of a cube glues onto its top.**"); down="/-- **The bottom of a cube glues onto its top.**"+down
inv=lambda s:s+'⁻¹'
# statements
up=rr(up,"(F a₃).char (plaquetteHolonomy U (latticeShift x ν) μ ρ) * ((F a₄).char (plaquetteHolonomy U x ν ρ) * G U)","(F a₃).char (plaquetteHolonomy U (latticeShift x ν) μ ρ)⁻¹ * ((F a₄).char (plaquetteHolonomy U x ν ρ)⁻¹ * G U)")
down=rr(down,"(F a₁).char (plaquetteHolonomy U x μ ρ) * ((F a₂).char (plaquetteHolonomy U (latticeShift x μ) ν ρ)","(F a₁).char (plaquetteHolonomy U x μ ρ)⁻¹ * ((F a₂).char (plaquetteHolonomy U (latticeShift x μ) ν ρ)⁻¹")
for t in ('up','down'):
    v=globals()[t]
    v=v.replace("(hL : 2 ≤ L)","(hF : Family F) (hL : 2 ≤ L)",1).replace("have key := cap ","have key := cap hF ").replace("chiK_conj a","← Flux.char_conj (F a)").replace("← ← Flux","← Flux")
    globals()[t]=v
a=up.index("  have side :"); b=up.index("  have base :")
up=up[:a]+"""  have side : ∀ (k : ι) (A B C D : SUN N), (F k).char (A * B * C⁻¹ * D⁻¹) = (F k).char (C⁻¹ * (D⁻¹ * A * B)) := fun k A B C D => by
    rw [mul_assoc (A * B), Flux.char_mul_comm]; congr 1; group
  have back : ∀ (k : ι) (A B C D : SUN N), (F k).char (A * B * C⁻¹ * D⁻¹)⁻¹ = (F k).char (C * (D⁻¹ * A * B)⁻¹) := fun k A B C D => by
    rw [show (A * B * C⁻¹ * D⁻¹)⁻¹ = D * (C * B⁻¹ * A⁻¹) by group, Flux.char_mul_comm]; congr 1; group
"""+up[b:]
up=rr(up,"side a₁, side a₂, side a₃, side a₄","side a₁, side a₂, back a₃, back a₄")
a=down.index("  have side :"); b=down.index("  have base :")
down=down[:a]+"""  have side : ∀ (k : ι) (A B C D : SUN N), (F k).char (A * B * C⁻¹ * D⁻¹) = (F k).char (A * (D * C * B⁻¹)⁻¹) := fun k A B C D => by congr 1; group
  have back : ∀ (k : ι) (A B C D : SUN N), (F k).char (A * B * C⁻¹ * D⁻¹)⁻¹ = (F k).char (A⁻¹ * (D * C * B⁻¹)) := fun k A B C D => by
    rw [show (A * B * C⁻¹ * D⁻¹)⁻¹ = D * C * B⁻¹ * A⁻¹ by group, Flux.char_mul_comm]
"""+down[b:]
down=rr(down,"side a₁, side a₂, side a₃, side a₄","back a₁, back a₂, side a₃, side a₄")
up=up.replace("flux `a`, and become `χ_a` of the bottom `(x; μ, ν)` over `(a + 1)⁴`.","flux `a`, and become `χ_a` of the bottom `(x; μ, ν)` over `(dim a)⁴`. Two of the sides are read the other way round.")
haar=common(haar)
E1="omit [DecidableEq ι] in\n"
head="/-! ## The cube -/\n\nsection Cube\n\nvariable {μ ν ρ : Fin 4}\n\n"
cube='''omit [NeZero L] in
/-- **Orthogonality on one face.** -/
theorem orthogonal (hF : Family F) (a c : ι) : ∫ g, (F a).char g * (F c).char g⁻¹ ∂sunHaar N = if a = c then 1 else 0 := by
  have h := glue_link hF a c 1 1
  simp only [mul_one, Flux.char_one, div_self (F c).dim_ne] at h
  exact h

/-- **The six faces of a cube carry one colour flux.** Read outwards all round, the integral over all links of the characters of the six faces is
`1/(dim a)⁴` when the six fluxes are equal to `a`, and zero otherwise. -/
theorem cube_colour (hF : Family F) (hL : 2 ≤ L) (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (x : LatticeSite L) (a a₁ a₂ a₃ a₄ c : ι) :
    ∫ U, (F a).char (plaquetteHolonomy U (latticeShift x ρ) μ ν) * ((F a₁).char (plaquetteHolonomy U x μ ρ)
        * ((F a₂).char (plaquetteHolonomy U (latticeShift x μ) ν ρ) * ((F a₃).char (plaquetteHolonomy U (latticeShift x ν) μ ρ)⁻¹
          * ((F a₄).char (plaquetteHolonomy U x ν ρ)⁻¹ * (F c).char (plaquetteHolonomy U x μ ν)⁻¹)))) ∂latticeHaar N L
      = if (a = a₁ ∧ a = a₂ ∧ a = a₃ ∧ a = a₄) ∧ a = c then 1 / ((F a).dim : ℂ) ^ 4 else 0 := by
  have h1 : x ρ ≠ x ρ + 1 := fun h => one_ne hL (by simpa using h)
  rw [cap_up hF hL hμν hμ hν x (G := fun U => (F c).char (plaquetteHolonomy U x μ ν)⁻¹) ((F c).continuous_char.comp (continuous_hol x μ ν).inv)
    ((levelFree_perp hμ hν h1).inv.comp (F c).char) a a₁ a₂ a₃ a₄,
    face_haar hL hμν x (f := fun g => (F a).char g * (F c).char g⁻¹) ((F a).continuous_char.mul ((F c).continuous_char.comp continuous_inv)),
    orthogonal hF]
  by_cases h : a = a₁ ∧ a = a₂ ∧ a = a₃ ∧ a = a₄
  · rw [if_pos h]
    by_cases h' : a = c
    · rw [if_pos h', if_pos ⟨h, h'⟩]
    · rw [if_neg h', if_neg fun e => h' e.2, zero_div]
  · rw [if_neg h, if_neg fun e => h e.1]

/-- **The cube in the colour group.** With no flux (`0`), colour (`1`) or anticolour (`2`) on each face of a cube of the 4D `SU(3)` lattice, read
outwards all round: `1` for no flux, `1/81` for one unit of colour or of anticolour all round, zero otherwise. -/
theorem colour_cube (hL : 2 ≤ L) (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (x : LatticeSite L) (a a₁ a₂ a₃ a₄ c : Fin 3) :
    ∫ U, (colours a).char (plaquetteHolonomy U (latticeShift x ρ) μ ν) * ((colours a₁).char (plaquetteHolonomy U x μ ρ)
        * ((colours a₂).char (plaquetteHolonomy U (latticeShift x μ) ν ρ) * ((colours a₃).char (plaquetteHolonomy U (latticeShift x ν) μ ρ)⁻¹
          * ((colours a₄).char (plaquetteHolonomy U x ν ρ)⁻¹ * (colours c).char (plaquetteHolonomy U x μ ν)⁻¹)))) ∂latticeHaar 3 L
      = if (a = a₁ ∧ a = a₂ ∧ a = a₃ ∧ a = a₄) ∧ a = c then (if a = 0 then 1 else 1 / 81) else 0 := by
  rw [cube_colour colours_apart hL hμν hμ hν x]
  refine if_congr Iff.rfl ?_ rfl
  fin_cases a
  · show 1 / ((1 : ℕ) : ℂ) ^ 4 = _; norm_num
  · show 1 / ((3 : ℕ) : ℂ) ^ 4 = _; norm_num
  · show 1 / ((3 : ℕ) : ℂ) ^ 4 = _; norm_num

'''
f=g[l:]
f=f.replace('LatticeConfig 2 L','LatticeConfig N L').replace('latticeHaar 2 L','latticeHaar N L').replace('sunHaar 2','sunHaar N').replace('SUN 2','SUN N').replace('(N := 2)','(N := N)').replace('→ ℝ','→ ℂ').replace('(U : LatticeConfig N L) : ℝ','(U : LatticeConfig N L) : ℂ')
f=f.replace('(a : ℕ)','(r : Flux N)').replace('tentUp a ','tentUp r ').replace('tentDown a ','tentDown r ').replace('chiK a ','r.char ').replace('chiK a)','r.char)').replace('((a : ℝ) + 1) ^ 4','(r.dim : ℂ) ^ 4').replace('(continuous_chiK a)','r.continuous_char')
f=f.replace('Flux `a`','Flux `r`')
f=re.sub(r'\(continuous_chiK a([₁₂₃₄])\)',r'r\1.continuous_char',f)
f=re.sub(r'chiK a([₁₂₃₄]) ',r'r\1.char ',f); f=re.sub(r'\(chiK a([₁₂₃₄])\)',r'(r\1.char)',f)
f=f.replace('(a₁ a₂ a₃ a₄ : ℕ)','(r₁ r₂ r₃ r₄ : Flux N)')
for x in '₁₂₃₄': f=f.replace(f'((a{x} : ℝ) + 1) ^ 4',f'(r{x}.dim : ℂ) ^ 4').replace(f'a{x}',f'r{x}').replace(f'(r{x}.char)',f'r{x}.char')
# orientation of the tents
f=rr(f,"""  r.char (plaquetteHolonomy U (latticeShift x ρ) μ ν) * (r.char (plaquetteHolonomy U x μ ρ) * (r.char (plaquetteHolonomy U (latticeShift x μ) ν ρ)
    * (r.char (plaquetteHolonomy U (latticeShift x ν) μ ρ) * r.char (plaquetteHolonomy U x ν ρ))))""","""  r.char (plaquetteHolonomy U (latticeShift x ρ) μ ν) * (r.char (plaquetteHolonomy U x μ ρ) * (r.char (plaquetteHolonomy U (latticeShift x μ) ν ρ)
    * (r.char (plaquetteHolonomy U (latticeShift x ν) μ ρ)⁻¹ * r.char (plaquetteHolonomy U x ν ρ)⁻¹)))""")
f=rr(f,"""  r.char (plaquetteHolonomy U y μ ν) * (r.char (plaquetteHolonomy U y μ ρ) * (r.char (plaquetteHolonomy U (latticeShift y μ) ν ρ)
""","""  r.char (plaquetteHolonomy U y μ ν) * (r.char (plaquetteHolonomy U y μ ρ)⁻¹ * (r.char (plaquetteHolonomy U (latticeShift y μ) ν ρ)⁻¹
""")
open(S+'geo2.txt','w').write(head+up+down+haar+cube+f)
