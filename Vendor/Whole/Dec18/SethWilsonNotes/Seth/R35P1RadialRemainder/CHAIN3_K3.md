# Third-link response K₃: exact chord form, a positive V⊥ block, one missing inequality

Status: PAPER (not Lean-checked, no numerics). β > 0. Answer: (c). One exact sympy identity check (end of Proof).
Dup gate (/usr/bin/grep, four patterns): on this object only CHAIN3.md and CHECKPOINT.md:31 (same lane, open item).
LEAD_NOTE.md:2261 and j32-s1-transverse-cell/NOTE.md:8 ("shared middle link" of an open 2×1 rectangle) and the
"anisotrop" hits (j45/j46 momentum anisotropy, T3 twisted cells, Lean specs) are other objects. Nothing reused.

## Setting

CHAIN3 notation. A₁ := Y₁, A₃ := R₂Y₃ (|A_i| ≤ 5), V := span(A₁, Y₂, A₃), m := dim V ≤ 3, P_⊥ := projection on V⊥
(dim V⊥ = 4 − m ≥ 1). H(RY) = RH(Y) and Haar invariance give E[R₂S₃ | S₂] = H(A₃ + S₂), and S₂ has the law

    μ(dS) ∝ exp(β⟨Y₂,S⟩) 𝒵(A₁+S) 𝒵(A₃+S) dS   on S³.

K̂ := R₂K₃ = Cov(R₂S₃, U₁) = Cov_μ(F₃, F₁), F_i(S) := H(A_i + S). CHAIN3's "tr K₃" (frame R₂S₃ ↔ S₂) is tr K̂;
|K₃N| = |K̂N| for every N. On S³: r_i² = |A_i+S|² = |A_i|² + 1 + 2z_i, z_i := ⟨A_i,S⟩, and F_i = g_i (A_i + S),
g_i := u(βr_i)/r_i. INCR V1: u increasing, u(κ)/κ decreasing, strictly since I₂² > I₁I₃ for κ > 0 (strict
Turán, Thiruvenkatachar–Nanjundiah 1951; used only for uniqueness in R3). So g_i is a decreasing
function of z_i, r_i g_i = u(βr_i) is increasing in z_i, and u(6β)/6 ≤ g_i ≤ β/4 (r_i ≤ 6).
Two copies S, S̃ iid μ: Δ := S − S̃, S̄ := (S+S̃)/2, Ȳ_i := A_i + S̄, n̄_i := Ȳ_i/|Ȳ_i|, ḡ_i := (g_i + g̃_i)/2.
ℓ_N := ⟨S,N⟩. Constant: κ_β := u(6β)² / (36(4 + 7β))  (about 1/(252β) for large β).

## Result: (c)

(R1) [PROV] Exact chord form. d_i := F_i(S) − F_i(S̃) = ḡ_i (I − ρ_i n̄_i n̄_iᵀ) Δ with a pair-dependent scalar
     ρ_i ∈ [0,1] (the exact chord version of CHAIN3's 1 − ε_i). Hence
         tr K̂ = ½ E⊗E[ ḡ₁ḡ₃ Δᵀ sym((I − ρ₁n̄₁n̄₁ᵀ)(I − ρ₃n̄₃n̄₃ᵀ)) Δ ],
         ⟨d₁,d₃⟩ ≥ ḡ₁ḡ₃ ( |Δ|² − (9/8)|ΠΔ|² )  pointwise,   Π := projection on span(n̄₁, n̄₃).
     The constant −1/8 of the form cannot be improved (approached as ρ₁, ρ₃ → 1, ⟨n̄₁,n̄₃⟩ = ±1/2).
(R2) [PROV] Positive block, uniform. K̂ maps V to V and V⊥ to V⊥; on V⊥, K̂N = k_N N with
     k_N = E_μ[g₁g₃ ℓ_N²] ≥ κ_β for every unit N ∈ V⊥. Consequently, for every exterior and every unit N,
         |K₃N| ≥ κ_β |P_⊥N|,      tr K̂ = tr(K̂|_V) + Σ_{ONB of V⊥} k_N,   the last sum ≥ (4 − m) κ_β.
     So K₃N ≠ 0 whenever N ∉ V = span(Y₁, Y₂, R₂Y₃); (b) with N ∉ V is excluded.
(R3) [PROV] Modes of the middle link. log(dμ/dS) = W(P_V S) with W concave on the unit ball B_V. Every local
     maximiser of the density of μ on S³ is global, and the maximiser set is {x* + w : w ∈ V⊥, |w|² = 1 − |x*|²}
     for a single x* ∈ B_V (a point if |x*| = 1, else a round sphere in x* + V⊥). Frustration (|x*| < 1) and
     multimodality of the middle link therefore occur only along V⊥, where K̂ acts as k_N > 0.
(R4) [PROV] If Y₁ = 0 (or Y₃ = 0): tr K̂ ≥ u(β) c (4 − m)/(4 + 7β) > 0, c of INCR V1 with R = 6.
(R5) [PROV] Conditional bound. If, for some θ < 8/9 uniform in the exterior,
         (AN)   E⊗E[ ḡ₁ḡ₃ |ΠΔ|² ]  ≤  θ · E⊗E[ ḡ₁ḡ₃ |Δ|² ],
     then  tr K̂ ≥ (1 − 9θ/8)(4 − m) κ_β  for every admissible exterior.

The missing statement is (AN): a weighted chord-anisotropy bound for the law of the middle link, in the
pair-dependent plane spanned by the two radial axes. It involves only μ and the scalar weights ḡ_i. CONJECTURAL.
Local evidence only (Gaussian picture, not bounds): θ ≤ (m − 1)/3 ≤ 2/3 when |x*| = 1 (see L below); when
|x*| < 1, a pair on the mode set has Δ ⊥ V, S̄ ∈ V ⊕ ℝ(w + w̃) and ⟨Δ, w + w̃⟩ = 0, so ΠΔ = 0 there.

L. [DEMOTED: CHAIN3's anisotropy condition] Local picture (Gaussian, |x*| = 1, NOT a bound). The precision on
T = S₀^⊥ is β(|Ȳ|P_T − P_T(DH₁ + DH₃)P_T), Ȳ = CHAIN3's mean field (not Ȳ_i). With n₁, n₃ ∈ V, DH_i = a_i on
V⊥ and vᵀDH_i v ≤ a_i (unit v), so V⊥ ⊂ T is the eigenspace of LARGEST variance σ_⊥². R1, ρ_i = 1 − ε_i:
    tr K̂ ≈ tr(Σ sym(M₁M₃)) ≥ a₁a₃ σ_⊥² ((4 − m) − (m − 1)/8) > 0     with no anisotropy hypothesis.
CHAIN3's "positive if anisotropy < 9" and "anisotropy unbounded when |Ȳ| ≤ a₁ + a₃" are superseded: the large
variance sits in V⊥, the good block. The anisotropy that matters is the one in (AN).

## Proof

P1 (R1). Algebra (checked): F_i(S) − F_i(S̃) = (g_i − g̃_i) Ȳ_i + ḡ_i Δ. Write g_i − g̃_i = −γ_i δ_i, δ_i := ⟨A_i,Δ⟩
= z_i − z̃_i, γ_i ≥ 0 the chord slope of −g_i in z_i. Since |S| = |S̃| = 1, ⟨S̄,Δ⟩ = 0, so δ_i = ⟨Ȳ_i,Δ⟩ and
d_i = ḡ_iΔ − γ_i|Ȳ_i|² n̄_i⟨n̄_i,Δ⟩: ρ_i := γ_i|Ȳ_i|²/ḡ_i ≥ 0 (ρ_i := 0 if δ_i = 0 or Ȳ_i = 0).
ρ_i ≤ 1: put t = r_i², t̃ = r̃_i² (WLOG t > t̃), G(t) := g_i. Then γ_i = 2(G(t̃) − G(t))/(t − t̃) and
|Ȳ_i| ≤ (|A_i+S| + |A_i+S̃|)/2 = (√t + √t̃)/2. So ρ_i ≤ 1 follows from
    (G(t̃) − G(t))(√t + √t̃) ≤ (G(t) + G(t̃))(√t − √t̃)   ⟺   G(t)√t ≥ G(t̃)√t̃   ⟺   u(β√t) ≥ u(β√t̃).
Form: with P_i := n̄_in̄_iᵀ, (I − ρ₁P₁)(I − ρ₃P₃) is the identity on span(n̄₁,n̄₃)^⊥ and preserves the plane, so the
sym form splits. On the plane, q = 1 − ρ₁c₁² − ρ₃c₃² + ρ₁ρ₃ c c₁c₃ (c_i = ⟨n̄_i,Δ̂⟩, c = ⟨n̄₁,n̄₃⟩) is affine in
each ρ_i, so min over [0,1]² is at a vertex: (0,0) gives 1, (1,0) and (0,1) give 1 − c_i² ≥ 0, (1,1) gives
eigenvalues c(c ± 1)/2 ≥ −1/8. Hence the form is ≥ |Δ − ΠΔ|² − |ΠΔ|²/8, which is the claim.

P2 (R2). For a unit N ∈ V⊥ the reflection R_N S = S − 2ℓ_N N fixes P_V S, hence μ (its density depends on P_VS
only), every z_i and g_i. ⟨F_i,N⟩ = g_i ℓ_N is R_N-odd, while P_V F_i = g_i(A_i + P_VS) and ⟨F_i,N'⟩ for N' ⊥ N,
N, N' ∈ V⊥, are R_N-even. Odd functions have mean 0 and odd × even has mean 0, so all mixed V/V⊥ and N/N'
entries of K̂ vanish and K̂N = E[g₁g₃ℓ_N(A₃ + S)] = E[g₁g₃ℓ_N²] N. Then |K̂N|² = |K̂P_VN|² + |K̂P_⊥N|².
Stein on S³ (closed manifold, Δℓ_N = −3ℓ_N, |∇ℓ_N|² = 1 − ℓ_N²): with G' := β(Y₂ + g₁A₁ + g₃A₃) ∈ V, the tangential
gradient of log(dμ/dS) is P_T G' (the ambient gradient β(Y₂ + F₁ + F₃) differs from G' by β(g₁+g₃)S, normal), and
⟨P_TG', N − ℓ_N S⟩ = −ℓ_N⟨G',S⟩. Integrating ⟨∇ℓ_N, ∇ℓ_N⟩ by parts against μ:
    E_μ[ ℓ_N² (4 + ⟨G',S⟩) ] = 1.
⟨F_i,S⟩ = g_i(z_i + 1) ≤ |F_i| ≤ 1 gives g_iz_i ≤ 1, so ⟨G',S⟩ ≤ β(|Y₂| + 2) ≤ 7β and E ℓ_N² ≥ 1/(4 + 7β).
With g_i ≥ u(6β)/6: k_N ≥ κ_β.

P3 (R3). Let Z₀(κ) be 𝒵 at β|Y| = κ and ψ(t) := log Z₀(√t). (log Z₀)' = u, so ψ'(t) = u(√t)/(2√t) > 0, strictly
decreasing: ψ is strictly concave and increasing. On S³, log 𝒵(A_i + S) = ψ(β²(|A_i|² + 1 + 2⟨A_i, P_VS⟩)), so
log(dμ/dS) = W(P_VS), W(x) := β⟨Y₂,x⟩ + Σ_i ψ(β²(|A_i|² + 1 + 2⟨A_i,x⟩)), concave on B_V (arguments ≥ (|A_i|−1)²).
Along t ∈ V, t ≠ 0: W is strictly concave if ⟨A₁,t⟩ ≠ 0 or ⟨A₃,t⟩ ≠ 0, otherwise affine with slope β⟨Y₂,t⟩ ≠ 0
(else t ∈ V ∩ V⊥). So W is constant on no segment and argmax_{B_V} W = {x*}. Since m ≤ 3, x ↦ x + √(1−|x|²)N₀
(N₀ ∈ V⊥ unit) is a continuous section of P_V: S³ → B_V through any S₀ = x₀ + |w₀|N₀. A local maximum of W∘P_V at
S₀ is therefore a local maximum of W at x₀ on B_V, hence global, so x₀ = x*; conversely every S with P_VS = x*
attains the maximum.

P4 (R4). A₁ = 0 gives r₁ = 1 and F₁ = u(β)S, so tr K̂ = u(β) · ½E⊗E⟨d₃, Δ⟩ ≥ u(β) c · tr Cov_μ(S), by DH ≥ c on
|Y| ≤ 6 (INCR V1, the link-2 argument of CHAIN3); tr Cov_μ(S) ≥ Σ_{ONB of V⊥} E ℓ_N² ≥ (4 − m)/(4 + 7β) by P2.

P5 (R5). By R1, tr K̂ ≥ ½E⊗E[ḡ₁ḡ₃(|Δ|² − (9/8)|ΠΔ|²)] ≥ ½(1 − 9θ/8) E⊗E[ḡ₁ḡ₃|Δ|²]
≥ (1 − 9θ/8)(u(6β)/6)² tr Cov_μ(S) ≥ (1 − 9θ/8)(4 − m)κ_β, using ½E⊗E|Δ|² = tr Cov_μ(S) and P4's last step.

L (local only). If |x*| = 1 then S₀ = x* ∈ V, V⊥ ⊂ T, n_i ∝ A_i + S₀ ∈ V; Σ is block diagonal for V⊥ ⊕ (T∩V)
(dim m − 1), sym(M₁M₃) = a₁a₃ on V⊥ and ≥ −a₁a₃/8 on T∩V by P1, and each T∩V variance ≤ σ_⊥². This gives the
displayed inequality and θ = E|ΠΔ|²/E|Δ|² ≤ (m − 1)σ_⊥²/((m − 1)σ_⊥² + (4 − m)σ_⊥²) = (m − 1)/3.

Exact check run (sympy, symbols only, no floats; script k3_exact_checks.py in the session scratchpad, not stored
here): the chord identity of P1 with γδ = −(g − g̃); ⟨Δ,S̄⟩ = (|S|² − |S̃|²)/2; the ρ ≤ 1 reduction identity
(G+G̃)(√t−√t̃) − (G̃−G)(√t+√t̃) = 2(G√t − G̃√t̃); eigenvalues c(c ± 1)/2 of sym((I−P₁)(I−P₃)) in the plane and
min c(c−1)/2 = −1/8; q affine in ρ₁, ρ₃. All True.

## Controls

U(1) (S¹ ⊂ ℝ², u = I₁/I₀). R1 holds verbatim: it needs only u increasing and u(κ)/κ nonincreasing (for I₁/I₀
from Amos' 1974 lower bound I₁/I₀ ≥ κ/(1 + √(1+κ²))), and the −1/8 bound is planar. R2, R3, R4's lower bound and
R5's constant have no content: V = ℝ² generically, V⊥ = 0, and P_V(S¹) is the circle, not the disc, so two
maximisers may differ inside V. For U(1), (AN) with a positive right side is the whole problem. Not decided.
5D SU(2) (8 staples per link, |Y_i| ≤ 7, r_i ≤ 8): R1–R5 and L hold with κ_β replaced by u(8β)²/(64(4 + 9β)) and
c taken with R = 8. The one SU(2)-specific input is dim V ≤ 3 < 4: the link sphere's ambient space exceeds the
number of exterior fields on the chain (true for any O(n) link sphere with n ≥ 4, false for U(1)).

## Not done

- (AN) is not proved. I found no exterior violating it and none with tr K₃ ≤ 0; (b) is not decided.
- No lower bound for |K₃N| with N ∈ V. In particular, along the radial axis of U₁ the local response is O(ε₁),
  and whether K̂|_V can be singular for some exterior is open.
- L is a Gaussian local computation, not an estimate. Constants are not sharp (κ_β ~ 1/(252β)).
- One chain, fixed exterior: a local estimate, not mass-gap progress. No Lean. SHA256SUMS not touched.
