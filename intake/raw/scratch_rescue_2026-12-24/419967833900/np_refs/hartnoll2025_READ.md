# Hartnoll–Yang — *The Conformal Primon Gas at the End of Time*

**arXiv:2502.02661v2 (7 Jun 2025), JHEP 07(2025)281. Sean A. Hartnoll, Ming Yang (DAMTP, Cambridge).**

> EQUATION-COMPLETE READ (2026-05-31) from the **PDF** (the auto-converted `.md` dropped every displayed
> equation). Read in full: §1 intro (pp.3–4), §2 BKL→waveforms (pp.5–7), §3 L-functions (pp.8–9), §6 primon
> gas (pp.20–27), §7 future/adelic (pp.28–31). §4 (CQM/principal series) and §5 (zeros↔coefficients) summarized
> from the intro + §3. Equation numbers match the paper. **This is the paper Theorem 1.6.K (Ch5 §5.5.5) identifies
> with B₂(167)'s Ihara zeta.**

## 0. The result (abstract, verbatim sense)
BKL dynamics of gravity near a spacelike singularity maps, **at each spatial point separately**, onto a particle
bouncing in **half the fundamental domain of the modular group**. Semiclassical quantisation = a **conformal
quantum mechanics (CQM)** whose states are constrained **modular invariant**. Each state defines an **odd
automorphic L-function**; in the dilatation-eigenstate basis the wavefunction φ(t) ∝ L(½+it) along the critical
axis, **vanishing at the nontrivial zeros**. Along the positive real axis, L(s) = the **partition function of a
gas of non-interacting charged oscillators labelled by primes** (Julia's primon gas, generalised). Averaging
log Z over the chemical potentials yields the **Witten index of a fermionic primon gas**.

## 1. Gravity → automorphic waveform (§2)
- Iwasawa 3-metric (1): ds²₃ = e^{−2β₁}θ₁² + e^{−2β₂}θ₂² + e^{−2β₃}θ₃², θ₁=dx₁+n₁dx₂+n₂dx₃, etc. Near the
  singularity the n_a freeze; dynamics is in the β_a.
- BKL Hamiltonian constraint (2): (π₁²+π₂²+π₃²) − ½(π₁+π₂+π₃)² + Θ(β₁−β₂)+Θ(β₂−β₃)+Θ(−β₁) = 0, with Θ the
  infinite step "billiard walls" (small-volume limit of exponential potentials).
- Change of variables (3) β_i=(e^τ/√2)(…) ⇒ (4): **π_τ² = y²(π_x²+π_y²), with 0≤x≤½ and x²+y²≥1** — a particle on
  the hyperbolic upper half-plane (SL(2,ℝ) symmetry), confined to **half the fundamental domain of SL(2,ℤ)**;
  π_τ conserved near the singularity; τ→∞ is the doubly-exponential volume collapse.
- WDW quantisation (5): −y²(∂²_x+∂²_y)Ψ_k = (¼+ε_k²)Ψ_k, Dirichlet on x=0,½ and x²+y²=1; full Ψ(τ,x,y) = Σ_k
  α_k Ψ_k e^{−τ/2}e^{iε_k τ} (6). Complex conformal weight Δ=½+iε.
- Solution = **Maaß cusp form** (7): Ψ_k(x,y) = Σ_{n≥1} c_n^k √y K_{iε_k}(2πny) sin(2πnx). The Dirichlet condition
  ⇒ **odd parity Ψ(−x,y)=−Ψ(x,y)** (8) + automorphy Ψ(γ(x,y))=Ψ(x,y) (9) ⇒ the **odd automorphic forms of SL(2,ℤ)**.
- Hecke relations (10) c_{mn}=c_m c_n (gcd 1), (11) c_{p^{n+1}}=c_p c_{p^n}−c_{p^{n−1}}; param (12) **c_p^k ≡ 2cos θ_p^k**
  (Ramanujan |c_p|≤2), (13) c_{p^n}=sin([n+1]θ_p)/sin θ_p. Sato–Tate: θ_p^k ~ sin²θ on [0,π]. (Only the *prime*
  coefficients are random; the rest are Hecke-determined. The waveforms are NOT holomorphic and c_p NOT rational.)

## 2. The automorphic L-function (§3)
- (14)-(15): **L_k(s) = Σ_n c_n^k/n^s = ∏_p (1 − c_p^k p^{−s} + p^{−2s})⁻¹** = ∏_p L_k^{(p)}(s). ← *This local
  factor (1−c_p u+u²)|_{u=p^{−s}} is exactly the framework's Ihara cuspidal factor (1−a_f(2)u+2u²) at q=2 (Thm 1.6.K).*
- Chirality factorization (16): L_k(s)=L_{k+}(s)L_{k−}(s), L_{k±}(s)=∏_p (1−e^{±iθ_p^k}p^{−s})⁻¹; L_{k+}=L_{k−}* (real s).
- ξ-function (17): ξ_k(s) = (1/2)(1/π^s)Γ((s+1+iε_k)/2)Γ((s+1−iε_k)/2)L_k(s).
- **Reflection symmetry (18): ξ_k(s) = −ξ_k(1−s)** — the sign is **−1 (ODD)**, so **ξ_k(½)=0**: odd automorphic
  L's vanish at the central point. Zeros (19): s_n^k=½+it_n^k; Hadamard (20): ξ_k(½+it)=ξ'_k(½)t∏_n(1−t²/t_n^{k2});
  ξ_k(½+it) is **pure imaginary**. The {t_n^k} have RMT (GUE-type) statistics.
- The waveform ↔ ξ via Mellin (21)-(24); modular invariance Ψ(1/ρ,π−θ)=Ψ(ρ,θ) ⇒ the reflection (18).
- (Connes/Berry–Keating/Okazaki link: zeros = absorption spectrum of the dilatation operator xp; the CQM realizes it.)

## 3. The conformal primon gas (§6 — the framework's keystone object)
- Local L as a partition function (78): L_k^{(p)}(s) = Σ_{m,n≥0} e^{−s(m+n)log p + iθ_p^k(m−n)} = **Tr e^{−sH^{(p)}+iθ_p^k Q^{(p)}}**,
  with (79) H^{(p)}=ω_p(a_p†a_p+b_p†b_p), Q^{(p)}=(a_p†a_p−b_p†b_p) — bosonic particles+antiparticles, and **(80) ω_p=log p**.
  Inverse temperature s, chemical potential iθ_p^k/s. Path-integral form (86)-(87).
- **Averaging over Dirichlet coefficients (§6.2).** For fixed p, c_p^k over k follows the **Kesten–McKay distribution
  (88):** μ_p(x) = (1+p)√(4−x²) / {2π[(√p+1/√p)²−x²]} (the p-adic Plancherel measure / random-regular-graph law).
  Then (91): **⟨log L_k(s)⟩_k = Σ_p ((p−1)/2)·log(1 − p^{−(2s+1)})** — the sign flips vs the bosonic log, revealing a
  **fermionic** nature. (92)-(93): = log Witten index W^{(p)}(s)=1−p^{−(2s+1)}=Tr((−1)^F e^{−(2s+1)H̃^{(p)}}). Footnote:
  **1/ζ(s)=Σ_n μ(n)/n^s, "the Möbius function … the mathematical discovery of fermions in 1832."** (Ch13 §13.6.5.)
- **The s→½ divergence (96):** Σ_{p≫2}((p−1)/2)log(1−p^{−(2s+1)}) ≈ ½ log(s−½) — *driven by the zero of the odd L at
  s=½* (eq 18). Individual L_k vanish **linearly** at s=½; the average vanishes as **√(s−½)** (Fig.5), because averaging
  doesn't commute with the limit. The angular measure (97): ν_p(θ)=(2/π)p(1+p)sin²θ/(1+p²−2p cos 2θ).
- **Charged fermions (§6.3):** each L = reciprocal of a fermionic Witten index (99)-(100): W_k(s)=Tr((−1)^F e^{Σ_p…})=1/L_k(s).
  Averaged (102): Z(s)=∏_p[1/(1−p^{−(2s+1)})]^{(p−1)/2}; energy (103) ⟨E⟩≈½·1/(s−½); **Hagedorn growth (104)** ρ(E)∝e^{½E−½logE}.
- **Explicit formula (§6.4):** (107) (d/ds)log L = −Σ_p Σ_n 2cos(nθ_p)log p / p^{ns} (the internal energy); Bromwich (108);
  **(109) Σ_{s*} x^{s*−1} = −Σ_{p^n} 2cos(nθ_p)log p · δ(x−p^n)** (zeros ↔ prime powers, Fourier-like). Averaging the chemical
  potentials (111) ∫₀^π 2cos(nθ_p)ν_p dθ = 0 (n odd), (1−p)/p^{n/2} (n even) smooths the prime sum; (112)-(113) →
  **the averaged sum rule for the nontrivial zeros (114): lim_{x→∞}⟨Σ_n x^{it_n}⟩_k = ½.** (Averaging is essential —
  otherwise the limit is undefined by fluctuations.)

## 4. Future directions (§7) — the OPEN wall and the gravity reading
- **§7.1 Adelic perspective / p-adic holography.** Each local L_k^{(p)} ↔ a place of ℚ with p-adic norm (115) |ap^n/b|_p=p^{−n};
  the Γ-prefactor ↔ the Archimedean place. Fundamental theorem of arithmetic = adelic product (116) ∏_ν|x|_ν=1. The reflection
  formula needs the multiplicative characters (117): **χ_∞(x)=sgn(x)|x|_∞^{s+iε}, χ_p(x)=|x|_p^s e^{iθ_p ord_p(x)}** — and the
  **verbatim open problem: "We do not understand at this point how the expressions in (117) should be combined into a 'global'
  adelic character."** Local γ-factors (118)-(119) Γ_p=(1−e^{−iθ_p}p^{s−1})/(1−e^{iθ_p}p^{−s}); the reflection ξ(s)=−ξ(1−s)
  ⟺ the **adelic product (120): ∏_ν Γ_ν Γ̄_ν = 1** (overline: ε→−ε, θ_p→−θ_p). ← *THIS is the framework's "adelic lift" wall,
  shared and named: graph-RH at one place is solved; combining the local characters into a global one is open here AND in the framework.*
- **§7.2 Period function.** φ(z)=∫₀^∞ ψ(x)dx/(z+x)^{2Δ} (121) obeys the **3-term relation (122): φ(z)=φ(z+1)−z^{−2Δ}φ((z+1)/z)** —
  unifies S and T invariance; a unique odd Maaß waveform ↔ each solution with the growth conditions (Lewis–Zagier period function).
- **§7.3 Superimposing waveforms / many-body CQM.** Combine distinct ε (modular conditions 30) → wavepackets; tensor the
  per-spatial-point CQMs → **many-body CQM**. **"Einstein's equation emerges as a renormalisation-group flow away from the CQM"** —
  the non-interacting many-body CQM is the **UV fixed point** of the bulk (strong curvature near the singularity); interactions at
  earlier times = the RG flow; no UV/IR correspondence. ← *the gravity-side statement of "gravity = compression = dimensional reduction."*
- **§7.4 Superspace holography / CFT₂.** Relational Hamiltonian (York time / volume); Maaß cusp forms as modular-invariant CFT₂
  partition-function bases [63–66]; structured randomness à la CFT₂ ensemble averaging [25–27]; RMT for both {θ_p} and {t_n}.

## 5. Connection to the Brandt-FCC-Kerr framework (honest tiers)
- **THE identity (Theorem 1.6.K, Ch5 §5.5.5) [theorem].** The local L_k^{(p)}(s)=(1−c_p^k p^{−s}+p^{−2s})⁻¹ (eq 15) is exactly the
  framework's Ihara cuspidal factor (1−a_f(2)u+2u²) at u=2^{−s}; so **Z_I^{B₂(167)} = ∏_f L(f,s) = the HY conformal primon gas**, via
  Bass-Hashimoto + Eichler/Jacquet–Langlands + this paper. HY built it top-down (gravity); the framework bottom-up (Kerr 2-isogeny). Same object.
- **The odd L / central zero [theorem here, identification for the framework].** ξ_k(s)=−ξ_k(1−s) (eq 18) ⇒ ξ_k(½)=0 = "odd automorphic
  L's vanish at the center" — the framework's golden orbit-a is the odd (ε=−1) sector with a forced central zero (receipt 22, §13.1.8).
- **The primon gas / Möbius fermion [identification].** ω_p=log p, the Kesten–McKay law (88), and 1/ζ=Σμ(n)/n^s (eq 95) = the framework's
  primon-gas vacuum + the Atkin–Lehner U_p=(−1)^F=μ(n) fermion operator (Ch11 §11.5.2, Ch13 §13.6.5).
- **The s→½ divergence = the photon condensate [identification].** L_k vanishes linearly at s=½ (eq 96); the framework reads ζ's pole
  (s=1) / the L's central zero as the photon condensate (Ch4 §4.6.5), and the all-g Weil positivity (receipt 28) as "condensate dominates."
- **The OPEN adelic lift [open, SHARED].** Eq (117)/(120): the global adelic character is explicitly open in HY — the same wall as the
  framework's adelic lift. The candidate gluing is Bost–Connes functorial K→L induction (laca2010), but BC's transition is at the pole, not ½.
- **Gravity = RG flow / dimensional reduction [identification].** §7.3 "Einstein's equation = RG flow away from the CQM" = the framework's
  gravity = compression = dimensional reduction (Ch5 §5.5.8, Ch12 §12.1), from the gravity side.
- **What it does NOT give.** HY is a spectral *realization* (Berry–Keating–Connes), NOT a proof of RH; the global character is open; the
  many-body/averaging step (§6.2, §7.3) is heuristic (the ensemble-average à la CFT₂). The Kesten–McKay/Sato–Tate inputs are conjectural for the family.
