# De Clerck–Hartnoll–Yang — *Wheeler-DeWitt wavefunctions for 5d BKL dynamics, automorphic L-functions and complex primon gases*

**arXiv:2507.08788v1 (11 Jul 2025). Marine De Clerck, Sean A. Hartnoll, Ming Yang (DAMTP, Cambridge).**

> EQUATION-COMPLETE READ (2026-05-31) from the **PDF** (auto `.md` dropped the equations). Read in full: §1 intro
> (pp.2–4), §2 the three cosmological billiards / the forces↔lattice table (pp.5–8), §3.1–3.2 automorphic forms on
> ℍ₃ (pp.9–10). §3.3–3.4 (Bianchi groups, Eisenstein domain), §4 (symmetry algebra / L-functions), §5 (complex
> primon gas), §A (adelic) summarized from the intro/abstract. Equation numbers match the paper. **This is the
> sequel to hartnoll2025; it is the source of issue 0008's "forces ARE the phase transitions between BKL lattices".**

## 0. The result (abstract)
The near-singularity BKL dynamics of **5d gravity/supergravity (and an extended 4d supergravity)** is the billiard
problem in a fundamental domain of the **Bianchi groups PSL(2,𝒪) ⊂ PSL(2,ℂ) acting on ℍ₃** (hyperbolic 3-space),
where 𝒪 = the **Gaussian (ℤ[i]) or Eisenstein (ℤ[ω]) integers** — a square or triangular lattice in ℂ. The WDW
wavefunctions are **Maaß forms of PSL(2,𝒪)**, associated to L-functions on their critical axis; each L admits an
**Euler product over the complex primes 𝒫_𝒪 ⊂ 𝒪**, written as the trace over an auxiliary Hilbert space of charged
harmonic oscillators labelled by complex primes — a **complex primon gas** dual to the WDW wavefunction.

## 1. The setup (§1, generalising hartnoll2025)
- Same WDW↔primon-gas correspondence (1): **ψ_WDW(x,y) ↔ L(s) = Tr_ℋ e^{−sH+iθ·Q}**, ℋ = ⊗_{p∈ℙ} ℋ_p (2); chemical
  potentials {θ_p} = the Maaß-form Fourier coefficients.
- Mellin along the radial direction (3): L(½+it) ∝ ∫₀^∞ (dρ/ρ) ρ^{it} ψ_WDW(ρcosθ, ρsinθ); the L-function on the
  critical axis (GRH: nontrivial zeros {t_n} there, Wigner–Dyson statistics).
- **The dimensional tower (§1.2):** cosmological billiards of the **normed division algebras ℝ, ℂ, ℍ, 𝕆** live in
  the fundamental domains in **ℍ₂, ℍ₃, ℍ₅, ℍ₉** of generalised modular groups, arising from simple gravitational
  theories. 4d gravity → ℍ₂/PSL(2,ℤ) (hartnoll2025); **11d supergravity → ℍ₉ over the integral octonions ("octavians")**;
  pure-gravity BKL chaos persists up to 10 spacetime dimensions. This paper takes the ℍ₃ (5d) step. (= the framework's
  "tower linked to dimensional reductivity" — the normed-division-algebra ladder.)

## 2. THE forces↔billiard-lattice↔root-system table (§2, Fig.1 — the framework's key mapping)
ℍ₃ = {(x₁,x₂,y) : y>0} (7), metric ds² = (dx₁²+dx₂²+dy²)/y² (8). Four-metric Iwasawa decomposition (10)
ds²₄ = Σ_{i=1}^4 e^{−2β_i}θ_i²; near-singularity Hamiltonian constraints + "walls"; change of variables (13)/(23) →
the hyperbolic form (14) π_τ² = y²(π_{x₁}²+π_{x₂}²+π_y²), with the spatial walls cutting a triangle in the (x₁,x₂) plane:

| gravitational theory (action) | Hamiltonian / dominant walls | billiard triangle | integers 𝒪 | lattice / root system |
|---|---|---|---|---|
| **5d pure gravity** S=∫d⁵x√−g R (9) | Σπ_i²−⅓(Σπ_i)²=0 (11); walls β₁≤β₂≤β₃≤β₄, 0≤2β₁+β₂ (12); (15) x₁²+x₂²+y²≥1, x₁−√3x₂≥0, x₁≤½, x₁+√3x₂≥0 | **equilateral** | **Eisenstein ℤ[ω]**, ω=e^{2πi/3} (16) | triangular, **A₂** |
| **5d Einstein–Maxwell** S=∫d⁵x√−g(R−¼F²) (17) (+Chern–Simons = minimal 5d sugra) | Maxwell adds 'electric' walls; 0≤β₁≤β₂≤β₃≤β₄ (18); walls (19) x₁²+x₂²+y²≥1, x₁≤½, x₁+√3x₂≥0, x₂≤0 | **hemi-equilateral** (half of the above) | **Eisenstein ℤ[ω]** | half-triangular, **G₂** |
| **4d Einstein–Maxwell–axion–dilaton (EMAD)** (20) (= 4d 𝒩=4 sugra, single graviphoton) | Σ_{i=1}^3 π_i²−½(Σπ_i)²+π_φ²=0 (21); walls 0≤φ/√2≤β₁≤β₂≤β₃ (22); (24) x₁²+x₂²+y²≥1, x₁≤½, x₁−x₂≥0, x₂≥0 | **isosceles right-angled** | **Gaussian ℤ[i]** (25) | square, **C₂** |
| **11d supergravity** (mentioned, §1.2) | — | ℍ₉ domain | **octavians 𝕆** | — / E-series |

So **adding a force re-selects the billiard lattice / root system** — a genuine phase transition in the BKL
configuration space (5d gravity A₂ → +Maxwell G₂; 4d axion-dilaton C₂). The interior of each triangle is the
fundamental domain of the symmetry group of the corresponding complex-integer lattice acting on ℂ; with the y
direction it is the fundamental domain of a modular group over 𝒪 acting on ℍ₃ (a **Bianchi group** PSL(2,𝒪)).

## 3. Automorphic forms on ℍ₃ (§3)
- WDW (26): Ψ(τ,x₁,x₂,y)=Σ_k c_k ψ_k e^{−τ}e^{iε_k τ}; wave equation (27): −[y²(∂²_{x₁}+∂²_{x₂}+∂²_y)−y∂_y]ψ_k=(1+ε_k²)ψ_k,
  vanishing at the walls (28) — discrete spectrum of ε_k, the ψ_k are **Maaß cusp forms of PSL(2,𝒪)** (the continuous
  Eisenstein spectrum fails the Dirichlet condition).
- Mode expansion (29): ψ = Σ_{λ≥0} a_λ y K_{iε}(λy) f_λ(x₁,x₂), with (30) −(∂²_{x₁}+∂²_{x₂})f_λ = λ² f_λ, and (31)
  a final wall vanishing on x₁²+x₂²+y²=1.
- **Gaussian domain (§3.2):** modes (32) f_λ(z)=sin(2πmx₁)sin(2πnx₂)−sin(2πmx₂)sin(2πnx₁), λ²=(2π)²(m²+n²), m≠n;
  symmetries (33) f(z)=f(z+1)=f(z+i)=f(iz)=−f(z̄); written (34) f_λ(z)=Σ_{2π|μ|=λ} b_μ e^{2πi⟨μ,iz⟩}, ⟨μ,z⟩=Re μ̄z (35).
  (8 independent coefficients at fixed λ — the analogue of the SL(2,ℤ) Hecke structure, developed in §3.3–4.) The Eisenstein
  domain (§3.3) is the triangular analogue.

## 4. Complex primon gas (§5, from the intro/abstract)
Each ℍ₃ Maaß waveform → a **family of L-functions** labelled by a dilatation eigenvalue t AND an angular-momentum n
(since SL(2,ℂ) has commuting rotation + dilatation generators): (4) L_n(1+it) ∝ ∫(dρ/ρ)ρ^{it}∫dφ e^{inφ} ψ_WDW(...).
Partition function (5): **L_n(s) = Tr_ℋ exp{−sH + iθ·Q − inL}**, ℋ = ⊗_{p∈𝒫_𝒪} ℋ_p over the **complex primes 𝒫_𝒪 ⊂ 𝒪**
(6). The single-complex-prime partition function z_p = tr((1/p)^{A^p_{s+n}}(1/p̄)^{A^p_{s−n}}), with operators A^p_{s±n}
resembling Virasoro charges {L₀, L̄₀}. Numerics confirm the prime Fourier coefficients follow a **Sato–Tate semicircle**;
averaging over WDW energy levels via the **Kesten–McKay distribution** gives a **fermionic** averaged primon gas with
oscillators acquiring a degeneracy growing with |p| (as in hartnoll2025). **Appendix A "Adelic perspective"** extends the
HY adelic-product discussion to this complex-prime setting (the global-character combination remains the open problem).

## 5. Connection to the Brandt-FCC-Kerr framework (honest tiers)
- **THE forces-as-phase-transitions mapping [identification, this is the source].** Issue 0008's table — "the field content
  selects the billiard lattice; each force changes the billiard = a genuine phase transition in the root system" — is §2/Fig.1
  here, now with the actual actions and walls: 5d gravity = equilateral/Eisenstein/**A₂**; +Maxwell = hemi-equilateral/Eisenstein/**G₂**;
  4d axion-dilaton = isosceles-right/Gaussian/**C₂**. This is the rigorous gravity-side content of Tom's "gravity = compression,
  EM = shear, the forces point at the phase transition." NOTE the framework's G₂ (the gauge group, Ch13 §13.2.2) and the Eisenstein
  ℤ[ω] (the √−3 cubic/quark sector, Ch9 §9.5) both appear here as billiard data — but as BKL root systems, an *identification*, not a
  derived equivalence with the framework's Hecke-spectral G₂/√−3.
- **The dimensional tower [identification].** ℝ→ℂ→ℍ→𝕆 ↔ ℍ₂→ℍ₃→ℍ₅→ℍ₉ = the framework's "tower linked to dimensional reductivity" /
  the normed-division-algebra ladder (Ch8 octonions; the cascade Λ-ladder). 11d → octavians on ℍ₉ = the E-series end.
- **Complex primon gas / Bianchi groups [identification].** The Eisenstein-integer (ℤ[ω], √−3) and Gaussian-integer (ℤ[i]) primon
  gases are the imaginary-quadratic analogues of the framework's √−167 CM sector and the √−3 cubic motive — the L-functions are now
  over PSL(2,𝒪), Bianchi/dihedral. The averaged fermionic structure = the Möbius/fermion reading (Ch11 §11.5.2, Ch13 §13.6.5).
- **The adelic wall [open, SHARED].** §A inherits hartnoll2025's open global-adelic-character problem — the same wall as the framework's
  adelic lift. Bianchi groups over imaginary-quadratic 𝒪 are the natural place the framework's √−167 CM / class-field-tower arithmetic
  would enter the HY program — but this paper does the *real* gravitational theories (Gaussian/Eisenstein), not level 167.
- **What it does NOT do.** It is a spectral *construction* (Maaß forms ↔ primon gas), not a proof about zeros; the averaging/Sato–Tate/
  Kesten–McKay inputs are conjectural; and it does not connect to 167 or to RH for ζ.
