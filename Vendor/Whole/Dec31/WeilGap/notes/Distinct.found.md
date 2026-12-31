# Distinct.lean: what was found before writing Lean

path:line | name | statement | how it is used
---|---|---|---
Vendor/P2M/Theorems/Thm_Zeta23_thmA0.lean | `Zeta23.thmA0` | `∀ ε > 0, ∃ T₀, ∀ T ≥ T₀, (2/3 − ε) N(T,2T) ≤ N₀*(T,2T)` | at `ε = 1/3`: `N(T,2T)/3 ≤ N₀*(T,2T)`
Vendor/P2M/Definitions/Def_Zeta23_Statement.lean:45,56,71 | `Zeta23.IsNontrivialZero`, `zerosIn`, `N0star` | `ζ ρ = 0 ∧ 0 < re ρ < 1`; window `T₁ < im ≤ T₂`; `N₀* = ncard (zerosIn ∩ {re = ½})` | `re = ½` is in `N₀*` itself, so no RH is needed for the bridge to `Ordinates`
Vendor/P2M/Sol/S_Zeta23_thmA1.lean:541 | `P2MW.S_Zeta23_thmA1.Zeta23.riemannVonMangoldt_zeta` | `RiemannVonMangoldt zetaZeroConfig` | input of `eventually_N_ge`
Vendor/P2M/Sol/S_Zeta23_thmA1.lean:312 | `P2MW.S_Zeta23_thmA1.Zeta23.zetaZeroConfig_N` | `zetaZeroConfig.N T₁ T₂ = Ncount T₁ T₂` | from the config's count to `Ncount`
Vendor/P2M/Theorems/Thm_Zeta23_Assembly_eventually_N_ge.lean | `Zeta23.Assembly.eventually_N_ge` | `RiemannVonMangoldt Z → ∀ᶠ T, T · l T /(4π) ≤ Z.N T (2T)` | the lower bound on `N(T,2T)`, shorter than unpacking `RiemannVonMangoldt.main` by hand
Vendor/P2M/Definitions/Def_Zeta23_Defs.lean:50 | `Zeta23.l` | `l T = log (T/2π)` | grows past every constant
Vendor/Whole/Dec25/ZetaDirac/SimpleZeros.lean:130 | `RH.ZetaDirac.zerosIn_finite` | `(zerosIn T₁ T₂).Finite` | finiteness of windows (copied as `Zeta23.zetaSeam.finite_window`, to avoid the module's import cone)
Vendor/Whole/Dec25/ZetaDirac/ZetaPrime.lean:62 | `RH.ZetaDirac.third_positive` | on RH, a Finset of ordinates in `(T,2T]` of size `≥ (1/3 − 2ε) N(T,2T)` | the same `im`-injectivity argument; pattern followed (here without RH, on `re = ½` directly)
Vendor/Whole/Dec31/WeilGap/Selberg.lean | `ordinatesSuperlinear_of_selberg` | `SelbergCount → OrdinatesSuperlinear` | not used: `SelbergCount` is a named statement; the route here is unconditional
Vendor/P2M/Theorems/Thm_Zeta23_RvM_rvM_main.lean | `Zeta23.RvM.rvM_main` | RvM main term, needs `GammaFacts` | not used: `riemannVonMangoldt_zeta` already discharges it

## Searches with no ready bridge
- `search_tree.sh find 'riemann von mangoldt'`, `find 'critical line proportion'`: no vocabulary entry.
- `search_tree.sh 'N0star'`; grep `N0star|thmA0` in Vendor/Whole, Theorems, Solutions: only ZetaDirac (`third_chainFree`, `third_positive`), no set of real ordinates and no `≫ T log T` count of distinct ordinates.
