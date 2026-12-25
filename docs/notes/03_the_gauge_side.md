# 3. The gauge side: a gap and an area law in four dimensions at strong coupling

## Where it sits

This is hub 2, the rapidity, read as a gauge theory. The step of note 1 has a gap: the distance between its trivial
root and the rest, `2√q(cosh η − cos θ)`, a boost against a rotation. A lattice gauge theory has a transfer operator,
one step of time, and its mass gap is the same kind of statement about that operator.

## What it does for the picture

It puts the two gaps in one definition. `HasRatio T r` says: one top eigenvector, and everything orthogonal to it
contracts by `r`. In that one definition the tree has

- the step's own walk on the supersingular classes, at every prime level, with ratio `2√q/(q + 1)`
  (`brandt_hasRatio_every_level_supplied`);
- the walk between the two lattices of rank 16, at every prime (`rank16_hasRatio`);
- Wilson's SU(N) theory on the four-dimensional lattice, uniformly in the volume, for `0 ≤ β ≤ 1/14`
  (`uniformGap_fourteenth`, below).

So "the mass gap of Yang–Mills" and "the gap below the trivial Hecke eigenvalue" are, in Lean, two instances of one
predicate. And at the coupling matched to a prime the area law's base is 9500 times the step's ratio
(`wilson_area_matched`): the gauge theory's decay per plaquette is measured in the step's own number.

The rung of the ladder that appears is the first one. The proof of the area law uses only the centre of the group, a
sign: the bit. The flux patterns are the codewords of the lattice's own code, and a state with flux is a closed sheet
that crosses the twist an odd number of times.

## The statements

For every SU(N) and `0 ≤ β ≤ 1/14`, Wilson's theory on the four-dimensional lattice has a mass gap with constants
that do not depend on the volume. For every SU(N) at strong coupling the Wilson loop of an `R × T` rectangle is at
most `(N² + 1)(1152 ε)^{RT}`, `ε = 1 − e^{−2β}`.

```lean
def UniformGap (N : ℕ) (β : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → HasRatio (transfer N L β) (Real.exp (-δ))

theorem RH.SpectralWeight.uniformGap_fourteenth (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 14) :
    UniformGap N β

theorem RH.ToricCode.wilson_area_strong_su (n : ℕ) (hn : 1 ≤ n) {L : ℕ} (hL : l.val = 2 * L) {β : ℝ}
    (hβ : 0 ≤ β) (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) {i : Axis}
    (hi : i ≠ timeAxis) (p q' R T : ℕ) (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (hq' : 1 ≤ q') :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw (suGroup n) l β (coreHaar (suGroup n))‖ ≤
      (((n : ℝ) + 1) ^ 2 + 1) * (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (R * T)
```

Files: `Vendor/Whole/Dec25/SpectralWeight/SlabRatio.lean`, `Vendor/Whole/Dec25/ToricCode/CentreArea.lean`.

## How the proofs go

- **The gap.** One plaquette moves the law of a link by at most `τ`; a link has fourteen neighbours once the time
  links are rotated away; `14 τ < 1` gives a ratio at every side (`uniformGapW_of_infl`). For Wilson's weight `τ` is
  about `β/2` (`wilson_infl`).
- **The area law.** A set of marked faces either can be undone by signs on the links or contains an odd sheet. A
  sheet has at least `L²` faces and there are at most 576 choices per face, so the weight of the states with flux is
  at most `½ (2304 β)^{L²}` (`sq_le_weight`, `word_deficit_area`, `vortexArea_box`).

## What is ours and what is known

A gap and confinement at strong coupling are known since Osterwalder and Seiler (1978). The Lean proofs are this
project's, on OpenAI's lattice law and the tree's transfer operator. The area-law proof through the lattice's code,
and the single predicate shared with the Hecke walks, are ours.

## Where it is not closed

This is not the Millennium problem. That is the gap at weak coupling, in the continuum limit.

- At weak coupling the gap is reduced to one named statement about one doubling of scale along the block flow,
  `OneStepAbove` (`uniformGap_weak_of_oneStep`). It is not proved.
- On a box of fixed size the one-box inequality fails for SU(2) at weak coupling; the box must grow with `β`
  (`fixed_box_fails`, `tendsto_boxDefect`).
- The area-law argument stops where the weight of a marked face tends to one.
- In Wilson's theory no observable yet carries a Hecke eigenvalue; the step's ratio at the matched coupling is there by
  the definition of that coupling. In the theory whose plaquette weight is `k` Hurwitz steps one does: the Wilson loop
  of spin `n/2` round a `T × 1` rectangle is `κ_n(p)^{kT}` up to an error independent of the side
  (`hurwitz_loop_fourD`), and for an even number of steps, at least 8, the transfer operator is positive
  (`transferW_dens_nonneg`). The eigenvalue is read off because it was put into the weight.
- This target and the limit of the whole metric stop at the same wall, the running of the coupling: here a small box
  has a side above `(β/(80(2 log β + 58)))^{1/4}` (`side_ge_two`); there the lattice's gap must close like `1/n`
  (`gap_closes`). The joins record, `dag/plans/2026-12-23_missing_joins.md` sections 17 and 22, has both.

## Axioms

`uniformGap_fourteenth`, `wilson_area_strong_su`: each `[propext, Classical.choice, Quot.sound]`, printed 2026-12-25 at
commit `ac703b521` by `docs/notes/check/GaugeSide.lean` against the existing build.
