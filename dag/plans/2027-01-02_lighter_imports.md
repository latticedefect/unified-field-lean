# Files that load the Fermat port without using it, 2027-01-02

Status: **tested on a scratch copy, not made.** Left for the next time these files are rebuilt anyway: the rebuild is 378 built files, roughly six hours one at a time, and it brings no new mathematics. No statement or proof changes in any of this.

## 1. One import line (tested)

In `Vendor/Whole/Dec24/PrimeLayer/WaveClocks.lean`, line 1:

- now `import Vendor.Whole.Dec24.PrimeLayer.DecayCone`
- change to `import Vendor.Whole.Dec24.PrimeLayer.TwoClocks`

`WaveClocks` uses nothing of `DecayCone`, which brings in Ramanujan's bound at every level and with it the Fermat port. With the new line the file compiled alone under the cap of 9,000 MB (7,993 MB).

| File | Fermat files, now and after | MB loaded, now and after |
|---|---|---|
| `DensityFunctional/Rank`, `RankJoins` | 8,340, 264 | 19,870, 11,660 |
| `DensityFunctional/WeakBSDApplied` | not counted, 1,236 | 29,530, 24,720 |
| `NFExplicit/RieszVonKoch` | 8,340, 1,236 | 19,950, 14,600 |
| `GasCharge/NumberField` | not counted, 1,236 | 22,220, 16,890 |

208 built files would load at least 2,000 files fewer.

**Not tested:** the files above it. One that got something through `DecayCone` without importing it will stop, and needs that import added.

## 2. Still to look at

- `NFExplicit/RieszVonKoch` keeps 1,236 Fermat files through `LogDerivBound`, `ZeroDensity`, `InputJoins/DedekindFEWeil`, `DedekindFEFormula`.
- `RieszVonKoch` takes one lemma from `Rank`, `RH.DensityFunctional.tendsto_sub_mul_logDeriv_of_order`, a general fact; it could have a small file of its own.

## 3. Leave alone

`ThesisDirac/ElectronLine` uses Ramanujan at every level (`RH.FltInputs.ramanujan_every_level`), so the Fermat port belongs there.

## How

One file at a time through `scripts/memguard.sh` and the queue, with `MEMGUARD_CAP=9000`. For a new file on OpenAI's theorems, write it as a Lean `module` from the start, as `Vendor/Whole/Jan02/NightQuantum/RankMirror.lean`.
