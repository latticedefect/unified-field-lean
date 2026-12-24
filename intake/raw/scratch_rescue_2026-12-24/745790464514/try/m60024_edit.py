import sys
P, T = sys.argv[1], sys.argv[2]
s = open(f'{P}/M60024.lean', encoding='utf-8').read()
C = "-- PORT: their `Measure.map` of a non-measurable map is a Dirac measure, so `IsProbabilityMeasure (μ.map f)` is an instance for every `f`; ours needs `f` measurable"
def hv(ind, ms, mu='(μ := w682678) '):
    return ''.join(f"{ind}have := Measure.isProbabilityMeasure_map {mu}({m}).aemeasurable\n" for m in ms)
E = []
# 181
E.append(("    have := w432948 (w682678.map f) (w682678.map f') A\n",
          "    " + C + "\n" + hv('    ', ['w208564 h', "w208564 h'"]) + "    have := w432948 (w682678.map f) (w682678.map f') A\n"))
# 316
E.append(("  ⟨l', h.2.1, (w045432.add hl.symm h.2.2).mono (fun i => w859181 _ _) fun i => w460993 _ _ _⟩",
          "  ⟨l', h.2.1, (w045432.add hl.symm h.2.2).mono (fun i => w859181 _ _) fun i => by\n    " + C + "\n"
          + hv('    ', ["w628370 (l' · i)", 'w628370 (h.1 · i)']) + "    exact w460993 _ _ _⟩"))
# 320
E.append(("  (w045432.add h.2.2 h'.2.2).mono (fun i => w859181 _ _) fun i =>\n    (w460993 _ (Measure.pi fun α => w631431 (z α i)) _).trans (by rw [w215416 (Measure.pi _)])",
          "  (w045432.add h.2.2 h'.2.2).mono (fun i => w859181 _ _) fun i => by\n    " + C + "\n"
          + hv('    ', ['w628370 (h.1 · i)', "w628370 (h'.1 · i)"])
          + "    exact (w460993 _ (Measure.pi fun α => w631431 (z α i)) _).trans (by rw [w215416 (Measure.pi _)])"))
# 332
E.append(("    rw [e]\n    exact w095889 _ _ _\n",
          "    rw [e]\n    " + C + "\n" + hv('    ', ['w628370 (h.1 · i)']) + "    exact w095889 _ _ _\n"))
# 335
E.append(("    have := w095889 (w682678.map fun ω α => Z α i ω) (Measure.pi fun α => w631431 (z α i)) fun x b => x\n",
          "    " + C + "\n" + hv('    ', ['w628370 (h.1 · i)'])
          + "    have := w095889 (w682678.map fun ω α => Z α i ω) (Measure.pi fun α => w631431 (z α i)) fun x b => x\n"))
# 344
E.append(("    have := w095889 (w682678.map fun ω (_ : Unit) => Z i ω) (Measure.pi fun _ : Unit => w631431\n",
          "    " + C + "\n" + hv('    ', ['w628370 (Z := fun _ : Unit => Z i) fun _ => h.1 () i'])
          + "    have := w095889 (w682678.map fun ω (_ : Unit) => Z i ω) (Measure.pi fun _ : Unit => w631431\n"))
# 351
E.append(("    have := w095889 (w682678.map (Z i)) (w631431 (z i)) fun x (_ : Unit) => x\n",
          "    " + C + "\n" + hv('    ', ['w208564 (l i)'])
          + "    have := w095889 (w682678.map (Z i)) (w631431 (z i)) fun x (_ : Unit) => x\n"))
# 355
E.append(("    have := (le_abs_self _).trans (w432948 (w682678.map (Z i)) (w631431 (z i)) {x | Real.exp\n",
          "    " + C + "\n" + hv('    ', ['w208564 (h.1 () i)'])
          + "    have := (le_abs_self _).trans (w432948 (w682678.map (Z i)) (w631431 (z i)) {x | Real.exp\n"))
# 365/367
E.append(("    simp only [w594725.w865550 _ α e he]\n    exact (w460993 _",
          "    simp only [w594725.w865550 _ α e he]\n    " + C + "\n"
          + hv('    ', ['(w208564 (h.1 α i)).prodMk (w628370 (Z := fun β => (Z ∘ e) β i) fun β => h.1 (e β) i)', 'w208564 (h.1 α i)', 'w628370 (Z := fun β => (Z ∘ e) β i) fun β => h.1 (e β) i'])
          + hv('    ', ['measurable_pi_apply α', 'measurable_pi_lambda _ fun b => measurable_pi_apply (e b)'],
               '(μ := Measure.pi fun α => w631431 (z α i)) ')
          + "    exact (w460993 _"))
# 374
E.append(("    have w575652 := w628370 (l' · i)\n",
          "    have w575652 := w628370 (l' · i)\n    " + C + "\n"
          + hv('    ', ['(w208564 (l i)).prodMk w575652', 'w208564 (l i)', 'w575652'])))
# 390/394
E.append(("    have mp := (w208564 (w512847.1 () i)).prodMk (w628370 (h.1 · i))\n",
          "    have mp := (w208564 (w512847.1 () i)).prodMk (w628370 (h.1 · i))\n    " + C + "\n"
          + hv('    ', ['mp', 'w208564 (w512847.1 () i)', 'w628370 (h.1 · i)'])))
# 432/438
E.append(("  have w487940 := w628370 (hW.1 · i)\n",
          "  have w487940 := w628370 (hW.1 · i)\n  " + C + "\n"
          + hv('  ', ['w117776.prodMk w487940', 'w117776', 'w487940'])))
for a, b in E:
    assert s.count(a) == 1, (a, s.count(a))
    s = s.replace(a, b)
open(f'{T}/M60024_try.lean', 'w', encoding='utf-8').write(s)
