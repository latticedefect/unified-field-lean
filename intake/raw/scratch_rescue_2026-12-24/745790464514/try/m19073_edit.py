import sys
P, T = sys.argv[1], sys.argv[2]
s = open(f'{P}/M19073.lean', encoding='utf-8').read()
E = []
E.append(("namespace w357961.w075803.w016296\nopen w913560\n",
"""namespace w357961.w075803.w016296
open w913560

-- PORT: their `Measure.map` of a non-measurable map is a Dirac measure, so `IsProbabilityMeasure (μ.map f)` is an
-- instance for every `f`; ours needs `f` measurable. Maps out of a discrete space get it from a local instance, maps out
-- of `w131897` from their `Loc` proof (`w_port_map`), given at each use below
private theorem w_port_map_discrete {γ δ : Type*} [MeasurableSpace γ] [DiscreteMeasurableSpace γ]
    [MeasurableSpace δ] {μ : Measure γ} [IsProbabilityMeasure μ] {f : γ → δ} : IsProbabilityMeasure (μ.map f) :=
  Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
attribute [local instance] w_port_map_discrete
private theorem w_port_map {γ : Type} [MeasurableSpace γ] {Z : w131897 → γ} (h : Loc Z) :
    IsProbabilityMeasure (w682678.map Z) :=
  Measure.isProbabilityMeasure_map (w208564 h).aemeasurable
"""))
E.append(("  have := w095889 (w682678.map Z) p f\n  rwa [v891182 l] at this\n",
          "  have := w_port_map l\n  have := w095889 (w682678.map Z) p f\n  rwa [v891182 l] at this\n"))
E.append(("""  have hs := (w957314.1 h).2.2
  apply w945152 (hi.add hs) (fun _ => w859181 _ _) (Eventually.of_forall fun i => ?_)
  set w863079 := w682678.map fun ω β => V β i ω
""", """  have hs := (w957314.1 h).2.2
  apply w945152 (hi.add hs) (fun _ => w859181 _ _) (Eventually.of_forall fun i => ?_)
  -- PORT: no `Loc` of `V` here; at our pin a non-measurable `V` maps `w682678` to `0`, where the bound is `0 ≤ _`
  have : IsProbabilityMeasure (w682678.map (Z i)) := w_port_map ((w957314.1 h).1 i)
  by_cases hV : AEMeasurable (fun ω β => V β i ω) w682678
  swap
  · have h0 : (w682678.map fun ω β => V β i ω) = 0 := Measure.map_of_not_aemeasurable hV
    have h1 : (w682678.map fun ω => (Z i ω, fun β => V β i ω)) = 0 :=
      Measure.map_of_not_aemeasurable fun hp => hV hp.snd
    calc _ = (0 : ℝ) := by simp only [h0, h1, Measure.prod_zero, w883264]
      _ ≤ _ := add_nonneg (w859181 _ _) (w859181 _ _)
  have : IsProbabilityMeasure (w682678.map fun ω β => V β i ω) := Measure.isProbabilityMeasure_map hV
  have : IsProbabilityMeasure (w682678.map fun ω => (Z i ω, fun β => V β i ω)) :=
    Measure.isProbabilityMeasure_map ((w208564 ((w957314.1 h).1 i)).aemeasurable.prodMk hV)
  set w863079 := w682678.map fun ω β => V β i ω
"""))
E.append(("""    apply w945152 h (fun _ => w859181 _ _) (Eventually.of_forall fun i => ?_)
    have hf := w512642""", """    apply w945152 h (fun _ => w859181 _ _) (Eventually.of_forall fun i => ?_)
    -- PORT: the instances their `Measure.map` gives every map (see `w_port_map`)
    have : IsProbabilityMeasure (w682678.map fun ω β => V β i ω) := w_port_map (w080701.Loc.v361912 fun β => l' β i)
    have hf := w512642"""))
E.append(("""  apply w945152 (h.add w512847) (fun _ => w859181 _ _) (Eventually.of_forall fun i => ?_)
  set w863079 := w682678.map fun ω β => V β i ω
""", """  apply w945152 (h.add w512847) (fun _ => w859181 _ _) (Eventually.of_forall fun i => ?_)
  -- PORT: the instances their `Measure.map` gives every map (see `w_port_map`)
  have : IsProbabilityMeasure (w682678.map fun ω => (Z i ω, fun β => V β i ω)) :=
    w_port_map ((l i).v908891 (w080701.Loc.v361912 fun β => l' β i))
  have : IsProbabilityMeasure (w682678.map (Z i)) := w_port_map (l i)
  have : IsProbabilityMeasure (w682678.map fun ω β => V β i ω) := w_port_map (w080701.Loc.v361912 fun β => l' β i)
  set w863079 := w682678.map fun ω β => V β i ω
"""))
E.append(("""  set g : ℤ × β → ℤ × β := fun c => (c.1 + f c.2, c.2)
""", """  -- PORT: the instances their `Measure.map` gives every map (see `w_port_map`)
  have : IsProbabilityMeasure (w682678.map fun ω => (Z ω + f (V ω), V ω)) :=
    w_port_map ((l.v908891 l').comp fun c => (c.1 + f c.2, c.2))
  have : IsProbabilityMeasure (w682678.map fun ω => (Z ω, V ω)) := w_port_map (l.v908891 l')
  have : IsProbabilityMeasure (w682678.map V) := w_port_map l'
  set g : ℤ × β → ℤ × β := fun c => (c.1 + f c.2, c.2)
"""))
E.append(("""  have w623877 := w512642 (l.v908891 l') (Prod.map f id) (p.prod (w682678.map V))
""", """  -- PORT: the instances their `Measure.map` gives every map (see `w_port_map`)
  have : IsProbabilityMeasure (w682678.map fun ω => (f (Z ω), V ω)) := w_port_map ((l.v908891 l').comp (Prod.map f id))
  have : IsProbabilityMeasure (w682678.map fun ω => (Z ω, V ω)) := w_port_map (l.v908891 l')
  have : IsProbabilityMeasure (w682678.map V) := w_port_map l'
  have w623877 := w512642 (l.v908891 l') (Prod.map f id) (p.prod (w682678.map V))
"""))
E.append(("""  have w797567 : Loc fun ω => (X ω % (Q : ℤ), V ω) := (l.comp (· % (Q : ℤ))).v908891 l'
""", """  have w797567 : Loc fun ω => (X ω % (Q : ℤ), V ω) := (l.comp (· % (Q : ℤ))).v908891 l'
  -- PORT: the instances their `Measure.map` gives every map (see `w_port_map`)
  have : IsProbabilityMeasure (w682678.map fun ω => ((W ω / (Q : ℤ), X ω % (Q : ℤ)), V ω)) :=
    w_port_map ((lq.v908891 w797567).comp fun c => ((c.1, c.2.1), c.2.2))
  have : IsProbabilityMeasure (w682678.map W) := w_port_map w271016
  have : IsProbabilityMeasure (w682678.map fun ω => (X ω, V ω)) := w_port_map (l.v908891 l')
  have : IsProbabilityMeasure (w682678.map V) := w_port_map l'
  have : IsProbabilityMeasure (w682678.map fun ω => W ω / (Q : ℤ)) := w_port_map lq
  have : IsProbabilityMeasure (w682678.map fun ω => (X ω % (Q : ℤ), V ω)) := w_port_map w797567
"""))
for a, b in E:
    assert s.count(a) == 1, (a[:60], s.count(a))
    s = s.replace(a, b)
open(f'{T}/M19073_try.lean', 'w', encoding='utf-8').write(s)
