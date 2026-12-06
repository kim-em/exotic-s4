module

public import ExoticS4.Lib.Movie.TraceAssembly

/-!
# Stationary paths for placed slabs

F l.583–598, 698–713. A placement can include an ambient map, as in the
product coordinates of a regular strip. Once placed in a common ambient
chart, an exact reading of the original band admits the stationary ambient
path. Joining clips only uses their actual closed-band carriers and their
defining germs in the ambient neighbourhood of those carriers.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped ContDiff Manifold Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace RegularSlabProduct

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {f : M → ℝ} {a b : ℝ}
  {e : M → SlabSpace V} {N : SlabSpace V → E2} {C : Set V}
  {D : RegularSlabFlow I f a b} (P : RegularSlabProduct e N D C)

/-- F l.587–598. Place the regular strip using its exact-height spatial
suspension. Its subsequent ambient realization is stationary, including
at both cuts, with the original ordered defining germ. -/
def stationaryAfterPlacement (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hab : a ≤ b) (hheight : ∀ x, (e x).1 = f x) :
    CollaredSlabRealization
      ((lowerProduct e N f a b).map (P.spatial.ambientMotion P.clock).final.toEquiv)
      (embeddedSlab e N f a b) (univ ×ˢ C) a b := by
  have hg := P.carrier_eq hf hab hheight
  refine CollaredSlabRealization.stationary ?_ ⟨hg, P.normal_germ⟩
  intro p hp
  change p ∈ (P.spatial.ambientMotion P.clock).final '' (lowerProduct e N f a b).carrier at hp
  obtain ⟨x, hx, rfl⟩ := hg.symm ▸ hp
  change (e x).1 ∈ Icc a b
  rw [hheight]
  exact hx

end RegularSlabProduct

omit [NormedSpace ℝ V] in
/-- F l.596–598, 698–713. Two independently placed closed bands that read
one continuation produce the full germ of the joint band. At a point of
the common cut, both local ambient germ equations hold on neighbourhoods,
so the height switch in the defining map preserves their common germ. -/
theorem joinTrace_sameGerm {S L R : SurfaceData (SlabSpace V)} {a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b)
    (hL : (traceOn L (Icc a m)).SameGerm (traceOn S (Icc a m)))
    (hR : (traceOn R (Icc m b)).SameGerm (traceOn S (Icc m b))) :
    (traceOn (joinTrace L R m) (Icc a b)).SameGerm (traceOn S (Icc a b)) := by
  have hc := (PaddedMovieSeam.join_carrier (L := L) (R := R) ham hmb).trans
    ((congrArg₂ (· ∪ ·) hL.1 hR.1).trans (pastes_traceOn S ham hmb).carrier.symm)
  refine ⟨hc, hc.symm ▸ ?_⟩
  apply eventually_nhdsSet_iff_forall.mpr
  rintro p ⟨hpS, hp⟩
  have left (hm : p.1 ≤ m) : L.f =ᶠ[𝓝 p] S.f :=
    eventually_nhdsSet_iff_forall.mp hL.2 p (hL.1.symm ▸ ⟨hpS, hp.1, hm⟩)
  have right (hm : m ≤ p.1) : R.f =ᶠ[𝓝 p] S.f :=
    eventually_nhdsSet_iff_forall.mp hR.2 p (hR.1.symm ▸ ⟨hpS, hm, hp.2⟩)
  rcases lt_trichotomy p.1 m with h | h | h
  · have near : ∀ᶠ q : SlabSpace V in 𝓝 p, q.1 < m :=
      (isOpen_Iio.preimage continuous_fst).mem_nhds h
    exact (near.and (left h.le)).mono fun q hq => (joinTrace_f_left L R hq.1.le).trans hq.2
  · filter_upwards [left h.le, right h.ge] with q hl hr
    exact (le_or_gt q.1 m).elim
      (fun hq => (joinTrace_f_left L R hq).trans hl)
      (fun hq => (joinTrace_f_right L R hq).trans hr)
  · have near : ∀ᶠ q : SlabSpace V in 𝓝 p, m < q.1 :=
      (isOpen_Ioi.preimage continuous_fst).mem_nhds h
    exact (near.and (right h.le)).mono fun q hq => (joinTrace_f_right L R hq.1).trans hq.2

namespace MovieTrace.Templates

open Gl2.Tangle

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  {T : LocalTemplates P k Label} {ι : Type} {B : DiagramBoundary ι}

/-- F l.582–598, 698–713. A finite reading by placed slabs of one physical
continuation. Only the slabs' own closed bands are prescribed. The cut is
the one the trace interpreter uses for that pair of movies. -/
inductive PlacedSlabs (G : Templates T V) (S : SurfaceData (SlabSpace V)) :
    {D E : FramedDiagram P k B} → ℝ → ℝ → FramedMovie T D E → Prop where
  | leaf {D E : FramedDiagram P k B} {a b : ℝ} {clip : FramedMovie T D E}
      (germ : ((ofTemplates G).trace a b clip).SameGerm (traceOn S (Icc a b))) :
      PlacedSlabs G S a b clip
  | append {D E F : FramedDiagram P k B} {a m b : ℝ}
      {l : FramedMovie T D E} {r : FramedMovie T E F}
      (ham : a ≤ m) (hmb : m ≤ b) (cut : G.cut a b l r = m)
      (left : PlacedSlabs G S a m l) (right : PlacedSlabs G S m b r) :
      PlacedSlabs G S a b (.then l r)

namespace PlacedSlabs

variable {G : Templates T V} {S : SurfaceData (SlabSpace V)}
  {D E : FramedDiagram P k B} {a b : ℝ} {clip : FramedMovie T D E}

/-- F l.583–598, 698–713. The interpreted finite trace has the exact
carrier and full ordered defining germ of the original closed band. -/
theorem sameGerm (reading : G.PlacedSlabs S a b clip) :
    ((ofTemplates G).trace a b clip).SameGerm (traceOn S (Icc a b)) := by
  induction reading with
  | leaf germ => exact germ
  | append ham hmb cut _ _ hL hR =>
    simpa only [ofTemplates, Templates.extend, cut] using joinTrace_sameGerm ham hmb hL hR

/-- F l.596–598, 698–713. The interpreted append subdivides at the
physical cut, with the same full germ as its independently placed children. -/
theorem subdivision {F : FramedDiagram P k B} {m : ℝ}
    {left : FramedMovie T D E} {right : FramedMovie T E F}
    (ham : a ≤ m) (hmb : m ≤ b) (cut : G.cut a b left right = m)
    (l : G.PlacedSlabs S a m left) (r : G.PlacedSlabs S m b right) :
    (ofTemplates G).Subdivision a m b (.then left right) left right := by
  have whole := (PlacedSlabs.append ham hmb cut l r).sameGerm
  have hL : Icc a b ∩ Icc a m = Icc a m := inter_eq_right.mpr (Icc_subset_Icc le_rfl hmb)
  have hR : Icc a b ∩ Icc m b = Icc m b := inter_eq_right.mpr (Icc_subset_Icc ham le_rfl)
  refine ⟨ham, hmb, ofTemplates_carrier_in_band G _ a b, ?_, ?_⟩
  · exact (by simpa only [traceOn_traceOn, hL] using traceOn_sameGerm whole (Icc a m) :
      (traceOn ((ofTemplates G).trace a b (.then left right)) (Icc a m)).SameGerm
        (traceOn S (Icc a m))).trans l.sameGerm.symm
  · exact (by simpa only [traceOn_traceOn, hR] using traceOn_sameGerm whole (Icc m b) :
      (traceOn ((ofTemplates G).trace a b (.then left right)) (Icc m b)).SameGerm
        (traceOn S (Icc m b))).trans r.sameGerm.symm

/-- F l.596–598, 698–713. The same stationary motion works for the
independently placed leaves and their finite joined reading. -/
def realize (reading : G.PlacedSlabs S a b clip) (C : Set (SlabSpace V)) :
    CollaredSlabRealization ((ofTemplates G).trace a b clip) (traceOn S (Icc a b)) C a b :=
  CollaredSlabRealization.stationary (ofTemplates_carrier_in_band G clip a b)
    reading.sameGerm.symm

end PlacedSlabs
end MovieTrace.Templates

end ExoticS4.Movie
