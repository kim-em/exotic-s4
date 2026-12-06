/-
Reading the placed Morse graph with the original exterior (F l.583–598,
698–713).
-/
module

public import ExoticS4.Lib.Movie.MorseGraphPlacement
public import ExoticS4.Lib.Movie.PhysicalReadingSeams

/-!
# A stationary reading of the placed Morse graph

Keep the quadratic model in the common physical coordinates using the
placement chart. A compact core inside the chart leaves an open overlap
with the exterior. The transported graph, the exterior and every
subdivision then have the original defining germ.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MorseModel.FramedGraphPlacement

open Set Filter TauCeti
open scoped ContDiff Manifold Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {kind : Kind} {S : SurfaceData (SlabSpace V)} {x : SlabSpace V}
  (G : FramedGraphPlacement kind S x)

/-- F l.583–586. Place the reference graph back in the actual reading
coordinates. Only the image of its open chart is used. -/
def placed : SurfaceData (SlabSpace V) :=
  let model := framedGraph kind G.normalChart x.1 G.chart.target
  ⟨G.chart.source ∩ G.chart ⁻¹' model.carrier, model.f ∘ G.chart⟩

/-- F l.583–586. Placement gives the original carrier and ordered normal
equation throughout the core chart, including its side collar. -/
theorem placed_agrees : AgreeOn G.placed S G.chart.source := fun z hz =>
  let h := G.reads z hz
  ⟨⟨fun hp => h.2.1.mpr hp.2, fun hp => ⟨hz, h.2.1.mp hp⟩⟩, h.2.2⟩

/-- F l.583–586, 698–713. Attach the original exterior outside a chosen
compact part of the placed active core. -/
def withExterior {K : Set (SlabSpace V)} (hK : IsCompact K) : SurfaceData (SlabSpace V) :=
  (TraceExterior.ofPlacedCore S ⟨G.chart.source, G.chart.open_source⟩
    ⟨Kᶜ, hK.isClosed.isOpen_compl⟩).attach G.placed

/-- F l.583–586, 698–713. The attached core agrees with the original
continued sheet at every height and on all ordered normal offsets. -/
theorem withExterior_eq {K : Set (SlabSpace V)} (hK : IsCompact K)
    (hinside : K ⊆ G.chart.source) : G.withExterior hK = S := by
  have hcover : G.chart.source ∪ Kᶜ = univ :=
    eq_univ_of_forall fun z => (em (z ∈ K)).elim (fun hz => Or.inl (hinside hz)) Or.inr
  have h : AgreeOn (G.withExterior hK) S (G.chart.source ∪ Kᶜ) :=
    TraceExterior.attach_ofPlacedCore_agrees
      (U := ⟨G.chart.source, G.chart.open_source⟩)
      (W := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩) G.placed_agrees
  have hall : AgreeOn (G.withExterior hK) S univ := hcover ▸ h
  exact congrArg₂ SurfaceData.mk (Set.ext fun z => (hall z (mem_univ z)).1)
    (funext fun z => (hall z (mem_univ z)).2)

/-- F l.596–598, 698–713. Once the Morse core is placed by its chart and
the original exterior attached, its realization is stationary through
every cut and fixes every protected collar. -/
def stationaryRealization {K : Set (SlabSpace V)} (hK : IsCompact K)
    (hinside : K ⊆ G.chart.source) (C : Set (SlabSpace V)) (a b : ℝ) :
    CollaredSlabRealization (traceOn (G.withExterior hK) (Icc a b))
      (traceOn S (Icc a b)) C a b :=
  ⟨{ motion := Diffeotopy.refl (slabModel V) ∞ (SlabSpace V)
     support := ∅
     compact := isCompact_empty
     outside := fun t p _ => Diffeotopy.refl_apply (t, p)
     fixed := fun t p _ => Diffeotopy.refl_apply (t, p)
     height := fun t p => congrArg Prod.fst (Diffeotopy.refl_apply (t, p))
     germ := by
       rw [G.withExterior_eq hK hinside, Diffeotopy.final_refl]
       exact ⟨(image_id _).symm, EventuallyEq.rfl⟩ },
    ⟨inter_subset_right, empty_subset _⟩⟩

/-- F l.583–598. In finite-dimensional reading coordinates a compact core
can be chosen strictly inside the open graph placement around the event. -/
theorem exists_stationaryRealization [FiniteDimensional ℝ V] (C : Set (SlabSpace V)) (a b : ℝ) :
    ∃ (K : Set (SlabSpace V)) (hK : IsCompact K),
      x ∈ interior K ∧ K ⊆ G.chart.source ∧
      Nonempty (CollaredSlabRealization (traceOn (G.withExterior hK) (Icc a b))
        (traceOn S (Icc a b)) C a b) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (G.chart.open_source.mem_nhds G.mem_source)
  let K := Metric.closedBall x (r / 2)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hxK : x ∈ interior K := mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Metric.ball_mem_nhds x (half_pos hr)) Metric.ball_subset_closedBall)
  have hKG : K ⊆ G.chart.source := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  exact ⟨K, hk, hxK, hKG, ⟨G.stationaryRealization hk hKG C a b⟩⟩

end ExoticS4.Movie.MorseModel.FramedGraphPlacement
