/-
Constructing framed regular-slab products from exact spatial extension (F l.587–598).
-/
module

public import ExoticS4.Lib.Movie.FramedSpatialTransport
public import ExoticS4.Lib.Movie.PaddedSlabs
public import ExoticS4.Lib.Movie.SlabRealization
import Mathlib.Topology.Metrizable.Basic

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Filter TauCeti
open scoped Manifold ContDiff Topology

variable {V : Type} {E H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  {e : M → SlabSpace V} {N : SlabSpace V → E2} {f : M → ℝ} {a b : ℝ} {C : Set V}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Convert the constructed source pullback equality to the existing target
normal-germ field, without changing that field or the reader (F l.596–598). -/
theorem nonempty_regularSlabProduct_of_pullback (D : RegularSlabFlow I f a b)
    (P : SpatialTransport V a C) (κ : SlabClock a b)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) (hheight : ∀ x, (e x).1 = f x)
    (hpaths : ∀ x, f x = a → ∀ s ∈ Icc a b,
      P.motion s (e x).2 = (e (D.flow (a - s) x)).2)
    (hκ : ∀ᶠ s in 𝓝ˢ (Icc a b), κ.clock s = s)
    (hN : ∀ᶠ p in 𝓝ˢ (lowerProduct e N f a b).carrier,
      N (p.1, P.motion p.1 p.2) = N (a, p.2)) :
    Nonempty (RegularSlabProduct e N D C) := by
  have hpoint {x : M} (hx : f x = a) {s : ℝ} (hs : s ∈ Icc a b) :
      (P.ambientMotion κ).final (s, (e x).2) = e (D.flow (a - s) x) :=
    (P.final_on_band κ hs _).trans
      (Prod.ext ((hheight _).trans (D.height_ascending hf hab hx hs)).symm (hpaths x hx s hs))
  have hcarrier : (embeddedSlab e N f a b).carrier =
      (P.ambientMotion κ).final '' (lowerProduct e N f a b).carrier := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      let q := D.bandProduct hf hab ⟨x, hx⟩
      refine ⟨((q.2 : ℝ), (e q.1).2), ⟨q.2.property, ⟨q.1, q.1.property, rfl⟩⟩, ?_⟩
      exact (hpoint q.1.property q.2.property).trans (by
        simpa only [q, RegularSlabFlow.bandProduct, Flow.coe_bandHomeomorph_symm_apply] using
          congrArg (fun z : f ⁻¹' Icc a b => e z)
            ((D.bandProduct hf hab).symm_apply_apply ⟨x, hx⟩))
    · rintro ⟨⟨s, y⟩, ⟨hs, x, hx, rfl⟩, rfl⟩
      exact ⟨D.flow (a - s) x,
        show f (D.flow (a - s) x) ∈ Icc a b from
          (D.height_ascending hf hab hx (show s ∈ Icc a b from hs)).symm ▸ hs,
        (hpoint hx hs).symm⟩
  obtain ⟨J, hJ, hband, hclock⟩ := eventually_nhdsSet_iff_exists.mp hκ
  have hκprod : ∀ᶠ p in 𝓝ˢ (lowerProduct e N f a b).carrier, κ.clock p.1 = p.1 :=
    Filter.mem_of_superset ((hJ.prod isOpen_univ).mem_nhdsSet.mpr
      (Set.prod_mono hband (subset_univ _))) (fun p hp => hclock p.1 hp.1)
  have hpull : ∀ᶠ p in 𝓝ˢ (lowerProduct e N f a b).carrier,
      (embeddedSlab e N f a b).f ((P.ambientMotion κ).final p) =
        (lowerProduct e N f a b).f p := by
    filter_upwards [hN, hκprod] with p hp hk
    rcases p with ⟨s, y⟩
    simpa [embeddedSlab, lowerProduct, Diffeotopy.final_apply,
      SpatialTransport.ambientMotion_apply, hk] using hp
  exact ⟨⟨P, κ, hpaths, ((SurfaceData.sameGerm_map_iff
    (lowerProduct e N f a b) (embeddedSlab e N f a b)
      (P.ambientMotion κ).final.toHomeomorph).mpr ⟨hcarrier, hpull⟩).2⟩⟩


omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The empty lower-level case uses identity spatial transport; the intrinsic
band product proves the entire closed band is empty, including when `a=b`. -/
theorem nonempty_regularSlabProduct_of_isEmpty (D : RegularSlabFlow I f a b)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) (hheight : ∀ x, (e x).1 = f x)
    [IsEmpty {x : M // f x = a}] : Nonempty (RegularSlabProduct e N D C) := by
  let P : SpatialTransport V a C :=
    { motion := fun _ => Diffeomorph.refl _ _ _
      smooth := contMDiff_snd
      smooth_symm := contMDiff_snd
      at_base := fun _ => rfl
      support := ∅
      compact := isCompact_empty
      outside := fun _ _ _ => rfl
      fixed := fun _ _ _ => rfl }
  have hEmpty : f ⁻¹' {a} = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    isEmptyElim (⟨x, hx⟩ : {x : M // f x = a})
  obtain ⟨κ, hκ⟩ := SlabClock.exists_near_band a b
  refine nonempty_regularSlabProduct_of_pullback D P κ hf hab hheight
    (fun x hx _ _ => isEmptyElim (⟨x, hx⟩ : {x : M // f x = a})) hκ ?_
  simp [lowerProduct, hEmpty]

omit [T2Space M] in
/-- F l.587–598: the padded stored regular-level family constructs an actual
`RegularSlabProduct`, including its existing full target normal-germ field.
Only the original normal submersion data on a genuine open window are inputs. -/
theorem nonempty_regularSlabProduct_of_exactWindow [FiniteDimensional ℝ V]
    (D : RegularSlabFlow I f a b)
    (he : Manifold.IsSmoothEmbedding I (slabModel V) ∞ e)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (ha : IsRegularValue I 𝓘(ℝ) f a) {n : ℕ}
    (hn : Module.finrank ℝ E - Module.finrank ℝ ℝ = n)
    (hc : IsCompact (f ⁻¹' Icc a b)) (hab : a ≤ b) (hheight : ∀ x, (e x).1 = f x)
    {S : TopologicalSpace.Opens ℝ} {l r : ℝ}
    (hla : l < a) (hbr : b < r) (hS : Icc l r ⊆ S)
    (hs : ∀ t : S, ∀ x, f x = a → f (D.flow (a - t) x) = t)
    {O : Set (S × V)} (hO : IsOpen O)
    (hqO : ∀ p : S × {x : M // f x = a}, (p.1, D.spatialLevelPath e (p.1, p.2)) ∈ O)
    (hN : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, E2) ∞
      (fun p : S × V => N (p.1, p.2)) O)
    (hzero : ∀ p : S × {x : M // f x = a}, N (p.1, D.spatialLevelPath e (p.1, p.2)) = 0)
    (hreg : ∀ p : S × {x : M // f x = a},
      IsRegularPoint (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, E2)
        (fun z : S × V => N (z.1, z.2)) (p.1, D.spatialLevelPath e (p.1, p.2)))
    (hdim : n + 2 = Module.finrank ℝ V)
    (hC : IsClosed C) (hOC : ∀ p ∈ O, p.2 ∉ C) :
    Nonempty (RegularSlabProduct e N D C) := by
  rcases isEmpty_or_nonempty {x : M // f x = a} with hL | hL
  · exact nonempty_regularSlabProduct_of_isEmpty D hf hab hheight
  · let := regularLevelChartedSpace (fun _ _ => hf.contMDiffAt.of_le (by simp)) ha hn
    have := isManifold_regularLevel (m := ∞) (by simp) (fun _ _ => hf.contMDiffAt) ha hn
    have hLc : IsCompact {x : M | f x = a} := hc.of_isClosed_subset
      (isClosed_eq hf.continuous continuous_const) (fun x hx =>
        (show f x ∈ Icc a b from ⟨(show f x = a from hx).ge,
          (show f x = a from hx).le.trans hab⟩))
    let : CompactSpace {x : M // f x = a} := isCompact_iff_compactSpace.mp hLc
    let : TopologicalSpace.PseudoMetrizableSpace M :=
      he.isEmbedding.isInducing.pseudoMetrizableSpace
    let : TopologicalSpace.PseudoMetrizableSpace {x : M // f x = a} :=
      (show Topology.IsInducing (Subtype.val : {x : M // f x = a} → M) from
        ⟨rfl⟩).pseudoMetrizableSpace
    obtain ⟨P, hP, hpull⟩ := exists_framedSpatialTransport hla hab hbr hS
      (D.isSmoothEmbedding_levelTrack he hf ha hn S hheight hs) hO hqO hN hzero hreg
      (by simpa using hdim) hC hOC
    have hcore : range (fun x : {x : M // f x = a} => D.spatialLevelPath e (a, x)) =
        (fun x => (e x).2) '' (f ⁻¹' {a}) := by
      ext y
      simp [RegularSlabFlow.spatialLevelPath]
    obtain ⟨κ, hκ⟩ := SlabClock.exists_near_band a b
    refine nonempty_regularSlabProduct_of_pullback D P κ hf hab hheight ?_ hκ ?_
    · intro x hx s hs'
      simpa only [RegularSlabFlow.spatialLevelPath, sub_self, Flow.map_zero_apply] using
        hP s hs' ⟨x, hx⟩
    · simpa only [lowerProduct, hcore] using hpull

end ExoticS4.Movie
