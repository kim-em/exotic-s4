module

public import ExoticS4.Lib.Movie.FiniteModelReading
public import ExoticS4.Lib.Movie.SubstitutionCuts
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam

/-!
# Relative comparison on common movie bands

F l.582–601 and 692–700. A height-preserving realization restricts to any
closed subband with its full defining germ, including the germs at its new
end levels. On an overlap, two readings of the same embedded sheet compare
by running their actual realizations in succession, the second in reverse.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped ContDiff Manifold Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S T S' T' : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)}

namespace RelativeSlabRealization

private theorem final_height (r : RelativeSlabRealization S T C) (p : SlabSpace V) :
    (r.motion.final p).1 = p.1 := by
  simpa only [Diffeotopy.final_apply] using r.height 1 p

private theorem carrier_eq (r : RelativeSlabRealization S T C) :
    T.carrier = r.motion.final '' S.carrier := r.germ.1

/-- Recut a realization at any specified set of heights. The defining map
is retained on a neighbourhood of the new carrier, even at the cuts
(F l.692–700). -/
def restrictLevels (r : RelativeSlabRealization S T C) (levels : Set ℝ) :
    RelativeSlabRealization (S.restrictRegion (Prod.fst ⁻¹' levels))
      (T.restrictRegion (Prod.fst ⁻¹' levels)) C where
  motion := r.motion
  support := r.support
  compact := r.compact
  outside := r.outside
  fixed := r.fixed
  height := r.height
  germ := (SurfaceData.sameGerm_map_iff _ _ r.motion.final.toHomeomorph).mpr
    ⟨by
      exact calc
        T.carrier ∩ (Prod.fst ⁻¹' levels) =
            r.motion.final '' S.carrier ∩ (Prod.fst ⁻¹' levels) :=
          congrArg (· ∩ (Prod.fst ⁻¹' levels)) r.germ.1
        _ = r.motion.final '' (S.carrier ∩ (r.motion.final ⁻¹' (Prod.fst ⁻¹' levels))) :=
          (Set.image_inter_preimage _ _ _).symm
        _ = r.motion.final '' (S.carrier ∩ (Prod.fst ⁻¹' levels)) :=
          congrArg (r.motion.final '' ·) (congrArg (S.carrier ∩ ·)
            (Set.preimage_preimage.trans (congrArg (· ⁻¹' levels) (funext r.final_height)))),
      r.pulls_back_germ.filter_mono (nhdsSet_mono inter_subset_left)⟩

/-- Compare two realizations of the same framed band. The ambient motion
retains the protected region and preserves height, including at all
intermediate times (F l.596–601). -/
def compare (r : RelativeSlabRealization S T C) (s : RelativeSlabRealization S' T' C)
    (h : T.SameGerm T') : RelativeSlabRealization S S' C where
  motion := r.motion.concat s.motion.reverse le_rfl
  support := r.support ∪ s.support
  compact := r.compact.union s.compact
  outside t p hp := by
    simp only [Diffeotopy.concat_apply, r.outside _ _ (fun h => hp (Or.inl h)),
      Diffeotopy.reverse_apply, s.motion.symm_apply_eq_self_iff.mpr
        (s.outside _ _ (fun h => hp (Or.inr h))), s.outside _ _ (fun h => hp (Or.inr h))]
  fixed t p hp := by
    simp only [Diffeotopy.concat_apply, r.fixed _ _ hp, Diffeotopy.reverse_apply,
      s.motion.symm_apply_eq_self_iff.mpr (s.fixed _ _ hp), s.fixed _ _ hp]
  height t p := by
    simp only [Diffeotopy.concat_apply, Diffeotopy.reverse_apply, s.height,
      show ∀ q, (s.motion.symm (1, q)).1 = q.1 from fun q =>
        (s.height 1 _).symm.trans
          (congrArg Prod.fst (s.motion.apply_symm_apply_mk 1 q)), r.height]
  germ := (SurfaceData.sameGerm_map_iff _ _
    (r.motion.concat s.motion.reverse le_rfl).final.toHomeomorph).mpr
    ⟨by
      simp only [Diffeotopy.final_concat, Diffeotopy.final_reverse,
        Diffeomorph.coe_toHomeomorph, Diffeomorph.coe_trans, Set.image_comp,
        ← r.carrier_eq, h.1, s.carrier_eq, Set.image_image, Diffeomorph.symm_apply_apply,
        Set.image_id'],
      by
        have hnear : ∀ᶠ x in 𝓝ˢ T'.carrier,
            T'.f x = S'.f (s.motion.final.symm x) := s.germ.2
        have himage : r.motion.final.toHomeomorph.symm '' T.carrier = S.carrier := by
          simp only [show (⇑r.motion.final.toHomeomorph.symm) = ⇑r.motion.final.symm from rfl,
            r.carrier_eq, Set.image_image, Diffeomorph.symm_apply_apply, Set.image_id']
        have hmatch : T.f =ᶠ[𝓝ˢ T.carrier] fun x => S'.f (s.motion.final.symm x) :=
          h.2.trans (h.1.symm ▸ hnear)
        have hpull : (fun x => T.f (r.motion.final x)) =ᶠ[𝓝ˢ S.carrier]
            fun x => S'.f (s.motion.final.symm (r.motion.final x)) := by
          simpa only [himage, Homeomorph.symm_symm, Diffeomorph.coe_toHomeomorph,
            Filter.EventuallyEq] using
            (eventually_nhdsSet_image_symm r.motion.final.toHomeomorph.symm hmatch)
        simpa only [Diffeotopy.final_concat, Diffeotopy.final_reverse,
          Diffeomorph.coe_toHomeomorph, Diffeomorph.coe_trans, Function.comp_apply,
          Filter.EventuallyEq] using
          hpull.symm.trans r.pulls_back_germ⟩

/-- The comparison has stationary time end collars. -/
theorem compare_isCollared (r : RelativeSlabRealization S T C)
    (s : RelativeSlabRealization S' T' C) (h : T.SameGerm T') :
    (r.compare s h).motion.IsCollared :=
  Diffeotopy.isCollared_concat _ _ le_rfl

/-- A cut missing a compact motion support has a uniform open stationary
height collar, valid for the full spatial slice and every time (F l.698–700). -/
theorem fixed_near_height (r : RelativeSlabRealization S T C) {z : ℝ}
    (hz : z ∉ Prod.fst '' r.support) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t p, p.1 ∈ Metric.ball z δ → r.motion (t, p) = p :=
  let ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (r.compact.image continuous_fst).isClosed.isOpen_compl z hz
  ⟨δ, hδ, fun t p hp => r.outside t p fun h => hball hp ⟨p, h, rfl⟩⟩

/-- If the source carrier misses the support, the comparison is stationary
on a neighbourhood of the carrier and the two full germs agree. -/
theorem sameGerm_of_disjoint_support (r : RelativeSlabRealization S T C)
    (hd : Disjoint S.carrier r.support) : S.SameGerm T :=
  have hout : ∀ᶠ p in 𝓝ˢ S.carrier, p ∉ r.support :=
    r.compact.isClosed.isOpen_compl.mem_nhdsSet.mpr (Set.disjoint_left.mp hd)
  have hnear : ∀ᶠ p in 𝓝ˢ S.carrier, r.motion.final p = p :=
    hout.mono fun p hp => (Diffeotopy.final_apply _ _).trans (r.outside 1 p hp)
  ⟨(r.carrier_eq.trans ((Set.image_congr fun p hp => hnear.self_of_nhdsSet p hp).trans
      (Set.image_id' S.carrier))).symm,
    (r.pulls_back_germ.and hnear).mono fun _ ⟨h, he⟩ => h.symm.trans (congrArg T.f he)⟩

end RelativeSlabRealization

section CommonBand

variable {M : Type*} {e : M → SlabSpace V} {f : M → ℝ}
  {normal : SlabSpace V → E2} {a b c d : ℝ}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Restricting an embedded slab to heights in its band gives the actual
carrier at those heights with the original defining map (F l.692–700). -/
theorem restrictLevels_embeddedSlab (height : ∀ x, (e x).1 = f x)
    (levels : Set ℝ) (hle : levels ⊆ Icc a b) :
    (embeddedSlab e normal f a b).restrictRegion (Prod.fst ⁻¹' levels) =
      ⟨e '' (f ⁻¹' levels), normal⟩ := by
  simp only [SurfaceData.restrictRegion, embeddedSlab, ← Set.image_inter_preimage,
    Set.preimage_preimage, show (fun x => (e x).1) = f from funext height, ← Set.preimage_inter,
    Set.inter_eq_right.mpr hle]

/-- Compare readings on any common set of heights in their supplied bands,
including closed subbands and singleton levels. The two band endpoints and
the movie traces may differ (F l.596–601 and 692–700). -/
def RelativeSlabRealization.compareOnCommonBand
    (r : RelativeSlabRealization S (embeddedSlab e normal f a b) C)
    (s : RelativeSlabRealization S' (embeddedSlab e normal f c d) C)
    (height : ∀ x, (e x).1 = f x) (levels : Set ℝ)
    (hr : levels ⊆ Icc a b) (hs : levels ⊆ Icc c d) :
    RelativeSlabRealization (S.restrictRegion (Prod.fst ⁻¹' levels))
      (S'.restrictRegion (Prod.fst ⁻¹' levels)) C :=
  (r.restrictLevels levels).compare (s.restrictLevels levels)
    ((restrictLevels_embeddedSlab height levels hr).trans
      (restrictLevels_embeddedSlab height levels hs).symm ▸ SurfaceData.SameGerm.refl _)

/-- If both readings are collared at these heights, their recut surfaces
have the same germ. The original band endpoints may differ, as for two
adjacent clips with one common endpoint (F l.698–700). -/
theorem CollaredSlabRealization.sameGerm_onCommonCuts
    (r : CollaredSlabRealization S (embeddedSlab e normal f a b) C a b)
    (s : CollaredSlabRealization S' (embeddedSlab e normal f c d) C c d)
    (height : ∀ x, (e x).1 = f x) (levels : Set ℝ)
    (hr : levels ⊆ Icc a b) (hs : levels ⊆ Icc c d)
    (hr' : Disjoint levels (Ioo a b)) (hs' : Disjoint levels (Ioo c d)) :
    (S.restrictRegion (Prod.fst ⁻¹' levels)).SameGerm
      (S'.restrictRegion (Prod.fst ⁻¹' levels)) :=
  (r.val.compareOnCommonBand s.val height levels hr hs).sameGerm_of_disjoint_support
    (Set.disjoint_left.mpr fun _ hp h => h.elim
      (fun h => Set.disjoint_left.mp hr' hp.2 (r.property.support h))
      (fun h => Set.disjoint_left.mp hs' hp.2 (s.property.support h)))

end CommonBand

namespace CollaredFlagSlice

open Gl2.Tangle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold (𝓘(ℝ, FlagSourcePlane)) ∞ M] [T2Space M]
  {A : FlagFamily M} {s : ℝ} {R : Type*} [CommRing R] {P : Gl2.Pigments R}
  {k Label : Type*} {T : LocalTemplates P k Label} {C₀ : Type} {B : DiagramBoundary C₀}
  {G : MovieTrace T FlagProjectionSpace} {a b lo hi : ℝ} {D E : FramedDiagram P k B}
  {normal : SlabSpace FlagProjectionSpace → E2} {collars : Set FlagProjectionSpace}
  {trace : SurfaceData (SlabSpace FlagProjectionSpace)}

/-- The actual adapted flag reading compares to any supplied trace realized
on the same slice in the chosen context. The cut heights can be any common
subset of their two bands (F l.596–601 and 692–700). -/
def compareSupplied (g : CollaredFlagSlice A s G normal collars lo hi D E)
    (r : RelativeSlabRealization trace (embeddedSlab (A.slabEmbedding s) normal (A.height s) a b)
      (univ ×ˢ collars)) (levels : Set ℝ) (hr : levels ⊆ Icc a b) (hg : levels ⊆ Icc lo hi) :
    RelativeSlabRealization (trace.restrictRegion (Prod.fst ⁻¹' levels))
      ((G.trace lo hi g.readMovie).restrictRegion (Prod.fst ⁻¹' levels)) (univ ×ˢ collars) :=
  r.compareOnCommonBand g.realize.val (fun _ => rfl) levels hr hg

end CollaredFlagSlice

end ExoticS4.Movie
