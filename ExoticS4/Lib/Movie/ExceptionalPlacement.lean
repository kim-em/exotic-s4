module

public import ExoticS4.Lib.Movie.TraceAssembly
public import ExoticS4.Lib.Movie.PresentationRecut

/-!
# Relative placement of decorated exceptional readings

F l.582–586 and 596–601. A supported comparison of local framed clips
extends to a comparison of their placed movies. It fixes the open exterior,
preserves the whole normal germ on the overlap, and keeps the chosen heights.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Set TauCeti Gl2.Tangle
open scoped ContDiff Manifold Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S T : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)}

namespace RelativeSlabRealization

/-- F l.584–586. Put the comparison in the chosen height-preserving ambient
coordinates, including its compact support and its protected region. -/
def place (r : RelativeSlabRealization S T C)
    (e : (SlabSpace V) ≃ₘ⟮slabModel V, slabModel V⟯ (SlabSpace V))
    (height : ∀ p, (e p).1 = p.1) :
    RelativeSlabRealization (S.map e.toEquiv) (T.map e.toEquiv) (e '' C) where
  motion := r.motion.transDiffeomorph e
  support := e '' r.support
  compact := r.compact.image e.continuous
  outside t p hp := by
    simpa only [Diffeotopy.transDiffeomorph_apply, e.apply_symm_apply] using
      congrArg e (r.outside t (e.symm p)
        (fun h => hp ⟨e.symm p, h, e.apply_symm_apply p⟩))
  fixed t p hp := by
    exact Exists.elim hp fun x (hx : x ∈ C ∧ e x = p) => hx.2 ▸
      (show r.motion.transDiffeomorph e (t, e x) = e x by
        simp only [Diffeotopy.transDiffeomorph_apply, e.symm_apply_apply, r.fixed t x hx.1])
  height t p := by
    simp only [Diffeotopy.transDiffeomorph_apply, height, r.height,
      ← height (e.symm p), e.apply_symm_apply]
  germ := (SurfaceData.sameGerm_map_iff _ _ (r.motion.transDiffeomorph e).final.toHomeomorph).mpr
    ⟨by
      simp only [SurfaceData.map, Diffeomorph.coe_toEquiv, Diffeomorph.coe_toHomeomorph,
        Diffeotopy.final_transDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
        r.germ.1, Set.image_image, e.symm_apply_apply],
    by
      simpa only [SurfaceData.map, Diffeomorph.coe_toEquiv, Diffeomorph.coe_toHomeomorph,
        Diffeomorph.toEquiv_coe_symm, ← Diffeomorph.symm_toHomeomorph,
        Diffeotopy.final_transDiffeomorph, Diffeomorph.coe_trans,
        Function.comp_apply, e.symm_apply_apply] using
        (eventually_nhdsSet_image_symm e.toHomeomorph r.pulls_back_germ)⟩

/-- Restrict the comparison to an invariant open chart side, retaining the
defining equation at every point of the restricted carrier (F l.584–586). -/
private theorem germ_restrict (r : RelativeSlabRealization S T C) (U : Set (SlabSpace V))
    (hU : r.motion.final ⁻¹' U = U) :
    (T.restrictRegion U).SameGerm
      ((S.restrictRegion U).map r.motion.final.toEquiv) :=
  (SurfaceData.sameGerm_map_iff _ _ r.motion.final.toHomeomorph).mpr
    ⟨calc
      T.carrier ∩ U = r.motion.final '' S.carrier ∩ U :=
        congrArg (· ∩ U) r.germ.1
      _ = r.motion.final '' (S.carrier ∩ r.motion.final ⁻¹' U) :=
        (Set.image_inter_preimage _ _ _).symm
      _ = r.motion.final '' (S.carrier ∩ U) :=
        congrArg (fun W => r.motion.final '' (S.carrier ∩ W)) hU,
      r.pulls_back_germ.filter_mono (nhdsSet_mono inter_subset_left)⟩

/-- A set containing the entire support is invariant under the final map. -/
private theorem preimage_eq_of_support_subset (r : RelativeSlabRealization S T C)
    {U : Set (SlabSpace V)} (hU : r.support ⊆ U) : r.motion.final ⁻¹' U = U :=
  Set.ext fun x =>
    ⟨fun hx => Classical.byContradiction fun hout =>
      hout ((show r.motion.final x = x by
        simpa only [Diffeotopy.final_apply] using r.outside 1 x (fun hk => hout (hU hk))) ▸ hx),
    fun hx => r.motion.mapsTo_final_of_eqOn_compl hU (fun t y hy => r.outside t y hy) hx⟩

end RelativeSlabRealization

namespace TraceExterior

/-- The placed extension is the full-germ paste of its two open chart
restrictions (F l.584–586). -/
private theorem attach_pastes (E : TraceExterior V) (S : SurfaceData (SlabSpace V))
    (h : AgreeOn (S.map E.placement.toEquiv) E.exterior
      (E.innerDomain ∩ E.outerDomain)) :
    SurfaceData.Pastes (E.attach S)
      ((S.map E.placement.toEquiv).restrictRegion E.innerDomain)
      (E.exterior.restrictRegion E.outerDomain) :=
  ⟨rfl,
    (show ∀ᶠ p in 𝓝ˢ ((S.map E.placement.toEquiv).restrictRegion E.innerDomain).carrier,
        p ∈ E.innerDomain from E.innerDomain.isOpen.mem_nhdsSet.mpr inter_subset_right).mono
      (fun p hp => (pasteSurface_agree_left h p hp).2),
    (show ∀ᶠ p in 𝓝ˢ (E.exterior.restrictRegion E.outerDomain).carrier,
        p ∈ E.outerDomain from E.outerDomain.isOpen.mem_nhdsSet.mpr inter_subset_right).mono
      (fun p hp => (pasteSurface_agree_right h p hp).2)⟩

/-- F l.584–586 and 596–601. Extend a supported comparison to the placed
clips. The ambient motion acts on the core, fixes the entire exterior and
transports the full pasted germ. Both original open overlaps must match. -/
def realize (E : TraceExterior V) (r : RelativeSlabRealization S T C)
    (source_agrees : AgreeOn (S.map E.placement.toEquiv) E.exterior
      (E.innerDomain ∩ E.outerDomain))
    (target_agrees : AgreeOn (T.map E.placement.toEquiv) E.exterior
      (E.innerDomain ∩ E.outerDomain))
    (room : E.placement '' r.support ⊆ (E.innerDomain : Set _) \ E.outerDomain) :
    RelativeSlabRealization (E.attach S) (E.attach T)
      (E.placement '' C ∪ (E.outerDomain : Set _)) :=
  let placed := r.place E.placement E.height_eq
  { motion := placed.motion
    support := placed.support
    compact := placed.compact
    outside := placed.outside
    fixed := fun t x hx => hx.elim (placed.fixed t x)
      (fun he => placed.outside t x (fun hs => (room hs).2 he))
    height := placed.height
    germ := by
      simpa only [show placed.motion.final.toHomeomorph.trans (Homeomorph.refl _) =
          placed.motion.final.toHomeomorph from Homeomorph.ext fun _ => rfl,
          Diffeomorph.toHomeomorph_toEquiv] using
        (E.attach_pastes S source_agrees).transport (E.attach_pastes T target_agrees)
          placed.motion.final.toHomeomorph (Homeomorph.refl _) placed.compact.isClosed
          (L := ∅) isClosed_empty (disjoint_empty _)
          (fun x hx => by simpa only [Diffeomorph.coe_toHomeomorph, Diffeotopy.final_apply]
            using placed.outside 1 x hx)
          (fun _ _ => rfl) (disjoint_empty _)
          (Set.disjoint_left.mpr fun _ he hs => (room hs).2 he.2)
          (placed.germ_restrict E.innerDomain
            (placed.preimage_eq_of_support_subset (fun _ hs => (room hs).1)))
          ((SurfaceData.sameGerm_map_iff _ _ (Homeomorph.refl _)).mpr
            ⟨(Set.image_id' _).symm, Eventually.of_forall fun _ => rfl⟩) }

end TraceExterior

namespace MovieTrace.Templates

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  {L : LocalTemplates P k Label} {A A' : Type} {B : DiagramBoundary A}
  {B' : DiagramBoundary A'} {D F : FramedDiagram P k B}

/-- F l.582–586 and 596–601. For an independently chosen decorated context,
the supported core comparison extends to the traces of the actual context
movies and its support stays fixed after restricting to the selected band. -/
def realizeInContext (G : Templates L V) (a b : ℝ)
    (H : FramedContext P k B B') (hH : L.exterior H) (u v : FramedMovie L D F)
    (r : RelativeSlabRealization (G.extend a b u) (G.extend a b v) C)
    (source_agrees : let E := G.exterior a b H hH
      AgreeOn ((G.extend a b u).map E.placement.toEquiv) E.exterior
        (E.innerDomain ∩ E.outerDomain))
    (target_agrees : let E := G.exterior a b H hH
      AgreeOn ((G.extend a b v).map E.placement.toEquiv) E.exterior
        (E.innerDomain ∩ E.outerDomain))
    (room : let E := G.exterior a b H hH
      E.placement '' r.support ⊆ (E.innerDomain : Set _) \ E.outerDomain) :
    let E := G.exterior a b H hH
    RelativeSlabRealization ((ofTemplates G).trace a b (.inContext H hH u))
      ((ofTemplates G).trace a b (.inContext H hH v))
      (E.placement '' C ∪ (E.outerDomain : Set _)) :=
  ((G.exterior a b H hH).realize r source_agrees target_agrees room).restrictLevels (Icc a b)

/-- F l.582–586 and 596–601. A local diagram recut with a supported ambient
comparison and matching open exterior collars at both ends. The local step
comes from the chosen template language. -/
def SupportedContextRecut (G : Templates L V) (a b : ℝ)
    (H : FramedContext P k B B') (hH : L.exterior H)
    (C : Set (SlabSpace V)) (recut : FramedMovie L D F → FramedMovie L D F → Prop)
    (u v : FramedMovie L D F) : Prop :=
  let E := G.exterior a b H hH
  recut u v ∧
    ∃ r : RelativeSlabRealization (G.extend a b u) (G.extend a b v) C,
      E.placement '' r.support ⊆ (E.innerDomain : Set _) \ E.outerDomain ∧
      AgreeOn ((G.extend a b u).map E.placement.toEquiv) E.exterior
        (E.innerDomain ∩ E.outerDomain) ∧
      AgreeOn ((G.extend a b v).map E.placement.toEquiv) E.exterior
        (E.innerDomain ∩ E.outerDomain)

/-- F l.599–601. Place a finite sequence of calibrated local recuts, such as
those on one side of an exceptional chart. The context rule receives the
actual full-germ realization at each step. -/
theorem comparePlacedRecuts (G : Templates L V) (a b : ℝ)
    (H : FramedContext P k B B') (hH : L.exterior H)
    {recut : FramedMovie L D F → FramedMovie L D F → Prop}
    {step : FramedMovie L (H.plug D) (H.plug F) → FramedMovie L (H.plug D) (H.plug F) → Prop}
    (admit : let E := G.exterior a b H hH
      ∀ u v, recut u v →
        Nonempty (RelativeSlabRealization ((ofTemplates G).trace a b (.inContext H hH u))
          ((ofTemplates G).trace a b (.inContext H hH v))
          (E.placement '' C ∪ (E.outerDomain : Set _))) →
        step (.inContext H hH u) (.inContext H hH v))
    {u v : FramedMovie L D F}
    (chain : Relation.EqvGen (G.SupportedContextRecut a b H hH C recut) u v) :
    Relation.EqvGen step (.inContext H hH u) (.inContext H hH v) :=
  Relation.EqvGen.rec
    (fun u v h => h.2.elim fun r hr =>
      .rel _ _ (admit u v h.1 ⟨G.realizeInContext a b H hH u v r hr.2.1 hr.2.2 hr.1⟩))
    (fun _ => .refl _)
    (fun _ _ _ h => .symm _ _ h)
    (fun _ _ _ _ _ h₁ h₂ => .trans _ _ _ h₁ h₂) chain

end MovieTrace.Templates
end ExoticS4.Movie
