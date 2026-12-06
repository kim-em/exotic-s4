module

public import ExoticS4.Lib.Movie.TraceSubdivision

/-!
# Pasting relative motions across a moving seam

F l.596–601 and 698–713. Relative height-preserving motions can be glued
when their actual ambient paths agree on a common open height collar.
The cut height can vary continuously over the motion.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped Manifold ContDiff Topology

variable {X Y : Type*} [TopologicalSpace X]

/-- Select the left map at and below the cut and the right map above it.
Applications use maps which agree on an open height band (F l.698–713). -/
def joinByHeight (height : X → ℝ) (m : ℝ) (f g : X → Y) : X → Y :=
  fun x => if height x ≤ m then f x else g x

namespace joinByHeight

variable {height : X → ℝ} {lo m hi : ℝ} {f g : X → Y} {A : Set X}

/-- The joined function agrees near the entire closed lower piece with
the supplied left continuation (F l.698–713). -/
theorem eventually_left (hh : Continuous height) (hm : m < hi)
    (h : EqOn f g (height ⁻¹' Ioo lo hi)) (hlo : lo ≤ m)
    (hA : A ⊆ height ⁻¹' Iic m) :
    joinByHeight height m f g =ᶠ[𝓝ˢ A] f :=
  (show ∀ᶠ x in 𝓝ˢ A, height x < hi from
    (isOpen_Iio.preimage hh).mem_nhdsSet.mpr (fun _ hx => (hA hx).trans_lt hm)).mono fun x hx =>
    if hl : height x ≤ m then ite_eq_left hl else
      (ite_eq_right hl).trans (h (show height x ∈ Ioo lo hi from
        ⟨hlo.trans_lt (lt_of_not_ge hl), hx⟩)).symm

/-- The joined function agrees near the entire closed upper piece with
the supplied right continuation (F l.698–713). -/
theorem eventually_right (hh : Continuous height) (hm : lo < m)
    (h : EqOn f g (height ⁻¹' Ioo lo hi)) (hhi : m < hi)
    (hA : A ⊆ height ⁻¹' Ici m) :
    joinByHeight height m f g =ᶠ[𝓝ˢ A] g :=
  (show ∀ᶠ x in 𝓝ˢ A, lo < height x from
    (isOpen_Ioi.preimage hh).mem_nhdsSet.mpr (fun _ hx => hm.trans_le (hA hx))).mono fun x hx =>
    if hl : height x ≤ m then
      (ite_eq_left hl).trans (h (show height x ∈ Ioo lo hi from
        ⟨hx, hl.trans_lt hhi⟩))
    else ite_eq_right hl

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace Y] [ChartedSpace H' Y]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}

/-- A join along a seam with open matching padding is smooth, including
on the cut itself (F l.596–601 and 698–713). -/
theorem contMDiff (hh : Continuous height) (hl : lo < m) (hr : m < hi)
    (h : EqOn f g (height ⁻¹' Ioo lo hi))
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g) :
    ContMDiff I J ∞ (joinByHeight height m f g) := by
  intro x
  exact (le_total (height x) m).elim
    (fun hx => hf.contMDiffAt.congr_of_eventuallyEq (by
      simpa only [nhdsSet_singleton] using
        eventually_left hh hr h hl.le (singleton_subset_iff.mpr hx)))
    (fun hx => hg.contMDiffAt.congr_of_eventuallyEq (by
      simpa only [nhdsSet_singleton] using
        eventually_right hh hl h hr (singleton_subset_iff.mpr hx)))

end joinByHeight

namespace RelativeSlabRealization

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S L R T L' R' : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)}
  {lo m hi : ℝ}

/-- Join the two ambient diffeotopies at height `m + offset t` at time `t`.
The open motion agreement also glues their inverses
(F l.596–601 and 698–713). -/
def joinMotion (l : RelativeSlabRealization L L' C) (r : RelativeSlabRealization R R' C)
    (offset : unitInterval → ℝ) (hc : Continuous offset) (hl : lo < m) (hr : m < hi)
    (h : ∀ t p, p.1 - offset t ∈ Ioo lo hi → l.motion (t, p) = r.motion (t, p)) :
    Diffeotopy (slabModel V) ∞ (SlabSpace V) := by
  let height (p : unitInterval × SlabSpace V) := p.2.1 - offset p.1
  have forward {U W : SurfaceData (SlabSpace V)} (s : RelativeSlabRealization U W C)
      (p : unitInterval × SlabSpace V) : height (s.motion.toDiffeomorph p) = height p :=
    congrArg₂ (· - ·) (s.height p.1 p.2) (congrArg offset (s.motion.fst_apply p))
  have inverse {U W : SurfaceData (SlabSpace V)} (s : RelativeSlabRealization U W C)
      (p : unitInterval × SlabSpace V) : height (s.motion.toDiffeomorph.symm p) = height p :=
    (forward s _).symm.trans (congrArg height (s.motion.toDiffeomorph.apply_symm_apply p))
  let f := l.motion.toDiffeomorph
  let g := r.motion.toDiffeomorph
  have hh : Continuous height := (continuous_fst.comp continuous_snd).sub
    (hc.comp continuous_fst)
  have hfg : EqOn f g (height ⁻¹' Ioo lo hi) := fun p hp =>
    Prod.ext ((l.motion.fst_apply p).trans (r.motion.fst_apply p).symm) (h p.1 p.2 hp)
  have hinv : EqOn f.symm g.symm (height ⁻¹' Ioo lo hi) := by
    intro p hp
    apply f.injective
    change f (f.symm p) = f (g.symm p)
    have hg : height (g.symm p) ∈ Ioo lo hi := (inverse r p).symm ▸ hp
    rw [Diffeomorph.apply_symm_apply, hfg hg, Diffeomorph.apply_symm_apply]
  refine
    { toDiffeomorph :=
        { toEquiv :=
            { toFun := joinByHeight height m f g
              invFun := joinByHeight height m f.symm g.symm
              left_inv := ?_
              right_inv := ?_ }
          contMDiff_toFun := joinByHeight.contMDiff hh hl hr hfg f.contMDiff g.contMDiff
          contMDiff_invFun :=
            joinByHeight.contMDiff hh hl hr hinv f.symm.contMDiff g.symm.contMDiff }
      fst_apply := ?_
      snd_apply_zero' := ?_ }
  · intro p
    by_cases hp : height p ≤ m
    · simp only [joinByHeight, ite_eq_left hp,
        ite_eq_left (show height (f p) ≤ m from (forward l p).symm ▸ hp),
        Diffeomorph.symm_apply_apply]
    · simp only [joinByHeight, ite_eq_right hp,
        ite_eq_right (show ¬ height (g p) ≤ m from (forward r p).symm ▸ hp),
        Diffeomorph.symm_apply_apply]
  · intro p
    by_cases hp : height p ≤ m
    · simp only [joinByHeight, ite_eq_left hp,
        ite_eq_left (show height (f.symm p) ≤ m from (inverse l p).symm ▸ hp),
        Diffeomorph.apply_symm_apply]
    · simp only [joinByHeight, ite_eq_right hp,
        ite_eq_right (show ¬ height (g.symm p) ≤ m from (inverse r p).symm ▸ hp),
        Diffeomorph.apply_symm_apply]
  · intro p
    by_cases hp : height p ≤ m
    · exact (congrArg Prod.fst (ite_eq_left hp)).trans (l.motion.fst_apply p)
    · exact (congrArg Prod.fst (ite_eq_right hp)).trans (r.motion.fst_apply p)
  · intro p
    by_cases hp : p.1 - offset 0 ≤ m
    · exact (congrArg Prod.snd (ite_eq_left hp)).trans (l.motion.apply_zero p)
    · exact (congrArg Prod.snd (ite_eq_right hp)).trans (r.motion.apply_zero p)

/-- On the entire band the joined path follows the selected local motion
at the exact original height and time (F l.698–713). -/
theorem joinMotion_apply (l : RelativeSlabRealization L L' C)
    (r : RelativeSlabRealization R R' C) (offset : unitInterval → ℝ)
    (hc : Continuous offset) (hl : lo < m) (hr : m < hi)
    (h : ∀ t p, p.1 - offset t ∈ Ioo lo hi → l.motion (t, p) = r.motion (t, p))
    (t : unitInterval) (p : SlabSpace V) :
    l.joinMotion r offset hc hl hr h (t, p) = joinByHeight (fun q => q.1 - offset t) m
      (fun p => l.motion (t, p)) (fun p => r.motion (t, p)) p := by
  change (joinByHeight (fun q : unitInterval × SlabSpace V => q.2.1 - offset q.1) m
    l.motion.toDiffeomorph r.motion.toDiffeomorph (t, p)).2 = _
  by_cases hp : p.1 - offset t ≤ m <;> simp only [joinByHeight, hp, ite_true, ite_false, Diffeotopy.coe_apply]

/-- A matched moving seam glues the two actual framed realizations.
The glued motion has compact support in the union of the two old
supports. Its final cut equals the common physical band endpoint. It follows
both original paths through their common padding, fixes the protected points,
and transports the entire pasted normal germ
(F l.596–601 and 698–713). -/
def pasteMoving (l : RelativeSlabRealization L L' C) (r : RelativeSlabRealization R R' C)
    (offset : unitInterval → ℝ) (hc : Continuous offset) (hc₁ : offset 1 = 0)
    (hl : lo < m) (hr : m < hi)
    (h : ∀ t p, p.1 - offset t ∈ Ioo lo hi → l.motion (t, p) = r.motion (t, p))
    (hL : L.carrier ⊆ Prod.fst ⁻¹' Iic m) (hR : R.carrier ⊆ Prod.fst ⁻¹' Ici m)
    (hs : SurfaceData.Pastes S L R) (ht : SurfaceData.Pastes T L' R') :
    RelativeSlabRealization S T C := by
  let Φ := l.joinMotion r offset hc hl hr h
  have happly (t : unitInterval) (p : SlabSpace V) :=
    l.joinMotion_apply r offset hc hl hr h t p
  have hfinal (p : SlabSpace V) : Φ.final p = joinByHeight Prod.fst m
      (fun x => l.motion.final x) (fun x => r.motion.final x) p := by
    simpa only [Diffeotopy.final_apply, hc₁, sub_zero] using
      (Diffeotopy.final_apply Φ p).trans (happly 1 p)
  have heq : EqOn (fun p => l.motion.final p) (fun p => r.motion.final p)
      (Prod.fst ⁻¹' Ioo lo hi) := fun p hp => by
    exact (Diffeotopy.final_apply _ _).trans ((h 1 p (by
      simpa only [hc₁, sub_zero] using (show p.1 ∈ Ioo lo hi from hp))).trans (Diffeotopy.final_apply _ _).symm)
  have hleft : (fun p => Φ.final p) =ᶠ[𝓝ˢ L.carrier] fun p => l.motion.final p :=
    (joinByHeight.eventually_left continuous_fst hr heq hl.le hL).mono
      fun p hp => (hfinal p).trans hp
  have hright : (fun p => Φ.final p) =ᶠ[𝓝ˢ R.carrier] fun p => r.motion.final p :=
    (joinByHeight.eventually_right continuous_fst hl heq hr hR).mono
      fun p hp => (hfinal p).trans hp
  have germOnPiece {U W : SurfaceData (SlabSpace V)} (s : RelativeSlabRealization U W C)
      (hU : S.f =ᶠ[𝓝ˢ U.carrier] U.f) (hW : T.f =ᶠ[𝓝ˢ W.carrier] W.f)
      (he : (fun p => Φ.final p) =ᶠ[𝓝ˢ U.carrier] fun p => s.motion.final p) :
      ∀ᶠ p in 𝓝ˢ U.carrier, T.f (Φ.final p) = S.f p := by
    have hcarrier := ((SurfaceData.sameGerm_map_iff _ _ s.motion.final.toHomeomorph).mp s.germ).1
    rw [hcarrier, ← s.motion.final.toHomeomorph.isOpenMap.map_nhdsSet_eq
      s.motion.final.toHomeomorph.continuous] at hW
    change ∀ᶠ p in 𝓝ˢ U.carrier, T.f (s.motion.final p) = W.f (s.motion.final p) at hW
    filter_upwards [he, s.pulls_back_germ, hU, hW] with p hep hg hu hw
    exact (congrArg T.f hep).trans (hw.trans (hg.trans hu.symm))
  refine
    { motion := Φ
      support := l.support ∪ r.support
      compact := l.compact.union r.compact
      outside := ?_
      fixed := ?_
      height := ?_
      germ := (SurfaceData.sameGerm_map_iff _ _ Φ.final.toHomeomorph).mpr ⟨?_, ?_⟩ }
  · intro t p hp
    rw [happly]
    by_cases hpm : p.1 - offset t ≤ m
    · exact (ite_eq_left hpm).trans (l.outside t p (fun h => hp (Or.inl h)))
    · exact (ite_eq_right hpm).trans
        (r.outside t p (fun h => hp (Or.inr h)))
  · intro t p hp
    rw [happly, joinByHeight, l.fixed t p hp, r.fixed t p hp, ite_self]
  · intro t p
    rw [happly]
    exact (le_or_gt (p.1 - offset t) m).elim
      (fun h => (congrArg Prod.fst (ite_eq_left h)).trans (l.height t p))
      (fun h => (congrArg Prod.fst (ite_eq_right h.not_ge)).trans (r.height t p))
  · simp only [Diffeomorph.coe_toHomeomorph, ht.carrier, hs.carrier, image_union]
    exact congrArg₂ (· ∪ ·)
      (l.germ.1.trans (Set.image_congr fun p hp => (hleft.self_of_nhdsSet hp).symm))
      (r.germ.1.trans (Set.image_congr fun p hp => (hright.self_of_nhdsSet hp).symm))
  · simp only [hs.carrier, nhdsSet_union, eventually_sup]
    exact ⟨germOnPiece l hs.left_defining ht.left_defining hleft,
      germOnPiece r hs.right_defining ht.right_defining hright⟩

end RelativeSlabRealization

namespace MovieTrace.Subdivision

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  {T : LocalTemplates P k Label} {C₀ : Type} {B : DiagramBoundary C₀}
  {G : MovieTrace T V} {a m b lo hi : ℝ} {D E F : FramedDiagram P k B}
  {whole : FramedMovie T D F} {left : FramedMovie T D E} {right : FramedMovie T E F}
  {C : Set (SlabSpace V)} {U : SurfaceData (SlabSpace V)}

/-- Reassemble the actual reading from two relative realizations that
agree across their shared decorated cut. The subdivision law identifies
the original source and target defining germs at that cut (F l.596–601,
692–700). -/
def pasteMoving (sub : G.Subdivision a m b whole left right)
    (l : RelativeSlabRealization (G.trace a m left) (traceOn U (Icc a m)) C)
    (r : RelativeSlabRealization (G.trace m b right) (traceOn U (Icc m b)) C)
    (offset : unitInterval → ℝ) (hc : Continuous offset) (hc₁ : offset 1 = 0)
    (hlo : lo < m) (hhi : m < hi)
    (h : ∀ t p, p.1 - offset t ∈ Ioo lo hi → l.motion (t, p) = r.motion (t, p)) :
    RelativeSlabRealization (G.trace a b whole) (traceOn U (Icc a b)) C :=
  l.pasteMoving r offset hc hc₁ hlo hhi h
    (fun _ hp => ((sub.left_germ.1.symm ▸ hp).2 : _ ∈ Icc a m).2)
    (fun _ hp => ((sub.right_germ.1.symm ▸ hp).2 : _ ∈ Icc m b).1)
    sub.pastes.1 (pastes_traceOn U sub.left_order sub.right_order)

/-- If the two local paths were obtained by recutting one relative
realization, they coincide throughout any chosen padding. Joining them
recovers exactly the original path at every height and time
(F l.596–601 and 692–700). -/
theorem pasteMoving_realize_motion (sub : G.Subdivision a m b whole left right)
    (g : RelativeSlabRealization (G.trace a b whole) U C)
    (offset : unitInterval → ℝ) (hc : Continuous offset) (hc₁ : offset 1 = 0)
    (hlo : lo < m) (hhi : m < hi) :
    let clips := sub.realize g
    (sub.pasteMoving clips.1 clips.2 offset hc hc₁ hlo hhi (fun _ _ _ => rfl)).motion = g.motion := by
  apply Diffeotopy.ext
  intro p
  change (sub.pasteMoving (sub.realize g).1 (sub.realize g).2 offset hc hc₁ hlo hhi
    (fun _ _ _ => rfl)).motion (p.1, p.2) = g.motion (p.1, p.2)
  exact ((sub.realize g).1.joinMotion_apply (sub.realize g).2 offset hc hlo hhi
    (fun _ _ _ => rfl) p.1 p.2).trans (by
      change joinByHeight (fun x : SlabSpace V => x.1 - offset p.1) m (fun x => g.motion (p.1, x))
        (fun x => g.motion (p.1, x)) p.2 = _
      simp only [joinByHeight, ite_self])

end MovieTrace.Subdivision

end ExoticS4.Movie
