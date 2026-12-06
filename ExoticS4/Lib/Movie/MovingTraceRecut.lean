module

public import ExoticS4.Lib.Movie.FramedCutTemplates
public import ExoticS4.Lib.Movie.ExactSpatialExtension

/-!
# Moving product traces and recuts

F l.587–598 and 692–700. A regular band with a framed spatial transport can
be based at any actual section. Rebasing continues to use the same spatial
paths and ordered normal coordinates on both sides of the cut.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped ContDiff Manifold Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The original defining function is inherited by the actual spatial
section, including points off the carrier (F l.587–598, 692–700). -/
def sectionAt (S : SurfaceData (SlabSpace V)) (m : ℝ) : SurfaceData V :=
  ⟨(fun x => (m, x)) ⁻¹' S.carrier, fun x => S.f (m, x)⟩

namespace SpatialTransport

variable {a : ℝ} {C : Set V}

/-- Follow the same spatial paths with the points at height `m` as their
initial positions. The whole protected cylinder remains fixed (F l.587–598). -/
def rebase (P : SpatialTransport V a C) (m : ℝ) : SpatialTransport V m C where
  motion t := (P.motion m).symm.trans (P.motion t)
  smooth := P.smooth.comp (contMDiff_fst.prodMk
    ((P.motion m).symm.contMDiff.comp contMDiff_snd))
  smooth_symm := (P.motion m).contMDiff.comp P.smooth_symm
  at_base y := (P.motion m).apply_symm_apply y
  support := P.support
  compact := P.compact
  outside t y hy := by
    change P.motion t ((P.motion m).symm y) = y
    exact (congrArg (P.motion t : V → V) ((P.motion m).symm_apply_eq.mpr
      (P.outside m y hy).symm)).trans (P.outside t y hy)
  fixed t y hy := by
    change P.motion t ((P.motion m).symm y) = y
    exact (congrArg (P.motion t : V → V) ((P.motion m).symm_apply_eq.mpr
      (P.fixed m y hy).symm)).trans (P.fixed t y hy)

/-- The padded ambient continuation of the moving product. Its defining
map uses the inverse spatial diffeomorphism at the actual height
(F l.587–598). -/
def movingTrace (P : SpatialTransport V a C) (S : SurfaceData V) : SurfaceData (SlabSpace V) :=
  ⟨{p | (P.motion p.1).symm p.2 ∈ S.carrier}, fun p => S.f ((P.motion p.1).symm p.2)⟩

/-- The whole continuation is unchanged by rebasing at the actual moving
section. In particular the two placements agree on every open padding of
their common seam (F l.596–598 and 692–700). -/
theorem movingTrace_rebase (P : SpatialTransport V a C) (S : SurfaceData V) (m : ℝ) :
    (P.rebase m).movingTrace (sectionAt (P.movingTrace S) m) = P.movingTrace S := by
  simp [movingTrace, sectionAt, rebase, Diffeomorph.symm_trans', Diffeomorph.coe_trans]

/-- A height-preserving placement with the prescribed spatial action near the
closed band realizes the moving full germ (F l.587–598). -/
theorem movingTrace_sameGerm_map (P : SpatialTransport V a C) (S : SurfaceData V)
    {b : ℝ} (φ : SlabSpace V ≃ₜ SlabSpace V)
    (h : ∀ᶠ p in 𝓝ˢ (productTrace S (Icc a b)).carrier,
      φ p = (p.1, P.motion p.1 p.2)) :
    (traceOn (P.movingTrace S) (Icc a b)).SameGerm
      ((productTrace S (Icc a b)).map φ.toEquiv) :=
  (SurfaceData.sameGerm_map_iff _ _ φ).mpr
    ⟨by
      ext p
      exact ⟨fun hp => ⟨(p.1, (P.motion p.1).symm p.2), ⟨hp.2, hp.1⟩,
        (h.self_of_nhdsSet (p.1, (P.motion p.1).symm p.2) ⟨hp.2, hp.1⟩).trans
          (Prod.ext rfl ((P.motion p.1).apply_symm_apply p.2))⟩,
        fun ⟨q, hq, he⟩ => by
          rw [← he, h.self_of_nhdsSet q hq]
          exact ⟨show (P.motion q.1).symm (P.motion q.1 q.2) ∈ S.carrier from
            by simpa only [Diffeomorph.symm_apply_apply] using hq.2, hq.1⟩⟩,
      h.mono fun p hp => by
        rw [hp]
        exact congrArg S.f ((P.motion p.1).symm_apply_apply p.2)⟩

private theorem final_eq_of_clock_eq (P : SpatialTransport V a C) {b : ℝ}
    (κ : SlabClock a b) {p : SlabSpace V} (h : κ.clock p.1 = p.1) :
    (P.ambientMotion κ).final p = (p.1, P.motion p.1 p.2) := by
  exact (Diffeotopy.final_apply _ _).trans
    ((P.ambientMotion_apply κ 1 p.1 p.2).trans (by simp [h]))

/-- The moving trace is realized by the suspended framed transport from the
literal product at its lower level. A clock equal to height near the closed
band preserves the defining function across both ends (F l.587–598). -/
def realizeMovingTrace (P : SpatialTransport V a C) (S : SurfaceData V) {b : ℝ}
    (κ : SlabClock a b) (hκ : ∀ᶠ s in 𝓝ˢ (Icc a b), κ.clock s = s) :
    RelativeSlabRealization (productTrace S (Icc a b))
      (traceOn (P.movingTrace S) (Icc a b)) (univ ×ˢ C) where
  motion := P.ambientMotion κ
  support := κ.window ×ˢ P.support
  compact := κ.compact.prod P.compact
  outside := P.ambientMotion_outside κ
  fixed := fun t p hp => P.ambientMotion_fixed κ t p.1 hp.2
  height := P.ambientMotion_height κ
  germ := movingTrace_sameGerm_map P S (P.ambientMotion κ).final.toHomeomorph (by
    obtain ⟨U, hU, hband, hclock⟩ := eventually_nhdsSet_iff_exists.mp hκ
    have hnear : ∀ᶠ p in 𝓝ˢ (productTrace S (Icc a b)).carrier, p ∈ U ×ˢ univ :=
      (hU.prod isOpen_univ).mem_nhdsSet.mpr (Set.prod_mono hband (subset_univ _))
    exact hnear.mono fun p hp => P.final_eq_of_clock_eq κ (hclock p.1 hp.1))

/-- A moving cut from `l` to `r` needs no new spatial extension theorem.
Its actual spatial section and the unchanged continuation determine a
relative realization on the entire subband (F l.587–598 and 692–700). -/
theorem exists_realization_recut (P : SpatialTransport V a C) (S : SurfaceData V) (l r : ℝ) :
    Nonempty (RelativeSlabRealization
      (productTrace (sectionAt (P.movingTrace S) l) (Icc l r))
      (traceOn (P.movingTrace S) (Icc l r)) (univ ×ˢ C)) := by
  obtain ⟨κ, hκ⟩ := SlabClock.exists_near_band l r
  exact ⟨cast (congrArg (fun T => RelativeSlabRealization
    (productTrace (sectionAt (P.movingTrace S) l) (Icc l r)) (traceOn T (Icc l r))
    (univ ×ˢ C)) (P.movingTrace_rebase S l))
    ((P.rebase l).realizeMovingTrace (sectionAt (P.movingTrace S) l) κ hκ)⟩

/-- Two rebased placements paste at their exact common moving cut. Each
can use its own lower spatial section and its own relative realization
(F l.596–598 and 692–700). -/
theorem pastes_movingCut (P : SpatialTransport V a C) (S : SurfaceData V)
    {l m r : ℝ} (hlm : l ≤ m) (hmr : m ≤ r) :
    let U := P.movingTrace S
    let L := traceOn ((P.rebase l).movingTrace (sectionAt U l)) (Icc l m)
    let R := traceOn ((P.rebase m).movingTrace (sectionAt U m)) (Icc m r)
    SurfaceData.Pastes (traceOn U (Icc l r)) L R ∧
      (traceOn L {m}).SameGerm (traceOn R {m}) := by
  simp only [P.movingTrace_rebase]
  refine pastes_of_traceOn (S := traceOn (P.movingTrace S) (Icc l r)) hlm hmr
    inter_subset_right ?_ ?_
  · rw [traceOn_traceOn, inter_eq_right.mpr (Icc_subset_Icc le_rfl hmr)]
  · rw [traceOn_traceOn, inter_eq_right.mpr (Icc_subset_Icc hlm le_rfl)]

/-- Absorb the original suspension clock into the spatial family. This
retains the original realization's motion near the ends even when its
clock was specified only on the closed band (F l.587–598). -/
def clocked (P : SpatialTransport V a C) {b : ℝ} (κ : SlabClock a b) (hab : a ≤ b) :
    SpatialTransport V a C where
  motion t := P.motion (κ.clock t)
  smooth := P.smooth.comp ((κ.smooth.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  smooth_symm := P.smooth_symm.comp
    ((κ.smooth.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  at_base y := by simp only [κ.on_band a ⟨le_rfl, hab⟩, P.at_base]
  support := P.support
  compact := P.compact
  outside t := P.outside (κ.clock t)
  fixed t := P.fixed (κ.clock t)

private theorem final_eq_clocked (P : SpatialTransport V a C) {b : ℝ}
    (κ : SlabClock a b) (hab : a ≤ b) (p : SlabSpace V) :
    (P.ambientMotion κ).final p = (p.1, (P.clocked κ hab).motion p.1 p.2) :=
  (Diffeotopy.final_apply _ _).trans ((P.ambientMotion_apply κ 1 p.1 p.2).trans
    (by simp [clocked]))

/-- The realized trace of an original moving slab can be read back as a
padded moving product. The full original normal equation is matched at
both ends even when the clock changes immediately outside the closed
band (F l.587–598 and 692–700). -/
theorem movingTrace_sameGerm_of_realization (P : SpatialTransport V a C) (S : SurfaceData V)
    {b : ℝ} (κ : SlabClock a b) (hab : a ≤ b) {U : SurfaceData (SlabSpace V)}
    (r : RelativeSlabRealization (productTrace S (Icc a b)) U (univ ×ˢ C))
    (h : r.motion = P.ambientMotion κ) :
    U.SameGerm (traceOn ((P.clocked κ hab).movingTrace S) (Icc a b)) := by
  refine r.germ.trans ((movingTrace_sameGerm_map (P.clocked κ hab) S
    r.motion.final.toHomeomorph (Filter.Eventually.of_forall fun p => ?_)).symm)
  exact (congrArg (fun φ : Diffeotopy (slabModel V) ∞ (SlabSpace V) => φ.final p) h).trans
    (P.final_eq_clocked κ hab p)

end SpatialTransport

namespace RegularSlabProduct

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {f : M → ℝ} {a b : ℝ}
  {e : M → SlabSpace V} {normal : SlabSpace V → E2}
  {D : RegularSlabFlow I f a b} {C : Set V}

/-- The starting profile uses the original lower carrier and all spatial
normal coordinates at that height (F l.587–598). -/
def lowerSection (e : M → SlabSpace V) (normal : SlabSpace V → E2)
    (f : M → ℝ) (a : ℝ) : SurfaceData V :=
  ⟨(fun x => (e x).2) '' (f ⁻¹' {a}), fun x => normal (a, x)⟩

/-- The stored regular-slab geometry supplies a single moving continuation
for its entire band (F l.587–598, 692–700). -/
theorem movingTrace_sameGerm (P : RegularSlabProduct e normal D C)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) (hheight : ∀ x, (e x).1 = f x) :
    (embeddedSlab e normal f a b).SameGerm
      (traceOn ((P.spatial.clocked P.clock hab).movingTrace (lowerSection e normal f a))
        (Icc a b)) :=
  P.spatial.movingTrace_sameGerm_of_realization (lowerSection e normal f a) P.clock hab
    (P.realization hf hab hheight) rfl

/-- Every smaller band has an ambient realization from the moving product
rebased at its new lower section. The target is the actual embedded sheet
with its original ordered normal equation (F l.587–598, 692–700). -/
theorem exists_recut (P : RegularSlabProduct e normal D C)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) (hheight : ∀ x, (e x).1 = f x)
    {l r : ℝ} (hl : a ≤ l) (hr : r ≤ b) :
    let U := (P.spatial.clocked P.clock hab).movingTrace (lowerSection e normal f a)
    Nonempty (RelativeSlabRealization (productTrace (sectionAt U l) (Icc l r))
      (embeddedSlab e normal f l r) (univ ×ˢ C)) := by
  let U := (P.spatial.clocked P.clock hab).movingTrace (lowerSection e normal f a)
  obtain ⟨g⟩ := (P.spatial.clocked P.clock hab).exists_realization_recut
    (lowerSection e normal f a) l r
  have heq : (traceOn (embeddedSlab e normal f a b) (Icc l r)).SameGerm
      (traceOn U (Icc l r)) := by
    simpa only [traceOn_traceOn, inter_eq_right.mpr (Icc_subset_Icc hl hr)] using
      traceOn_sameGerm (P.movingTrace_sameGerm hf hab hheight) (Icc l r)
  rw [traceOn, restrictLevels_embeddedSlab hheight _ (Icc_subset_Icc hl hr)] at heq
  exact ⟨{ g with germ := heq.trans g.germ }⟩

end RegularSlabProduct

namespace FramedMovie.ProductCuts

variable {a : ℝ} {C : Set V}

/-- Independently rebase each piece of a finite subdivision at its actual
lower section, and paste the moving pieces at the specified heights
(F l.587–598 and 692–700). -/
def movingTrace (P : SpatialTransport V a C) (S : SurfaceData V) :
    {l r : ℝ} → ProductCuts l r → SurfaceData (SlabSpace V)
  | l, r, .single _ =>
      traceOn ((P.rebase l).movingTrace (sectionAt (P.movingTrace S) l)) (Icc l r)
  | _, _, .split (m := m) left right => pasteAt m (movingTrace P S left) (movingTrace P S right)

/-- Every finite moving subdivision retains the original closed carrier
and the original normal equation everywhere in the ambient chart
(F l.596–598 and 692–700). -/
theorem movingTrace_eq (P : SpatialTransport V a C) (S : SurfaceData V)
    {l r : ℝ} (cuts : ProductCuts l r) :
    cuts.movingTrace P S = traceOn (P.movingTrace S) (Icc l r) := by
  induction cuts with
  | single => simp only [movingTrace, P.movingTrace_rebase]
  | split left right hl hr =>
    simp only [movingTrace, hl, hr, pasteAt, traceOn, SurfaceData.restrictRegion,
      ite_self, ← inter_union_distrib_left, ← preimage_union,
      Icc_union_Icc_eq_Icc left.ordered right.ordered]

end FramedMovie.ProductCuts

open Gl2.Tangle

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  {T : LocalTemplates P k Label} {C₀ : Type} {B : DiagramBoundary C₀}
  {a : ℝ} {C : Set V} {G : MovieTrace T V}
  {motion : SpatialTransport V a C} {profile : SurfaceData V}

/-- Calibrate the planar clips of one placed track against the independent
movie interpreter. All subbands use the same assignment of decorated
diagrams to their physical end levels (F l.582–598). -/
structure PlacedPlanarTrack (G : MovieTrace T V) (B : DiagramBoundary C₀)
    (motion : SpatialTransport V a C) (profile : SurfaceData V) where
  /-- The decorated diagram belonging to each physical level of the track. -/
  diagram : ℝ → FramedDiagram P k B
  /-- The still retains the entire germ of the moving trace at its cut. -/
  still : ∀ t, (G.trace t t (.identity (diagram t))).SameGerm
    (traceOn (motion.movingTrace profile) {t})
  /-- The independently supplied planar template on the chosen subband. -/
  clip : ∀ l r, l ≤ r → AdditionalTemplate T B .planarIsotopy (diagram l) (diagram r)
  /-- The interpreter of each planar template realizes that actual subband. -/
  realizes : ∀ l r (h : l ≤ r),
    (G.trace l r (.additional .planarIsotopy (clip l r h))).SameGerm
      (traceOn (motion.movingTrace profile) (Icc l r))

namespace PlacedPlanarTrack

variable (track : PlacedPlanarTrack G B motion profile)

/-- Read the prescribed planar template between the two actual
decorated sections (F l.582–598). -/
def read {l r : ℝ} (h : l ≤ r) : FramedMovie T (track.diagram l) (track.diagram r) :=
  .additional .planarIsotopy (track.clip l r h)

/-- The two calibrated templates match the actual restrictions of the
undivided clip, at the exact same decorated cut (F l.582–598, 692–700). -/
theorem subdivision {l m r : ℝ} (hl : l ≤ m) (hr : m ≤ r) :
    G.Subdivision l m r (track.read (hl.trans hr)) (track.read hl) (track.read hr) := by
  have whole := track.realizes l r (hl.trans hr)
  refine ⟨hl, hr, fun _ hp => (whole.1 ▸ hp).2, ?_, ?_⟩
  · have h := traceOn_sameGerm whole (Icc l m)
    rw [traceOn_traceOn, inter_eq_right.mpr (Icc_subset_Icc le_rfl hr)] at h
    exact h.trans (track.realizes l m hl).symm
  · have h := traceOn_sameGerm whole (Icc m r)
    rw [traceOn_traceOn, inter_eq_right.mpr (Icc_subset_Icc hl le_rfl)] at h
    exact h.trans (track.realizes m r hr).symm

/-- Subdivision uses the named still at the moving cut. The still agrees
with the full germ on both sides, including the ambient normal offsets
(F l.587–598, 692–700). -/
theorem seam_still {l m r : ℝ} (hl : l ≤ m) (hr : m ≤ r) :
    (traceOn (G.trace l m (track.read hl)) {m}).SameGerm
        (G.trace m m (.identity (track.diagram m))) ∧
    (traceOn (G.trace m r (track.read hr)) {m}).SameGerm
        (G.trace m m (.identity (track.diagram m))) := by
  have hL := traceOn_sameGerm (track.realizes l m hl) {m}
  have hR := traceOn_sameGerm (track.realizes m r hr) {m}
  rw [traceOn_traceOn, inter_eq_right.mpr
    (singleton_subset_iff.mpr (show m ∈ Icc l m from ⟨hl, le_rfl⟩))] at hL
  rw [traceOn_traceOn, inter_eq_right.mpr
    (singleton_subset_iff.mpr (show m ∈ Icc m r from ⟨le_rfl, hr⟩))] at hR
  exact ⟨hL.trans (track.still m).symm, hR.trans (track.still m).symm⟩

/-- Read a finite subdivision with the actual decorated still at every
join (F l.582–598). -/
def readCuts : {l r : ℝ} → (cuts : FramedMovie.ProductCuts l r) →
    FramedMovie T (track.diagram l) (track.diagram r)
  | _, _, .single h => track.read h
  | _, _, .split left right => .then (readCuts left) (readCuts right)

/-- A language admitting the binary cut of one calibrated planar path,
and permitting steps in a longer word, admits every finite cut of the
path. The geometric validity of each binary cut is `subdivision`
(F l.582–601). -/
theorem compare_cuts
    {step : ∀ {D E : FramedDiagram P k B}, FramedMovie T D E → FramedMovie T D E → Prop}
    (split : ∀ {l m r : ℝ} (hl : l ≤ m) (hr : m ≤ r),
      step (track.read (hl.trans hr)) (.then (track.read hl) (track.read hr)))
    (thenLeft : ∀ {D E F} {x y : FramedMovie T D E} (z : FramedMovie T E F),
      step x y → step (.then x z) (.then y z))
    (thenRight : ∀ {D E F} (x : FramedMovie T D E) {y z : FramedMovie T E F},
      step y z → step (.then x y) (.then x z))
    {l r : ℝ} (cuts : FramedMovie.ProductCuts l r) :
    Relation.EqvGen step (track.read cuts.ordered) (track.readCuts cuts) := by
  induction cuts with
  | single => exact .refl _
  | split left right hl hr =>
    exact .trans _ _ _ (.rel _ _ (split left.ordered right.ordered))
      (.trans _ _ _
        (Quot.eqvGen_exact (congrArg
          (Quot.map (ra := step) (rb := step)
            (fun x => x.then (track.read right.ordered))
            (fun _ _ h => thenLeft (track.read right.ordered) h))
          (Quot.eqvGen_sound hl)))
        (Quot.eqvGen_exact (congrArg
          (Quot.map (ra := step) (rb := step)
            (fun y => (track.readCuts left).then y)
            (fun _ _ h => thenRight (track.readCuts left) h))
          (Quot.eqvGen_sound hr))))

end PlacedPlanarTrack

end ExoticS4.Movie
