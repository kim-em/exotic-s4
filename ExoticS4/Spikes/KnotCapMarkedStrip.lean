module

public import ExoticS4.Spikes.KnotCapStrip
public import ExoticS4.Lib.Gluing.CutGeometry
public import ExoticS4.Lib.Gluing.CollaredCut
public import ExoticS4.Lib.Movie.Motion
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Extend

/-!
# Marked fillings moved by the compression strip

The angular motion in an open product chart extends over the surrounding
four-manifold with support away from the protected pieces. Its filling map
carries the full ordered defining map and the nullhomotopy on the ball
exterior (F l.220–228, 692–713, X l.3613–3619).
-/

@[expose] public noncomputable section

namespace ExoticS4.Sewing.KnotCapCocone

open Set Metric TauCeti Topology
open scoped Manifold ContDiff unitInterval

/-- Extend the strip slide through a placed open chart. The protected set can
contain both foot collars, the outer cuff and the input ball neighborhoods
(F l.692–706, X l.3244–3272, 3613–3619). -/
theorem exists_placedStripSlide {X : ClosedSmooth4} (chart : C(StripChart, X))
    (localChart : IsLocalDiffeomorph stripModel (𝓡 4) ∞ chart)
    (embedded : IsOpenEmbedding chart) {angle : ℝ × ℝ → ℝ}
    (smooth : ContDiff ℝ ∞ angle) {K : Set (ℝ × ℝ)} (compact : IsCompact K)
    (cutoff : ∀ p ∉ K, angle p = 0) {fixedSet : Set X}
    (disjoint : Disjoint (chart '' ((univ : Set Circle) ×ˢ ((univ : Set Circle) ×ˢ K))) fixedSet) :
    ∃ motion : Diffeotopy (𝓡 4) ∞ X,
      (∀ t p, motion (t, chart p) = chart (stripSlide angle smooth (t, p))) ∧
      (∀ t p, p ∈ fixedSet → motion (t, p) = p) := by
  obtain ⟨motion, placed, fixed⟩ := Diffeotopy.exists_extend_of_isCompact
    localChart embedded (stripSlide angle smooth)
    (isCompact_univ.prod (isCompact_univ.prod compact))
    (fun t p hp => stripSlide_fixed smooth t p
      (cutoff p.2.2 fun h => hp ⟨mem_univ _, mem_univ _, h⟩))
  exact ⟨motion, placed, fun t p hp => fixed t p fun h => Set.disjoint_left.mp disjoint h hp⟩

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- The inverse ambient motion pulls the exterior of the moved filling back
to the original exterior. Input balls use their original parametrizations
followed by the same motion (F l.199–208, 692–701). -/
def movedExteriorBack (F : Filling H X o c) (motion : Diffeotopy (𝓡 4) ∞ X) :
    C((Movie.move F motion).Exterior, F.Exterior) :=
  ⟨fun p => ⟨motion.final.symm p.val, fun h =>
    let ⟨i, y, hy, he⟩ := mem_iUnion.mp h
    p.property (mem_iUnion.mpr ⟨i, y, hy,
      (congrArg motion.final he).trans (motion.final.apply_symm_apply p.val)⟩)⟩,
    (motion.final.symm.continuous.comp continuous_subtypeVal).subtype_mk _⟩

/-- Pulling back the old framing on the ball exterior is exactly the framing of
the moved filling, including its carrier (F l.220–228, 692–713). -/
theorem movedExterior_surface (F : Filling H X o c) (motion : Diffeotopy (𝓡 4) ∞ X) :
    (F.surface.pullback (Subtype.val : F.Exterior → X)).pullback (movedExteriorBack F motion) =
      (Movie.move F motion).surface.pullback
        (Subtype.val : (Movie.move F motion).Exterior → X) := by
  exact congrArg₂ SurfaceData.mk (Set.ext fun p =>
    (F.surface.mem_map_carrier motion.final.toEquiv p.val).symm) rfl

/-- Transport the entire integral lift, by precomposition with the inverse
motion on the ball exterior (F l.220–228, X l.231–237). -/
def moveStripLift (F : Filling H X o c) (motion : Diffeotopy (𝓡 4) ∞ X) {T : ThomModel}
    (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X))) :
    FramedLift T
      ((Movie.move F motion).surface.pullback (Subtype.val : (Movie.move F motion).Exterior → X)) :=
  movedExterior_surface F motion ▸ L.pullback (movedExteriorBack F motion)

private theorem transport_lift_reading {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]
    {T : ThomModel} {A : SurfaceData W} {B : SurfaceData Y} (L : FramedLift T A)
    (f : C(Y, W)) (h : A.pullback f = B) (p : Y) (s : I) :
    (h ▸ L.pullback f : FramedLift T B).collapse p = L.collapse (f p) ∧
    (h ▸ L.pullback f : FramedLift T B).path (s, p) = L.path (s, f p) := by
  subst B
  exact ⟨rfl, rfl⟩

/-- At corresponding exterior points the full defining function and Thom
nullhomotopy have the same readings. This also applies at every point kept
fixed by the extension, such as a protected foot or outer cuff
(F l.220–228, 692–713, X l.3613–3619). -/
theorem moveStripLift_reading (F : Filling H X o c) (motion : Diffeotopy (𝓡 4) ∞ X) {T : ThomModel}
    (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (p : (Movie.move F motion).Exterior) (s : I) :
    (Movie.move F motion).surface.f p.val = F.surface.f (movedExteriorBack F motion p).val ∧
      (moveStripLift F motion L).collapse p = L.collapse (movedExteriorBack F motion p) ∧
      (moveStripLift F motion L).path (s, p) = L.path (s, movedExteriorBack F motion p) :=
  ⟨rfl, transport_lift_reading L _ (movedExterior_surface F motion) p s⟩

/-- Paired exterior points of the original filling and its moved filling have
equal readings of the framing, collapse and full lift path (F l.220–228,
692–713, X l.3613–3619). -/
theorem moveStripLift_at_image (F : Filling H X o c)
    (motion : Diffeotopy (𝓡 4) ∞ X) {T : ThomModel}
    (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (p : F.Exterior) (q : (Movie.move F motion).Exterior)
    (image : motion.final p.val = q.val) (s : I) :
    (Movie.move F motion).surface.f q.val = F.surface.f p.val ∧
      (moveStripLift F motion L).collapse q = L.collapse p ∧
      (moveStripLift F motion L).path (s, q) = L.path (s, p) := by
  have back : movedExteriorBack F motion q = p :=
    Subtype.ext ((congrArg motion.final.symm image.symm).trans (motion.final.symm_apply_apply _))
  simpa only [back] using moveStripLift_reading F motion L q s

open Cut.Seam.ProductCollar in
/-- A placed appending chart carries its entire framed and lifted reading
through the strip motion. This applies to both feet and the outer cuff,
in their chosen coordinate order (F l.692–713, X l.3613–3619). -/
theorem moveStripLift_reads (F : Filling H X o c) (motion : Diffeotopy (𝓡 4) ∞ X)
    {T : ThomModel} (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    {W : Type} [TopologicalSpace W] {B : SurfaceData W} {localLift : FramedLift T B}
    {p : C(W, F.Exterior)} {q : C(W, (Movie.move F motion).Exterior)}
    (image : ∀ x, motion.final (p x).val = (q x).val) (h : Reads p L localLift) :
    Reads q (moveStripLift F motion L) localLift := by
  have back : (movedExteriorBack F motion).comp q = p :=
    ContinuousMap.ext fun x => Subtype.ext
      ((congrArg motion.final.symm (image x).symm).trans (motion.final.symm_apply_apply _))
  let exterior := F.surface.pullback (Subtype.val : F.Exterior → X)
  exact ⟨(congrArg (fun s : SurfaceData _ => s.pullback q)
      (movedExterior_surface F motion)).symm.trans
      ((congrArg (fun f : C(_, _) => exterior.pullback f) back).trans h.surface_eq),
    fun x => (moveStripLift_at_image F motion L (p x) (q x) (image x) 0).2.1.trans
      (h.collapse_eq x),
    fun s x => (moveStripLift_at_image F motion L (p x) (q x) (image x) s).2.2.trans
      (h.path_eq s x)⟩

/-- The time-one placed motion compares both annular profiles at every marked
radius and height (X l.3599–3605, 3613–3619). -/
theorem placedStripSlide_profiles {X : ClosedSmooth4} (chart : C(StripChart, X))
    {angle : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ ∞ angle)
    (motion : Diffeotopy (𝓡 4) ∞ X)
    (placed : ∀ t p, motion (t, chart p) = chart (stripSlide angle smooth (t, p)))
    (u : Circle) (r h lower upper : ℝ) (profile : angle (r, h) = upper - lower) :
    motion.final (chart (u, Circle.exp lower, r, h)) = chart (u, Circle.exp upper, r, h) :=
  (motion.final_apply _).trans ((placed 1 _).trans
    (congrArg chart (stripSlide_one smooth u r h lower upper profile)))


/-- Restrict the transported filling to a marked angular profile. The
terminal points of either meridian core, and of an entire framed
neighborhood when the profiles agree there, have the same collapse and
path values as the original points (F l.692–713, X l.3613–3619). -/
theorem placedStripSlide_profileReading (F : Filling H X o c) (chart : C(StripChart, X))
    {angle : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ ∞ angle)
    (motion : Diffeotopy (𝓡 4) ∞ X)
    (placed : ∀ t p, motion (t, chart p) = chart (stripSlide angle smooth (t, p)))
    {T : ThomModel} (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (u : Circle) (r h lower upper : ℝ) (profile : angle (r, h) = upper - lower)
    (hp : chart (u, Circle.exp lower, r, h) ∈ F.Exterior)
    (hq : chart (u, Circle.exp upper, r, h) ∈ (Movie.move F motion).Exterior) (s : I) :
    let p : F.Exterior := ⟨chart (u, Circle.exp lower, r, h), hp⟩
    let q : (Movie.move F motion).Exterior := ⟨chart (u, Circle.exp upper, r, h), hq⟩
    (Movie.move F motion).surface.f q.val = F.surface.f p.val ∧
      (moveStripLift F motion L).collapse q = L.collapse p ∧
      (moveStripLift F motion L).path (s, q) = L.path (s, p) :=
  moveStripLift_at_image F motion L _ _
    (placedStripSlide_profiles chart smooth motion placed u r h lower upper profile) s

end ExoticS4.Sewing.KnotCapCocone
