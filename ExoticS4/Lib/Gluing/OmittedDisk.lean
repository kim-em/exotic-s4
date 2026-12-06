module

public import ExoticS4.Lib.Gluing.CutGeometry
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import ExoticS4.Lib.Movie.TimeSubdivision
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Marked omitted disks on a page

F l.2712–2717. A chart specifies the omitted closed disk and a neighborhood of
its boundary. The page with a disk omitted includes the boundary. The disk
and the punctured page carry restrictions of the same framing and Thom path.
-/

@[expose] public noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace ExoticS4

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E2 Q]

/-- The closed coordinate ball lies strictly within the source of its smooth
chart. This gives the placement on both sides of the sewing boundary. -/
structure PageDisk where
  /-- The smooth placement, defined on both sides of the disk boundary. -/
  chart : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 Q ∞
  /-- The center in the source coordinates of the placement. -/
  center : E2
  /-- The radius of the closed coordinate disk. -/
  radius : ℝ
  radius_pos : 0 < radius
  in_source : Metric.closedBall center radius ⊆ chart.source

namespace PageDisk

variable (D E : PageDisk (Q := Q))

/-- Closed disk used to restore an omitted region (F l.2712–2717). -/
def cap : Set Q := D.chart '' Metric.closedBall D.center D.radius

/-- Open disk removed from the page, leaving its boundary on the punctured page. -/
def opening : Set Q := D.chart '' Metric.ball D.center D.radius

theorem opening_subset_cap : D.opening ⊆ D.cap := image_mono Metric.ball_subset_closedBall

theorem isOpen_opening : IsOpen D.opening :=
  D.chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans D.in_source)

theorem isCompact_cap : IsCompact D.cap :=
  (isCompact_closedBall D.center D.radius).image_of_continuousOn
    (D.chart.contMDiffOn_toFun.continuousOn.mono D.in_source)

variable [T2Space Q]

omit [T2Space Q] in
/-- A disk may be shrunk into any ambient neighborhood of an interior point,
using the original chart and retaining the older disk's exterior. -/
theorem exists_shrink {x : Q} (hx : x ∈ D.opening) {U : Set Q} (hU : U ∈ 𝓝 x) :
    ∃ D' : PageDisk (Q := Q), D'.chart = D.chart ∧ x ∈ D'.opening ∧
      D'.cap ⊆ D.opening ∩ U := by
  rcases hx with ⟨z, hz, rfl⟩
  let hsource := D.in_source (Metric.ball_subset_closedBall hz)
  have hpre : D.chart ⁻¹' U ∈ 𝓝 z :=
    (D.chart.contMDiffOn_toFun.continuousOn.continuousAt (D.chart.open_source.mem_nhds hsource)) hU
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz) hpre)
  have hball : Metric.closedBall z (r / 2) ⊆ Metric.ball D.center D.radius ∩ D.chart ⁻¹' U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub
  let D' : PageDisk (Q := Q) :=
    ⟨D.chart, z, r / 2, half_pos hr, fun _ hp =>
      D.in_source (Metric.ball_subset_closedBall (hball hp).1)⟩
  refine ⟨D', rfl, ⟨z, Metric.mem_ball_self (half_pos hr), rfl⟩, ?_⟩
  rintro x ⟨v, hv, hvo⟩
  change D.chart v = x at hvo
  exact hvo ▸ ⟨⟨v, (hball hv).1, rfl⟩, (hball hv).2⟩

omit [T2Space Q] in
theorem opening_nonempty : D.opening.Nonempty :=
  ⟨D.chart D.center, D.center, Metric.mem_ball_self D.radius_pos, rfl⟩

/-- The two original holes need not be disjoint. Once two distinct points
have been chosen in their interiors, take disjoint disks around those points.
Each new disk lies in its original opening. -/
theorem exists_disjoint_shrinks {x y : Q} (hx : x ∈ D.opening) (hy : y ∈ E.opening)
    (hne : x ≠ y) :
    ∃ D' E' : PageDisk (Q := Q), D'.chart = D.chart ∧ E'.chart = E.chart ∧
      D'.cap ⊆ D.opening ∧ E'.cap ⊆ E.opening ∧ Disjoint D'.cap E'.cap := by
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  obtain ⟨D', hD', _, hD⟩ := D.exists_shrink hx (hU.mem_nhds hxU)
  obtain ⟨E', hE', _, hE⟩ := E.exists_shrink hy (hV.mem_nhds hyV)
  exact ⟨D', E', hD', hE', hD.trans inter_subset_left, hE.trans inter_subset_left,
    hUV.mono (hD.trans inter_subset_right) (hE.trans inter_subset_right)⟩

/-- Even two identical omitted disks can first be replaced by disjoint disks
in their interiors. Both replacements retain the original charts (F l.2713–2714). -/
theorem exists_disjoint_pair :
    ∃ D' E' : PageDisk (Q := Q), D'.chart = D.chart ∧ E'.chart = E.chart ∧
      D'.cap ⊆ D.opening ∧ E'.cap ⊆ E.opening ∧ Disjoint D'.cap E'.cap := by
  have hD : D.chart D.center ∈ D.opening :=
    ⟨D.center, Metric.mem_ball_self D.radius_pos, rfl⟩
  have hE : E.chart E.center ∈ E.opening :=
    ⟨E.center, Metric.mem_ball_self E.radius_pos, rfl⟩
  by_cases same : D.chart D.center = E.chart E.center
  · have hnear : Metric.ball E.center E.radius ∈ 𝓝[≠] E.center :=
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self E.radius_pos))
    have hpuncture : ({E.center}ᶜ : Set E2) ∈ 𝓝[≠] E.center := self_mem_nhdsWithin
    have hnear' : ∀ᶠ z in 𝓝[≠] E.center,
        z ∈ Metric.ball E.center E.radius ∧ z ∈ ({E.center}ᶜ : Set E2) :=
      Filter.Eventually.and hnear hpuncture
    obtain ⟨z, hz, hne⟩ := hnear'.exists
    refine D.exists_disjoint_shrinks E hD (show E.chart z ∈ E.opening from ⟨z, hz, rfl⟩) ?_
    intro h
    apply hne
    exact Set.mem_singleton_iff.mpr (E.chart.toPartialEquiv.injOn
      (E.in_source (Metric.ball_subset_closedBall hz))
      (E.in_source (Metric.mem_closedBall_self E.radius_pos.le)) (h.symm.trans same))
  · exact D.exists_disjoint_shrinks E hD hE same

end PageDisk

variable {W : Type} [TopologicalSpace W] {T : ThomModel} {S : SurfaceData W}

/-- A disk eligible to be omitted from a given picture. The projection may
retain all pictures in a homotopy clip and all labelled support. -/
def PageDisk.Misses (D : PageDisk (Q := Q)) (projected : Set Q) : Prop :=
  Disjoint D.cap projected

/-- A point outside a closed picture on a smooth closed page admits an
omitted disk with chart extending across the boundary (F l.2712–2713). -/
theorem PageDisk.exists_missed_at [IsManifold (𝓡 2) ∞ Q] {pictures : Set Q}
    (hpictures : IsClosed pictures) {x : Q} (hx : x ∉ pictures) :
    ∃ D : PageDisk (Q := Q), x ∈ D.opening ∧ D.Misses pictures := by
  let G := TauCeti.extChartPartialDiffeomorph (𝓡 2) ∞ x
  have hxG : x ∈ G.source :=
    (TauCeti.mem_extChartPartialDiffeomorph_source (𝓡 2) ∞ x).mpr
      BoundarylessManifold.isInteriorPoint
  let z := G x
  have hz : z ∈ G.symm.source := G.toPartialEquiv.map_source hxG
  have he : G.symm z = x := G.toPartialEquiv.left_inv hxG
  have hnear : G.symm ⁻¹' picturesᶜ ∈ 𝓝 z :=
    (G.symm.contMDiffOn_toFun.continuousOn.continuousAt (G.symm.open_source.mem_nhds hz))
      (hpictures.isOpen_compl.mem_nhds (he.symm ▸ hx))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (G.symm.open_source.mem_nhds hz) hnear)
  have hball : Metric.closedBall z (r / 2) ⊆ G.symm.source ∩ G.symm ⁻¹' picturesᶜ :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub
  let D : PageDisk (Q := Q) := ⟨G.symm, z, r / 2, half_pos hr, fun _ hy => (hball hy).1⟩
  refine ⟨D, ⟨z, Metric.mem_ball_self (half_pos hr), he⟩, Set.disjoint_left.mpr ?_⟩
  rintro p ⟨y, hy, hyx⟩ hp
  change G.symm y = p at hyx
  exact (hball hy).2 (hyx ▸ hp)

/-- An eligible pair can be shrunk and omitted simultaneously, even when the
original choices overlap. The pictures continue to miss both closed caps. -/
theorem PageDisk.exists_disjoint_missed_pair [T2Space Q] {D E : PageDisk (Q := Q)}
    {pictures : Set Q} (hD : D.Misses pictures) (hE : E.Misses pictures) :
    ∃ D' E' : PageDisk (Q := Q), D'.chart = D.chart ∧ E'.chart = E.chart ∧
      D'.cap ⊆ D.opening ∧ E'.cap ⊆ E.opening ∧ Disjoint D'.cap E'.cap ∧
      D'.Misses pictures ∧ E'.Misses pictures := by
  obtain ⟨D', E', hD', hE', hsD, hsE, hd⟩ := D.exists_disjoint_pair E
  exact ⟨D', E', hD', hE', hsD, hsE, hd,
    hD.mono_left (hsD.trans D.opening_subset_cap),
    hE.mono_left (hsE.trans E.opening_subset_cap)⟩

/-- A disk missed by one picture is missed on a neighborhood of that time
when the union of the time-indexed pictures is closed (F l.2714–2717). -/
theorem PageDisk.isOpen_missedTimes {I : Type} [TopologicalSpace I]
    (D : PageDisk (Q := Q)) {pictures : Set (I × Q)} (h : IsClosed pictures) :
    IsOpen {t | D.Misses (Prod.mk t ⁻¹' pictures)} := by
  refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
  have hnear : ∀ᶠ s in 𝓝 t, ∀ x ∈ D.cap, (s, x) ∉ pictures :=
    D.isCompact_cap.eventually_forall_of_forall_eventually fun x hx =>
      h.isOpen_compl.mem_nhds ((Set.disjoint_left.mp ht) hx)
  exact hnear.mono fun _ hs => Set.disjoint_left.mpr hs

/-- Cover a homotopy by a finite subdivision with a common omitted disk on
each closed clip (F l.2714–2717). An admissible disk at each individual time
is an input; the closed set records the entire incidence of the pictures. -/
theorem PageDisk.exists_omission_subdivision {pictures : Set (unitInterval × Q)}
    (h : IsClosed pictures) (miss : ∀ t, ∃ D : PageDisk (Q := Q),
      D.Misses (Prod.mk t ⁻¹' pictures)) :
    ∃ (N : ℕ) (τ : ℕ → unitInterval), 0 < N ∧ τ 0 = 0 ∧ Monotone τ ∧ τ N = 1 ∧
      ∀ n < N, ∃ D : PageDisk (Q := Q), ∀ s ∈ Icc (τ n) (τ (n + 1)),
        D.Misses (Prod.mk s ⁻¹' pictures) := by
  let Regions := {U : Set unitInterval // IsOpen U ∧ OrdConnected U ∧
    ∃ D : PageDisk (Q := Q), U ⊆ {t | D.Misses (Prod.mk t ⁻¹' pictures)}}
  let R := ⋃ U : Regions, (U.val ×ˢ U.val)
  have hR : IsOpen R := isOpen_iUnion fun U => U.property.1.prod U.property.1
  have hdiag (t : unitInterval) : (t, t) ∈ R := by
    obtain ⟨D, hD⟩ := miss t
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp ((D.isOpen_missedTimes h).mem_nhds hD)
    have ho : OrdConnected (Metric.ball t r) := by
      change OrdConnected (Subtype.val ⁻¹' Metric.ball (t : ℝ) r)
      rw [Real.ball_eq_Ioo]
      exact ordConnected_Ioo.preimage_mono (fun _ _ hab => hab)
    exact mem_iUnion.mpr ⟨⟨Metric.ball t r, Metric.isOpen_ball, ho, D, hsub⟩,
      Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
  obtain ⟨N, τ, hN, h₀, hmono, h₁, steps⟩ := Movie.exists_time_subdivision hR hdiag
  refine ⟨N, τ, hN, h₀, hmono, h₁, fun n _ => ?_⟩
  obtain ⟨U, ha, hb⟩ := mem_iUnion.mp
    (steps n (τ (n + 1)) ⟨hmono (Nat.le_succ n), le_rfl⟩)
  obtain ⟨D, hD⟩ := U.property.2.2
  exact ⟨D, fun s hs => hD (U.property.2.1.out ha hb hs)⟩

/-- Pull a page region back to the ambient band and keep its inclusion marked. -/
def pageRegion (π : C(W, Q)) (A : Set Q) : C(π ⁻¹' A, W) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

/-- The entire framing and Thom path on a selected page region are inherited
from the fixed lift of the original tangle or ribbon (F l.2707–2717). -/
def FramedLift.onPageRegion (L : FramedLift T S) (π : C(W, Q)) (A : Set Q) :
    FramedLift T (S.pullback (pageRegion π A)) :=
  L.pullback (pageRegion π A)

/-- The common exterior and the two caps cover the page, with their original
boundary points retained. -/
theorem PageDisk.double_cover (D E : PageDisk (Q := Q)) :
    (D.opening ∪ E.opening)ᶜ ∪ D.cap ∪ E.cap = univ := by
  ext x
  simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
  by_cases h : x ∈ D.opening ∪ E.opening
  · exact h.elim (fun hx => Or.inl (Or.inr (D.opening_subset_cap hx)))
      (fun hx => Or.inr (E.opening_subset_cap hx))
  · exact Or.inl (Or.inl h)

/-- Two restorations with the same collapse and full lift path on the exterior
and on both caps agree on the closed page. The comparison includes the entire
Thom path between its endpoints (F l.2712–2717). -/
theorem FramedLift.closed_page_agree (L L' : FramedLift T S) (π : C(W, Q))
    (D E : PageDisk (Q := Q))
    (agree : ∀ A ∈ ({(D.opening ∪ E.opening)ᶜ, D.cap, E.cap} : Set (Set Q)),
      ∀ x : π ⁻¹' A, (L.onPageRegion π A).collapse x = (L'.onPageRegion π A).collapse x ∧
        ∀ u, (L.onPageRegion π A).path (u, x) = (L'.onPageRegion π A).path (u, x)) :
    L.collapse = L'.collapse ∧ ∀ u x, L.path (u, x) = L'.path (u, x) := by
  have pointwise (x : W) : L.collapse x = L'.collapse x ∧
      ∀ u, L.path (u, x) = L'.path (u, x) := by
    have hx : π x ∈ (D.opening ∪ E.opening)ᶜ ∪ D.cap ∪ E.cap :=
      (D.double_cover E).symm ▸ mem_univ (π x)
    rcases hx with (hx | hx) | hx
    · exact agree _ (mem_insert _ _) ⟨x, hx⟩
    · exact agree D.cap (by simp) ⟨x, hx⟩
    · exact agree E.cap (by simp) ⟨x, hx⟩
  exact ⟨ContinuousMap.ext fun x => (pointwise x).1, fun u x => (pointwise x).2 u⟩

end ExoticS4
