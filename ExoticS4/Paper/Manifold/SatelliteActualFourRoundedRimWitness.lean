import ExoticS4.Paper.Manifold.SatelliteActualRoundedMarkedRimCorrection
import ExoticS4.Paper.Manifold.SatelliteProtectedRimAngularIntervals

/-!
# Closed rim rectangles of the marked satellite comparison

The original and corrected parametrizations identify each rectangle with a subset
of the marked surface. The intrinsic seam parameters record the signed depth and
the target of the corrected comparison (Paper X, §2.2, lines 652–656 and
§2.4, lines 864–883).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube SignedDepth StandardMarking

/-- The compact bar atlas used by its intrinsic boundary (Paper X, §2.4, lines 861–867). -/
local instance actualRimWitnessBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth structure on the compact bar (Paper X, §2.4, lines 861–867). -/
local instance actualRimWitnessBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced boundary smooth structure (Paper X, §2.4, lines 861–867). -/
local instance actualRimWitnessBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev Comparison (p : ℕ) (hp : Odd p) := MarkedSurface ≃ₜ Boundary p hp

/-- The marked parametrizations of a closed rim rectangle at end `e` and on side `b`,
with the germ of its correction in the simultaneous comparison. The simultaneous
comparison is locally smoothly invertible on the nonzero-depth part of the rectangle
and over the entire closed angular core at sufficiently small depth
(X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
structure ActualRoundedRimRectangle (p : ℕ) (hp : Odd p) (M J : Comparison p hp) (e b : Bool)
    {ε : ℝ} (P : RegularRimAngularIntervals b ε) (δ : ℝ) where
  /-- The lower angle of the straightened rectangle. -/
  left : ℝ
  /-- The upper angle of the straightened rectangle. -/
  right : ℝ
  /-- The outer bound on absolute signed depth in the rectangle. -/
  depth : ℝ
  /-- The original parametrization in the normalized pair of pants. -/
  old : ClosedRimRectangle left right (-depth) depth → planarPants
  /-- The corrected parametrization in the normalized pair of pants. -/
  new : ClosedRimRectangle left right (-depth) depth → planarPants
  /-- The associated intrinsic outer seam parameters. -/
  native : ClosedRimRectangle left right (-depth) depth → fullOuterSeamDomain
  /-- The correction supported on the open marked rectangle. -/
  correction : MarkedRimPatchComparison p hp (if b then 1 else 0) e M old new native
  /-- The image of each original marked parameter in the intrinsic boundary. -/
  original_seam : ∀ q, M (pantsInclusion (if b then 1 else 0) (old q)) =
    fullOuterSeamMap p hp e (native q)
  /-- The intrinsic outer seam parameter has the same signed depth as the rectangle parameter. -/
  native_depth : ∀ q, (native q).val.2 = q.val.2
  /-- The original and corrected parametrizations agree at signed depth zero
  (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
  zero_trace : ∀ q, q.val.2 = 0 → old q = new q
  /-- The four edges parametrize the frontier of the original open marked rectangle. -/
  frontier_eq : frontier (markedRimPatch (if b then 1 else 0) old) =
    (pantsInclusion (if b then 1 else 0) ∘ old) '' (RimRectangleInterior left right (-depth) depth)ᶜ
  /-- The simultaneous comparison has the germ of the individual correction
  at the inverse image of every target point of the closed rectangle. -/
  germ : ∀ q, BoundaryComparisonGermEq J correction.homeomorph
    (fullOuterSeamMap p hp e (native q))
  /-- The simultaneous comparison and its inverse preserve the original ambient
  germs over each of the four edges. -/
  edge_germ : ∀ q, q.val ∉ OpenRimRectangle left right (-depth) depth →
    BoundaryComparisonGermEq J M (fullOuterSeamMap p hp e (native q)) ∧
      J.symm =ᶠ[𝓝 (fullOuterSeamMap p hp e (native q))] M.symm
  /-- The simultaneous comparison is locally smoothly invertible at nonzero depth,
  including the angular and outer depth edges. -/
  nonzero_local : ∀ q, q.val.2 ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J
    (J.symm (fullOuterSeamMap p hp e (native q)))
  /-- The whole closed angular core in the common thin band has native parameters in
  this rectangle and local smooth inverses in the simultaneous comparison. -/
  core : ∀ q : fullOuterSeamDomain, |q.val.2| < δ →
    q.val.1 ∈ Circle.exp '' Icc P.coreLower P.coreUpper →
    ∃ v, native v = q ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J
      (J.symm (fullOuterSeamMap p hp e q))

/-- One marked comparison for both ends and both sides of the actual rounded rims.
It preserves the literal cuff maps and the original germs away from the four compact
supports, in particular on both closed puncture walls
(X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
structure ActualFourRoundedRimComparison (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (M : Comparison p hp) {ε : ℝ} (P : ∀ b, RegularRimAngularIntervals b ε) where
  /-- The simultaneous corrected comparison. -/
  homeomorph : Comparison p hp
  /-- The common angular separation used for the four regular supports. -/
  margin : ℝ
  /-- The common signed-depth bound of the four regular supports. -/
  width : ℝ
  /-- The common signed-depth radius of the core band. -/
  coreDepth : ℝ
  /-- The angular separation is positive. -/
  margin_pos : 0 < margin
  /-- The common core band has positive radius. -/
  coreDepth_pos : 0 < coreDepth
  /-- The core band fits within the regular support depth bound. -/
  coreDepth_lt_width : coreDepth < width
  /-- The original and corrected comparisons agree on all three marked cuffs. -/
  cuff : ∀ j w, homeomorph (markedCuff j w) = M (markedCuff j w)
  /-- The corrected comparison induces the literal physical cuff maps. -/
  physical_cuff : ∀ j w, physicalBar p hp (homeomorph (markedCuff j w)).val =
    (threeCuffs p hp n s j (modelCuffPhase p hp n j w)).val
  /-- The original germ is preserved off the union of the four regular supports. -/
  outside : ∀ y ∉ ⋃ i, regularOuterRimSupport p hp i margin width,
    BoundaryComparisonGermEq homeomorph M y
  /-- The closures of all four regular patches avoid both closed puncture walls. -/
  patch_disjoint_punctureWall : ∀ i b,
    Disjoint (closure (regularOuterRimPatch p hp i margin width))
      (range (closedPunctureWall p hp n b))
  /-- The four actual closed rectangles of the same corrected comparison. -/
  rectangle : ∀ e b, ActualRoundedRimRectangle p hp M homeomorph e b (P b) coreDepth

open private regularOuterRimSupport_subset_patch from
  ExoticS4.Paper.Manifold.SatelliteDisjointRegularOuterRimSupports

/-- Given a simultaneous four-rim comparison `W`, `W.homeomorph` preserves the original germ
at every point of each closed puncture wall
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem ActualFourRoundedRimComparison.punctureWall
    {p : ℕ} {hp : Odd p} {n : ℤ} {s : I} {M : Comparison p hp} {ε : ℝ}
    {P : ∀ b, RegularRimAngularIntervals b ε} (W : ActualFourRoundedRimComparison p hp n s M P)
    (b) (z) : BoundaryComparisonGermEq W.homeomorph M (closedPunctureWall p hp n b z) := by
  apply W.outside
  intro hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  exact disjoint_left.mp (W.patch_disjoint_punctureWall i b)
    (subset_closure (regularOuterRimSupport_subset_patch p hp i W.margin_pos
      (W.coreDepth_pos.trans W.coreDepth_lt_width) hi)) (mem_range_self z)

namespace ActualRoundedRimRectangle

variable {p : ℕ} {hp : Odd p} {M J : Comparison p hp} {e b : Bool}
  {ε δ : ℝ} {P : RegularRimAngularIntervals b ε}

variable (W : ActualRoundedRimRectangle p hp M J e b P δ)

/-- The target of a marked rectangle parameter in the intrinsic boundary
(X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
abbrev target (q : ClosedRimRectangle W.left W.right (-W.depth) W.depth) : Boundary p hp :=
  fullOuterSeamMap p hp e (W.native q)

/-- Given a closed rounded rim rectangle `W`, the image under `M` of the closure of its open
marked patch equals the range of `W.target`
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem image_closure_eq_range :
    M '' closure (markedRimPatch (if b then 1 else 0) W.old) = range W.target := by
  have hclosed : closure (markedRimPatch (if b then 1 else 0) W.old) =
      range (pantsInclusion (if b then 1 else 0) ∘ W.old) := by
    rw [closure_eq_self_union_frontier, W.frontier_eq, markedRimPatch,
      ← image_union, union_compl_self, image_univ]
  rw [hclosed, ← range_comp]
  exact congrArg range (funext W.original_seam)

/-- Given a closed rounded rim rectangle `W`, for every parameter `q`, the simultaneous
comparison carries the corrected marked parametrization `W.new q` to `W.target q`
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem corrected_seam (q : ClosedRimRectangle W.left W.right (-W.depth) W.depth) :
    J (pantsInclusion (if b then 1 else 0) (W.new q)) = W.target q := by
  have h := (W.germ q).1
  rw [← W.correction.seam q, W.correction.homeomorph.symm_apply_apply] at h
  exact (J.symm_apply_eq.mp h).symm.trans (W.correction.seam q)

/-- Given a closed rounded rim rectangle `W` and a point `x` on the frontier of its original
open marked patch, the simultaneous comparison `J` and its inverse have the original ambient
germs of `M` and `M.symm` at `M x`
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem germ_at_marked_frontier {x : MarkedSurface}
    (hx : x ∈ frontier (markedRimPatch (if b then 1 else 0) W.old)) :
    BoundaryComparisonGermEq J M (M x) ∧ J.symm =ᶠ[𝓝 (M x)] M.symm := by
  rw [W.frontier_eq] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  change BoundaryComparisonGermEq J M (M (pantsInclusion (if b then 1 else 0) (W.old q))) ∧
    J.symm =ᶠ[𝓝 (M (pantsInclusion (if b then 1 else 0) (W.old q)))] M.symm
  rw [W.original_seam]
  exact W.edge_germ q hq

/-- Given a closed rounded rim rectangle `W` with positive core depth `δ`, every zero-depth
outer-seam parameter over the closed angular core lies in the image of `W.native` at depth
zero and has a smooth local inverse in `J`
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem zero_core (hδ : 0 < δ) (q : fullOuterSeamDomain) (hq : q.val.2 = 0)
    (hangle : q.val.1 ∈ Circle.exp '' Icc P.coreLower P.coreUpper) :
    ∃ v, W.native v = q ∧ v.val.2 = 0 ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J
      (J.symm (fullOuterSeamMap p hp e q)) := by
  obtain ⟨v, hv, hl⟩ := W.core q (by simpa [hq] using hδ) hangle
  exact ⟨v, hv, (W.native_depth v).symm.trans (hv.symm ▸ hq), hl⟩

/-- Given a closed rounded rim rectangle `W` with positive core depth `δ`, a parameter `q`
fails smooth local invertibility for `J` at `J.symm (W.target q)` if and only if `q` has
depth zero, lies outside the closed angular core, and fails smooth local invertibility for
the individual correction `W.correction.homeomorph`
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem not_isLocalDiffeomorphAt_iff (hδ : 0 < δ)
    (q : ClosedRimRectangle W.left W.right (-W.depth) W.depth) :
    (¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J (J.symm (W.target q))) ↔
      q.val.2 = 0 ∧ (W.native q).val.1 ∉ Circle.exp '' Icc P.coreLower P.coreUpper ∧
      ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ W.correction.homeomorph
        (W.correction.homeomorph.symm (W.target q)) := by
  have hg := (W.germ q).isLocalDiffeomorphAt_iff
  refine ⟨?_, fun h hJ ↦ h.2.2 (hg.mp hJ)⟩
  intro h
  have hzero : q.val.2 = 0 := not_ne_iff.mp fun hq ↦ h (W.nonzero_local q hq)
  refine ⟨hzero, ?_, fun hc ↦ h (hg.mpr hc)⟩
  intro hangle
  obtain ⟨_, _, _, hc⟩ :=
    W.zero_core hδ (W.native q) ((W.native_depth q).trans hzero) hangle
  exact h hc

/-- Given a closed rounded rim rectangle `W` with positive core depth `δ`, the locus within
`range W.target` where `J` fails to be locally smoothly invertible equals the image under
`W.target` of the zero-depth parameters outside the closed angular core where
`W.correction.homeomorph` fails smooth local invertibility
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem failure_locus_eq (hδ : 0 < δ) :
    range W.target ∩
      {y | ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ J (J.symm y)} =
    W.target '' {q | q.val.2 = 0 ∧
      (W.native q).val.1 ∉ Circle.exp '' Icc P.coreLower P.coreUpper ∧
      ¬ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ W.correction.homeomorph
        (W.correction.homeomorph.symm (W.target q))} := by
  ext y
  constructor
  · rintro ⟨⟨q, rfl⟩, h⟩
    exact ⟨q, (W.not_isLocalDiffeomorphAt_iff hδ q).mp h, rfl⟩
  · rintro ⟨q, h, rfl⟩
    exact ⟨mem_range_self q, (W.not_isLocalDiffeomorphAt_iff hδ q).mpr h⟩

end ActualRoundedRimRectangle

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
