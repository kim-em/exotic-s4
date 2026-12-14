import ExoticS4.Paper.Manifold.SatelliteDisjointRegularOuterRimSupports
import ExoticS4.Paper.Manifold.SatelliteSelfCorrectionProtectsInnerSeams
import ExoticS4.Paper.Manifold.SatelliteThreeCollarTargets

/-!
# Regular rim patches away from the closed puncture walls

Paper X describes the three marking annuli and the attaching pairs of pants
(§2.2, lines 649–656), and the pants product and its outer cuff gluing
(§2.4, lines 857–875). In the formalization's unrounded pants coordinates,
the outer rim has radius two and both closed puncture cylinders lie strictly
inside that radius. Compactness gives a common signed-depth bound for the
four regular outer rim patches.
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open AnnulusEndpoint BarAtlas CornerRounding DrilledTube EndPantsAnnuli
open SeparatingSlit StandardMarking

variable (p : ℕ) (hp : Odd p)

/-- The compact bar atlas used for the intrinsic boundary (X, lines 857–867). -/
local instance protectedRimWallBarCharts :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth bar structure for the pants product (X, lines 857–867). -/
local instance protectedRimWallBarManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

private abbrev IntrinsicBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))

/-- The closed native puncture cylinder in the intrinsic boundary, including
both end circles and the mid-height representative of the strand meridian
(X, lines 857–869). -/
def closedPunctureWall (n : ℤ) (b : Bool) (x : Circle × I) : IntrinsicBoundary p hp :=
  (physicalBoundary p hp).symm (placementHomeomorph p hp n
    (CornerRounding.closedPunctureWallCoordinates b x.1 x.2))

/-- In the bar, the closed wall is the product of the inner circle with the
whole height interval (X, lines 857–867). -/
theorem closedPunctureWall_val (n : ℤ) (b : Bool) (x : Circle × I) :
    (closedPunctureWall p hp n b x).val =
      fromPants p hp ((halfAnnulus b (x.1, 0)).val, x.2) := by
  let a := CornerRounding.closedPunctureWallCoordinates b x.1 x.2
  have hnorm : ‖a.val.1.val - center b‖ = 1 / 4 := by
    change ‖(halfAnnulus b (x.1, 0)).val.val - center b‖ = 1 / 4
    rw [halfAnnulus_inner, add_sub_cancel_left]
    simp
  have hr : a.val ∈ retainedFaces := by
    refine Or.inr (Or.inr ?_)
    cases b
    · exact Or.inl (by simpa [EndPantsAnnuli.center] using hnorm)
    · exact Or.inr hnorm
  let k : retainedFaces := ⟨a.val, hr⟩
  apply (physicalBar p hp).injective
  change (physicalBoundary p hp (closedPunctureWall p hp n b x)).val = _
  rw [closedPunctureWall, Homeomorph.apply_symm_apply]
  change physicalBar p hp (boundarySurface p hp (boundaryTwist n a)) = _
  rw [show a = ⟨k.val, Or.inl k.property⟩ from rfl, boundaryTwist_retained,
    boundarySurface_retained]
  rfl

/-- The parametrization of the closed puncture cylinder is continuous on
the whole product (X, lines 857–867). -/
theorem closedPunctureWall_continuous (n : ℤ) (b : Bool) :
    Continuous (closedPunctureWall p hp n b) := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  simpa only [Function.comp_def, closedPunctureWall_val] using
    (fromPants_closed p hp).continuous.comp
      ((continuous_subtypeVal.comp ((halfAnnulus b).continuous.comp
        (continuous_fst.prodMk continuous_const))).prodMk continuous_snd :
        Continuous (fun x : Circle × I ↦ ((halfAnnulus b (x.1, 0)).val, x.2)))

/-- Each closed puncture cylinder has compact image in the intrinsic boundary
(X, lines 857–867). -/
theorem isCompact_range_closedPunctureWall (n : ℤ) (b : Bool) :
    IsCompact (range (closedPunctureWall p hp n b)) :=
  isCompact_range (closedPunctureWall_continuous p hp n b)

/-- The outer cuff at either end of the pants product is disjoint from both
closed puncture cylinders (X, lines 857–866). -/
theorem disjoint_fullOuterSeamRim_closedPunctureWall (n : ℤ) (e b : Bool) :
    Disjoint (range (fullOuterSeamRim p hp e)) (range (closedPunctureWall p hp n b)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨w, rfl⟩ ⟨x, h⟩
  have hval := congrArg Subtype.val h
  rw [closedPunctureWall_val, fullOuterSeamRim] at hval
  have hpoint := congrArg (fun q : Pants × I ↦ (q.1 : ℂ))
    ((fromPants_closed p hp).injective hval)
  change (halfAnnulus b (x.1, 0)).val.val = 2 * (w : ℂ) at hpoint
  have hnorm : ‖(halfAnnulus b (x.1, 0)).val.val‖ ≤ 15 / 8 := by
    rw [halfAnnulus_inner]
    apply (norm_add_le _ _).trans
    cases b <;> norm_num [EndPantsAnnuli.center]
  rw [hpoint, norm_mul, Circle.norm_coe] at hnorm
  norm_num at hnorm

/-- Each native inner seam lies on the corresponding closed puncture cylinder
at the height of that end (X, lines 857–866). -/
theorem innerEdgeStrip_zero_mem_closedPunctureWall (n : ℤ) (b e : Bool) (w : Circle) :
    innerEdgeStrip p hp b e (w, ⟨0, by constructor <;> norm_num⟩) ∈
      range (closedPunctureWall p hp n b) :=
  ⟨(w, endpointHeight e),
    (BarAtlas.innerEdgeStrip_zero_eq_closedPunctureWall p hp n b e w).symm⟩

private theorem eq_closedPunctureWall_of_strandMeridian (n : ℤ) (b : Bool)
    {z : IntrinsicBoundary p hp} {w : Circle}
    (h : physicalBar p hp z.val = (strandMeridian p hp n b w).val) :
    z = closedPunctureWall p hp n b (w, mid) := by
  apply Subtype.ext
  apply (physicalBar p hp).injective
  rw [closedPunctureWall_val, ← strandMeridian_apply p hp n b w]
  exact h

/-- Given an odd satellite parameter, a winding, a rounding time and a positive
phase margin, one signed-depth bound gives four compact supports inside open
outer rim patches. The patch closures are pairwise disjoint, lie in their
respective native seam images, and avoid both closed puncture cylinders and
the three marked cuffs under the physical boundary comparison
(Paper X, §2.2, lines 649–656, and §2.4, lines 857–875). -/
theorem exists_disjoint_regularOuterRimPatches_protect_walls (n : ℤ) (s : I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ 2 * r < 1 / 8 ∧
      Pairwise (fun i j ↦ Disjoint (closure (regularOuterRimPatch p hp i ε r))
        (closure (regularOuterRimPatch p hp j ε r))) ∧
      ∀ i, IsOpen (regularOuterRimPatch p hp i ε r) ∧
        IsCompact (regularOuterRimSupport p hp i ε r) ∧
        regularOuterRimSupport p hp i ε r ⊆ regularOuterRimPatch p hp i ε r ∧
        closure (regularOuterRimPatch p hp i ε r) ⊆ fullOuterSeamImage p hp i.1 ∧
        (∀ b, Disjoint (closure (regularOuterRimPatch p hp i ε r))
          (range (closedPunctureWall p hp n b))) ∧
        ∀ j : Fin 3, ∀ w : Circle, ∀ z ∈ closure (regularOuterRimPatch p hp i ε r),
          physicalBar p hp z.val ≠ (threeCuffs p hp n s j w).val := by
  let F := range (closedPunctureWall p hp n false) ∪ range (closedPunctureWall p hp n true)
  have hc : IsClosed F := (isCompact_range_closedPunctureWall p hp n false).isClosed.union
    (isCompact_range_closedPunctureWall p hp n true).isClosed
  have hd (i : Bool × Bool) :
      Disjoint (fullOuterSeamRim p hp i.1 '' separatedOuterRimPhases i.2 (ε / 2)) F := by
    rw [disjoint_union_right]
    exact ⟨(disjoint_fullOuterSeamRim_closedPunctureWall p hp n i.1 false).mono_left
      (image_subset_range _ _),
      (disjoint_fullOuterSeamRim_closedPunctureWall p hp n i.1 true).mono_left
        (image_subset_range _ _)⟩
  obtain ⟨r, hr, hdepth, hpair, hpatch⟩ :=
    exists_disjoint_regularOuterRimPatches_avoiding p hp n s hε hc hd
  refine ⟨r, hr, hdepth, hpair, fun i ↦ ?_⟩
  obtain ⟨ho, hK, hsub, hseam, hext, hwalls⟩ := hpatch i
  have hwall (b : Bool) : Disjoint (closure (regularOuterRimPatch p hp i ε r))
      (range (closedPunctureWall p hp n b)) := hwalls.mono_right (by
        cases b
        · exact subset_union_left
        · exact subset_union_right)
  refine ⟨ho, hK, hsub, hseam, hwall, fun j w z hz h ↦ ?_⟩
  fin_cases j
  · have he := eq_closedPunctureWall_of_strandMeridian p hp n false h
    exact disjoint_left.mp (hwall false) hz ⟨(w, mid), he.symm⟩
  · have he := eq_closedPunctureWall_of_strandMeridian p hp n true h
    exact disjoint_left.mp (hwall true) hz ⟨(w, mid), he.symm⟩
  · exact disjoint_left.mp hext hz ⟨w, h.symm⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
