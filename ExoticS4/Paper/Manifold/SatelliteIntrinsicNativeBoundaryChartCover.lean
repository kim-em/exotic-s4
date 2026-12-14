import ExoticS4.Paper.Manifold.SatelliteIntrinsicFullOuterSeam
import ExoticS4.Paper.Manifold.SatelliteIntrinsicPunctureWalls
import ExoticS4.Paper.Manifold.SatelliteInnerEdgeStrips

/-!
# Native chart coverage of the intrinsic satellite boundary

The native coordinates distinguish open horizontal ends, the open
complementary annulus, the open puncture walls, and their joining circles.
The inner and outer seam charts cover the corresponding whole meridians at
zero signed depth (X, lines 652–656 and 857–898).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas

open AnnulusEndpoint EndPantsAnnuli SeparatingSlit DrilledTube

variable (p : ℕ) (hp : Odd p)

/-- The compact bar atlas used by its intrinsic boundary (X, lines 861–867). -/
local instance nativeBoundaryCoverBarChart :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  barChartedSpace p hp

local instance nativeBoundaryCoverBarManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

local instance nativeBoundaryCoverBoundaryManifold :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev IntrinsicBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))

private theorem endpoint_or_interior (t : I) :
    (∃ e : Bool, t = endpointHeight e) ∨ (t.val ∈ Ioo (0 : ℝ) 1) := by
  by_cases h₀ : t = 0
  · exact Or.inl ⟨false, h₀⟩
  by_cases h₁ : t = 1
  · exact Or.inl ⟨true, h₁⟩
  exact Or.inr ⟨lt_of_le_of_ne t.property.1 (fun h ↦ h₀ (Subtype.ext h.symm)),
    lt_of_le_of_ne t.property.2 (fun h ↦ h₁ (Subtype.ext h))⟩

private theorem endpoint_mem (e : Bool) : endpointHeight e = 0 ∨ endpointHeight e = 1 := by
  cases e <;> simp [endpointHeight]

private def innerAngle (b : Bool) (z : Pants)
    (hz : ‖z.val - EndPantsAnnuli.center b‖ = 1 / 4) : Circle :=
  ⟨4 * (z.val - EndPantsAnnuli.center b),
    mem_sphere_zero_iff_norm.mpr (by rw [norm_mul, hz]; norm_num)⟩

private theorem innerAngle_point (b : Bool) (z : Pants)
    (hz : ‖z.val - EndPantsAnnuli.center b‖ = 1 / 4) :
    EndPantsAnnuli.center b + (innerAngle b z hz : ℂ) / 4 = z.val := by
  change EndPantsAnnuli.center b + 4 * (z.val - EndPantsAnnuli.center b) / 4 = z.val
  ring

private theorem innerAngle_halfAnnulus (b : Bool) (z : Pants)
    (hz : ‖z.val - EndPantsAnnuli.center b‖ = 1 / 4) :
    (halfAnnulus b (innerAngle b z hz, 0)).val = z :=
  Subtype.ext ((halfAnnulus_inner b _).trans (innerAngle_point b z hz))

private theorem innerAngle_cuff (b : Bool) (z : Pants)
    (hz : ‖z.val - EndPantsAnnuli.center b‖ = 1 / 4) :
    InnerCorner.cuff b (innerAngle b z hz) = z := by
  apply Subtype.ext
  rw [InnerCorner.cuff_coe]
  have hc : InnerCorner.holeCenter b = EndPantsAnnuli.center b := by cases b <;> rfl
  rw [hc]
  calc
    _ = EndPantsAnnuli.center b + (innerAngle b z hz : ℂ) / 4 := by ring
    _ = z.val := innerAngle_point b z hz

private theorem outerRim_of_radius (z : Pants) (e : Bool) (hz : ‖z.val‖ = 2) :
    ∃ w : Circle, (fullOuterSeamRim p hp e w).val =
      fromPants p hp (z, endpointHeight e) := by
  obtain ⟨⟨w, t⟩, ht⟩ := (mem_outerWall (z, endpointHeight e)).mpr hz
  have hs : t = endpointHeight e := congrArg Prod.snd ht
  have hw : pantsAnnulus (w, endpointHeight e) = (z, endpointHeight e) := by simpa [hs] using ht
  exact ⟨w, congrArg (fromPants p hp) hw⟩

private theorem intrinsic_val_mem_boundarySurface (n : ℤ) (x : IntrinsicBoundary p hp) :
    x.val ∈ range (boundarySurface p hp) := by
  let P := placementHomeomorph p hp n
  let a := P.symm (physicalBoundary p hp x)
  have he := congrArg Subtype.val (P.apply_symm_apply (physicalBoundary p hp x))
  exact ⟨boundaryTwist n a, (physicalBar p hp).injective he⟩

/-- Given odd `p`, meridional winding `n`, and a point of the intrinsic compact
satellite boundary, the point lies in a native parametrization of an open
horizontal end, the open complementary annulus, an open puncture wall, an
inner edge, or a full outer seam. At an inner edge or outer rim the witness
is its meridian phase at signed depth zero
(X, lines 652–656 and 857–898). -/
theorem nativeBoundary_chart_cover (n : ℤ) (x : IntrinsicBoundary p hp) :
    (∃ (e : Bool) (z : endFace), (endFaceDiffeomorph p hp e z).val = x) ∨
    (∃ q : Circle × outsideHeights, (outsideFaceDiffeomorph p hp q).val = x) ∨
    (∃ (b : Bool) (q : Circle × outsideHeights), (punctureWallDiffeomorph p hp n b q).val = x) ∨
    (∃ (b e : Bool) (w : Circle),
      innerEdgeStrip p hp b e (w, ⟨0, by constructor <;> norm_num⟩) = x) ∨
    ∃ (e : Bool) (w : Circle),
      fullOuterSeamMap p hp e ⟨(w, 0), by norm_num [fullOuterSeamDomain]⟩ = x := by
  have hx := intrinsic_val_mem_boundarySurface p hp n x
  rw [boundarySurface_range] at hx
  rcases hx with ⟨⟨z, t⟩, ht, he⟩ | ⟨⟨w, t⟩, he⟩
  · rcases endpoint_or_interior t with ⟨e, rfl⟩ | ht'
    · by_cases hr : ‖z.val‖ = 2
      · obtain ⟨w, hw⟩ := outerRim_of_radius p hp z e hr
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e, w, ?_⟩)))
        rw [fullOuterSeamMap_zero]
        exact Subtype.ext (hw.trans he)
      · have hinterior : ‖z.val‖ < 2 := lt_of_le_of_ne z.property.2.2 hr
        by_cases hi : ∃ b : Bool, ‖z.val - EndPantsAnnuli.center b‖ = 1 / 4
        · obtain ⟨b, hb⟩ := hi
          let w := innerAngle b z hb
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨b, e, w, Subtype.ext ?_⟩)))
          rw [innerEdgeStrip_zero, innerAngle_cuff b z hb]
          exact he
        · have hl : 1 / 4 < ‖z.val‖ := lt_of_le_of_ne z.property.1 (fun h ↦
            hi ⟨false, by simpa [EndPantsAnnuli.center] using h.symm⟩)
          have hu : 1 / 4 < ‖z.val - 1‖ := lt_of_le_of_ne z.property.2.1 (fun h ↦
            hi ⟨true, by simpa [EndPantsAnnuli.center] using h.symm⟩)
          let q : endFace := ⟨z.val, hl, hu, hinterior⟩
          exact Or.inl ⟨e, q, Subtype.ext he⟩
    · have h₀ : t ≠ 0 := fun h ↦ ht'.1.ne' (congrArg Subtype.val h)
      have h₁ : t ≠ 1 := fun h ↦ ht'.2.ne (congrArg Subtype.val h)
      have hh : ‖z.val‖ = 1 / 4 ∨ ‖z.val - 1‖ = 1 / 4 :=
        ht.resolve_left h₀ |>.resolve_left h₁
      obtain ⟨b, hb⟩ : ∃ b : Bool, ‖z.val - EndPantsAnnuli.center b‖ = 1 / 4 := by
        rcases hh with hh | hh
        · exact ⟨false, by simpa [EndPantsAnnuli.center] using hh⟩
        · exact ⟨true, by simpa [EndPantsAnnuli.center] using hh⟩
      let q : Circle × outsideHeights := (innerAngle b z hb, ⟨t.val, ht'⟩)
      refine Or.inr (Or.inr (Or.inl ⟨b, q, Subtype.ext ?_⟩))
      rw [punctureWallDiffeomorph_native, innerAngle_halfAnnulus b z hb]
      exact he
  · rcases endpoint_or_interior t with ⟨e, rfl⟩ | ht
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e, w, ?_⟩)))
      rw [fullOuterSeamMap_zero]
      exact Subtype.ext ((outsideAnnulus_end p hp (w, endpointHeight e) (endpoint_mem e)).trans he)
    · let q : Circle × outsideHeights := (w, ⟨t.val, ht⟩)
      exact Or.inr (Or.inl ⟨q, Subtype.ext he⟩)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
