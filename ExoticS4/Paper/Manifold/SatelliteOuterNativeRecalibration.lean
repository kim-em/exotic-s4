import ExoticS4.Paper.Manifold.SatelliteBoundaryRadialRescaledComparison
import ExoticS4.Paper.Manifold.SatelliteRadialOuterNativeTransition

/-!
# Signed outer strip coordinates for the rescaled marked boundary

The chord parameter and signed transverse coordinate give a chart near the
outer rim where the end pants meet the exterior annulus. A marking
homeomorphism pulls this chart back to the marked surface. Compatibility
with a standard pants inclusion assumes the rescaled radial placement formula
on that inclusion. See Paper X, §2.2, lines 652–656 and §2.4, lines 864–883
for the boundary marking and the pants product of the knot bar.
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube StandardMarking

/-- The compact bar atlas used by its induced boundary charts. -/
local instance outerStripSourceBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) := barChartedSpace p hp
/-- Smoothness of the compact bar with this atlas. -/
local instance outerStripSourceBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) := barIsManifold p hp
/-- The induced intrinsic smooth boundary of the compact bar. -/
local instance outerStripSourceBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

variable (p : ℕ) (hp : Odd p) (e plus : Bool) (n : ℤ)
variable (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))

/-- Given a marking homeomorphism `H`, pull back the open outer-rim chart along `H`.
The inverse gives the chord parameter and signed transverse coordinate
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def markedOuterStrip :
    outerStrip ≃ₜ (H ⁻¹' (outerStripImage p hp e plus n : Set _)) :=
  (outerStripDiffeomorph p hp e plus n).toHomeomorph.trans
    (H.symm.image _ |>.trans (.setCongr (by
      ext z
      constructor
      · rintro ⟨y,hy,rfl⟩
        change H (H.symm y) ∈ outerStripImage p hp e plus n
        rwa [H.apply_symm_apply]
      · intro hz
        exact ⟨H z,hz,H.symm_apply_apply z⟩)))

/-- Given a marking homeomorphism `H`, applying `H` to `markedOuterStrip` recovers the
intrinsic smooth strip pointwise (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem markedOuterStrip_apply (q : outerStrip) :
    H (markedOuterStrip p hp e plus n H q).val = (outerStripDiffeomorph p hp e plus n q).val :=
  H.apply_symm_apply _

/-- Given a marking homeomorphism `H`, the composition of `H` with `markedOuterStrip` is a
smooth local diffeomorphism across zero depth
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem markedOuterStrip_local :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
      (fun q ↦ H (markedOuterStrip p hp e plus n H q).val) := by
  simp only [markedOuterStrip_apply]
  exact outerStripMap_local p hp e plus n

/-- Given a marking homeomorphism `H`, a strip point of signed depth in `[-1 / 32, 0]`, and a
pants point whose planar coordinate equals `outerEndPlanar plus q.val`, the strip places that
point on the end pants at the chosen endpoint height
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem markedOuterStrip_end (q : outerStrip) (hv : q.val.2 ≤ 0)
    (hnear : |q.val.2| ≤ 1 / 32) (z : Pants) (hz : z.val = outerEndPlanar plus q.val) :
    (H (markedOuterStrip p hp e plus n H q).val).val =
      fromPants p hp (z, AnnulusEndpoint.endpointHeight e) := by
  rw [markedOuterStrip_apply]
  exact outerStripDiffeomorph_endPlanar p hp e plus n q hv hnear z hz

/-- Given a marking homeomorphism `H` and a strip point of signed depth in `[0, 1 / 32]`, the
strip maps into the exterior annulus with phase independent of depth and height obtained by
dividing the depth by `2 * Real.pi - 1` and measuring from the chosen endpoint
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem markedOuterStrip_wall (q : outerStrip) (hv : 0 ≤ q.val.2)
    (hnear : |q.val.2| ≤ 1 / 32) :
    let v : Band := ⟨q.val.2,q.property.2.1.le,q.property.2.2.le⟩
    (H (markedOuterStrip p hp e plus n H q).val).val =
      outsideAnnulus p hp (corePhase plus q.val.1, wallParam e v hv) := by
  intro v
  rw [markedOuterStrip_apply]
  change arc p hp 1 e plus n q.val.1 v = _
  unfold arc
  rw [polar_rounded_near e plus n q.val.1 hnear]
  exact outer_end p hp e _ v hv

open EndPantsAnnuli SeparatingSlit
open private turn wallQ wall_moved wall_placed placed_end from
  ExoticS4.Paper.Manifold.SatelliteRoundedCuff

/-- Coordinates on the original physical model, before applying the radial
change. This formula uses only the native strip and the radial comparison. -/
def outerStripSourcePoint (s : I) (q : outerStrip) : boundaryFaces p hp :=
  (radialRescaledPhysicalBoundary p hp n s).symm
    (physicalBoundary p hp (outerStripDiffeomorph p hp e plus n q).val)

section
attribute [local irreducible] physicalBoundary radialRescaledPhysicalBoundary

/-- Given a marking homeomorphism `H`, pulling `H (markedOuterStrip ... q)` back along the
rescaled radial boundary comparison gives `outerStripSourcePoint`
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem markedOuterStrip_sourcePoint (s : I) (q : outerStrip) :
    (radialRescaledPhysicalBoundary p hp n s).symm
      (physicalBoundary p hp (H (markedOuterStrip p hp e plus n H q).val)) =
        outerStripSourcePoint p hp e plus n s q := by
  unfold outerStripSourcePoint
  exact congrArg (fun z : (𝓡∂ 3).boundary (Bar p hp) ↦
    (radialRescaledPhysicalBoundary p hp n s).symm (physicalBoundary p hp z))
    (markedOuterStrip_apply p hp e plus n H q)

end

attribute [local irreducible] radialPhysicalBoundaryWith placementHomeomorph

private theorem fixedWall (s : I) (w : Circle) (t : I) :
    let a := physicalAmbient p hp n s (placementHomeomorph p hp n (wallQ w t))
    radialRescaledPhysicalBoundary p hp n s a = a := by
  intro a
  dsimp only [a]
  change radialPhysicalBoundaryWith innerRadialParameterChange p hp n s
    (physicalAmbient p hp n s (placementHomeomorph p hp n (wallQ w t))) = _
  rw [radialPhysicalBoundary_placedWith]
  suffices radialProductBoundaryWith innerRadialParameterChange (wallQ w t) =
    wallQ w t by rw [this]
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  exact radialPants_fixedWith _ _ (Or.inr (Or.inr (Or.inl ((mem_outerWall _).mp ⟨(w,t),rfl⟩))))

/-- Given a strip point of signed depth in `[0, 1 / 32]`, the inverse wall placement unwinds
both the integer meridian twist and the rounded angular correction, including at zero depth
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem outerStripSourcePoint_wall (s : I) (q : outerStrip) (hv : 0 ≤ q.val.2)
    (hnear : |q.val.2| ≤ 1 / 32) :
    let v : Band := ⟨q.val.2,q.property.2.1.le,q.property.2.2.le⟩
    let t := wallParam e v hv
    let w := (Circle.exp (turn n s t))⁻¹ *
      ((Circle.exp (n * (2 * Real.pi) * (1-t.val)))⁻¹ * corePhase plus q.val.1)
    outerStripSourcePoint p hp e plus n s q =
      physicalAmbient p hp n s (placementHomeomorph p hp n (wallQ w t)) := by
  intro v t w
  apply (radialRescaledPhysicalBoundary p hp n s).symm_apply_eq.mpr
  rw [fixedWall]
  apply Subtype.ext
  change physicalBar p hp (outerStripDiffeomorph p hp e plus n q).val.val =
    (placementHomeomorph p hp n (modelAmbient n s
      ((placementHomeomorph p hp n).symm (placementHomeomorph p hp n _)))).val
  rw [Homeomorph.symm_apply_apply,wall_moved,wall_placed]
  apply congrArg (physicalBar p hp)
  change arc p hp 1 e plus n q.val.1 v = _
  unfold arc
  rw [polar_rounded_near e plus n q.val.1 hnear,outer_end p hp e _ v hv]
  apply congrArg (outsideAnnulus p hp)
  exact Prod.ext (by change corePhase plus q.val.1 = _ * (_ * w); simp [w]) rfl

private theorem endpoint (e : Bool) :
    AnnulusEndpoint.endpointHeight e = 0 ∨ AnnulusEndpoint.endpointHeight e = 1 := by
  cases e <;> simp [AnnulusEndpoint.endpointHeight]

/-- Given a strip point of signed depth in `[-1 / 32, 0]` and a pants point whose planar
coordinate equals `outerEndPlanar plus q.val`, at initial rounding (`s = 0`) the source point
keeps the endpoint height and pulls the planar point back by the inverse radial map
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem outerStripSourcePoint_end (q : outerStrip) (hv : q.val.2 ≤ 0)
    (hnear : |q.val.2| ≤ 1 / 32) (z : Pants) (hz : z.val = outerEndPlanar plus q.val) :
    outerStripSourcePoint p hp e plus n 0 q =
      endPantsOnBoundary p hp _ (endpoint e)
        ((radialPantsWith innerRadialParameterChange).symm z) := by
  apply (radialRescaledPhysicalBoundary p hp n 0).symm_apply_eq.mpr
  let t := AnnulusEndpoint.endpointHeight e
  let y := (radialPantsWith innerRadialParameterChange).symm z
  let a : pantsProductBoundary := ⟨(y,t), Or.inl ((endpoint e).imp_right Or.inl)⟩
  rw [← placed_end p hp n y t (endpoint e)]
  change _ = radialPhysicalBoundaryWith _ _ _ _ _ (placementHomeomorph p hp n a)
  rw [← physicalAmbient_initial p hp n (placementHomeomorph p hp n a),
    radialPhysicalBoundary_placedWith,physicalAmbient_initial]
  have ha : radialProductBoundaryWith innerRadialParameterChange a =
      ⟨(z,t),Or.inl ((endpoint e).imp_right Or.inl)⟩ := by
    exact Subtype.ext
      (Prod.ext ((radialPantsWith innerRadialParameterChange).apply_symm_apply z) rfl)
  rw [ha,placed_end p hp n z t (endpoint e)]
  apply Subtype.ext
  change physicalBar p hp (outerStripDiffeomorph p hp e plus n q).val.val = _
  rw [outerStripDiffeomorph_endPlanar p hp e plus n q hv hnear z hz]
  rfl

/-- Given a strip point of nonpositive signed depth, construct the corresponding native planar
point in `Pants` (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def outerStripEndPoint (q : outerStrip) (hv : q.val.2 ≤ 0) : Pants := by
  let z := outerEndPlanar plus q.val
  have hn : ‖z‖ = 2+q.val.2 := by
    change ‖((2 + q.val.2 : ℝ) : ℂ) * (corePhase plus q.val.1 : ℂ)‖ = _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [q.property.2.1])]
    simp
  have h := norm_sub_norm_le z (1 : ℂ)
  rw [norm_one,hn] at h
  refine ⟨z,?_⟩
  change 1/4 ≤ ‖z‖ ∧ 1/4 ≤ ‖z-1‖ ∧ ‖z‖ ≤ 2
  rw [hn]
  exact ⟨by linarith [q.property.2.1],by linarith [q.property.2.1],by linarith⟩

/-- Given a strip point at zero depth (`q.val.2 = 0`), the source point is the original
physical end point, for either end, either branch, all windings, and all rounding times
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem outerStripSourcePoint_seam (s : I) (q : outerStrip) (h : q.val.2 = 0) :
    outerStripSourcePoint p hp e plus n s q =
      endPantsOnBoundary p hp _ (endpoint e) (outerStripEndPoint plus q h.le) := by
  have hw := outerStripSourcePoint_wall p hp e plus n s q h.ge (by simp [h])
  have hf : radialRescaledPhysicalBoundary p hp n s (outerStripSourcePoint p hp e plus n s q) =
      outerStripSourcePoint p hp e plus n s q := by
    rw [hw]
    exact fixedWall p hp n s _ _
  rw [← hf]
  unfold outerStripSourcePoint
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change physicalBar p hp (outerStripDiffeomorph p hp e plus n q).val.val = _
  rw [outerStripDiffeomorph_endPlanar p hp e plus n q h.le (by simp [h])
    (outerStripEndPoint plus q h.le) rfl]
  rfl

/-- Given the rescaled radial placement formula for `H` on pants inclusion
`i`, the marked point and the strip point coincide precisely when their
inverse images under the radial boundary homeomorphism coincide
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem markedOuterStrip_pants_iff (s : I) (i : Fin 2)
    (E : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
    (hH : ∀ z : planarPants, physicalBar p hp (H (pantsInclusion i z)).val =
      (radialRescaledPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) E).symm z.val)).val)
    (z : planarPants) (q : outerStrip) :
    pantsInclusion i z = (markedOuterStrip p hp e plus n H q).val ↔
      (normalizedChart p hp n s (decide (i = 1)) E).symm z.val =
        outerStripSourcePoint p hp e plus n s q := by
  rw [← H.injective.eq_iff,markedOuterStrip_apply,← (physicalBoundary p hp).injective.eq_iff]
  have hplaced : physicalBoundary p hp (H (pantsInclusion i z)) =
      radialRescaledPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) E).symm z.val) := Subtype.ext (hH z)
  rw [hplaced]
  exact (radialRescaledPhysicalBoundary p hp n s).toEquiv.eq_symm_apply.symm

/-- Given a smoothed half-annulus point matching `outerEndPlanar plus q.val` for a strip point
of signed depth in `[-1 / 32, 0]`, at initial rounding (`s = 0`) the inverse radial map
preserves the phase and applies the inverse interval homeomorphism to the radial parameter
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem outerStripSourcePoint_end_ray (b : Bool) (a : Circle × I) (q : outerStrip)
    (hv : q.val.2 ≤ 0) (hnear : |q.val.2| ≤ 1 / 32)
    (ha : (smoothHalfAnnulus b a).val.val = outerEndPlanar plus q.val) :
    outerStripSourcePoint p hp e plus n 0 q = endPantsOnBoundary p hp _ (endpoint e)
      (halfAnnulus b (a.1,innerRadialParameterChange.homeomorph.symm a.2)).val := by
  rw [outerStripSourcePoint_end p hp e plus n q hv hnear (smoothHalfAnnulus b a).val ha]
  apply congrArg (endPantsOnBoundary p hp _ (endpoint e))
  apply (radialPantsWith innerRadialParameterChange).symm_apply_eq.mpr
  rw [radialPants_halfWith,Homeomorph.apply_symm_apply]

/-- For each rounding parameter one rescaled boundary marking realizes all
the outer-rim strips and preserves the prescribed parametrizations of the
three marked cuffs (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).
Its compatibility with the two pants inclusions is expressed by the inverse
radial placement formula. -/
theorem exists_rescaledStandardBoundary_outerStrip (p : ℕ) (hp : Odd p) (n : ℤ) :
    ∃ (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)), (∀ b, E b 0 = 0 ∧ E b 1 = 1) ∧
      ∀ s : I, ∃ H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp),
        (∀ (r : Fin 3) w, physicalBar p hp (H (markedCuff r w)).val =
          (threeCuffs p hp n s r (modelCuffPhase p hp n r w)).val) ∧
        ∀ e plus, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
          (fun q ↦ H (markedOuterStrip p hp e plus n H q).val) ∧
          ∀ (i : Fin 2) (z : planarPants) (q : outerStrip),
            pantsInclusion i z = (markedOuterStrip p hp e plus n H q).val ↔
            (normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val =
              outerStripSourcePoint p hp e plus n s q := by
  obtain ⟨E,hE,h⟩ := exists_intrinsicRadialRescaledStandardBoundary p hp n
  refine ⟨E,hE,fun s ↦ ?_⟩
  obtain ⟨H,hp',hc,_⟩ := h s
  exact ⟨H,hc,fun e plus ↦ ⟨markedOuterStrip_local p hp e plus n H,
    fun i ↦ markedOuterStrip_pants_iff p hp e plus n H s i _ (hp' i)⟩⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
