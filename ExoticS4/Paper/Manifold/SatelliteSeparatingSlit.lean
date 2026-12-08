import ExoticS4.Paper.Manifold.SatelliteBoundaryReturn
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

/-!
# A separating circle on the satellite bar boundary

The chord with real coordinate `1/2` separates the two holes in the planar pants.
Its product with the height interval is a rectangle. Its four edges make up the
entire trace of the chord on the pants-product boundary. On the outside satellite
annulus the two vertical edges may take the preferred meridional winding of
X l.869–883, while both horizontal edges lie on the original end pants.
-/

open Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace SeparatingSlit

private abbrev Rim := Metric.sphere (0 : ℝ × ℝ) 1

private def halfLength : ℝ := √(15 / 4)

private theorem halfLength_sq : halfLength ^ 2 = 15 / 4 := Real.sq_sqrt (by norm_num)

private theorem halfLength_pos : 0 < halfLength := Real.sqrt_pos.mpr (by norm_num)

private def chord (x : ℝ) : ℂ := ⟨1 / 2, halfLength * x⟩

private theorem chord_lower (x : ℝ) :
    1 / 4 < ‖chord x‖ ∧ 1 / 4 < ‖chord x - 1‖ := by
  have hr := Complex.abs_re_le_norm (chord x)
  have hs := Complex.abs_re_le_norm (chord x - 1)
  change |(1 / 2 : ℝ)| ≤ _ at hr
  change |1 / 2 - (1 : ℝ)| ≤ _ at hs
  norm_num at hr hs
  exact ⟨by linarith, by linarith⟩

private theorem chord_norm_sq (x : ℝ) : ‖chord x‖ ^ 2 = 1 / 4 + 15 / 4 * x ^ 2 := by
  have hs := Complex.sq_norm_sub_sq_re (chord x)
  change ‖chord x‖ ^ 2 - (1 / 2) ^ 2 = (halfLength * x) ^ 2 at hs
  rw [mul_pow, halfLength_sq] at hs
  linarith

private theorem chord_mem_iff (x : ℝ) : chord x ∈ StandardMarking.compactPants ↔ |x| ≤ 1 := by
  change _ ∧ _ ∧ ‖chord x‖ ≤ 2 ↔ _
  rw [and_iff_right (chord_lower x).1.le, and_iff_right (chord_lower x).2.le, abs_le]
  have hs := chord_norm_sq x
  have hn := norm_nonneg (chord x)
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    nlinarith [mul_nonneg (by linarith : 0 ≤ x + 1) (by linarith : 0 ≤ 1 - x)]

private theorem chord_outer_iff (x : ℝ) : ‖chord x‖ = 2 ↔ |x| = 1 := by
  rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
  have hs := chord_norm_sq x
  constructor
  · intro he
    have h : (x - 1) * (x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h with h | h <;> grind
  · have hn := norm_nonneg (chord x)
    rintro (rfl | rfl) <;> nlinarith

private theorem rim_norm (a : Rim) : max |a.val.1| |a.val.2| = 1 := by
  simpa only [Prod.norm_def, Real.norm_eq_abs] using mem_sphere_zero_iff_norm.mp a.property

private theorem rim_x (a : Rim) : |a.val.1| ≤ 1 := (rim_norm a) ▸ le_max_left _ _

private theorem rim_y (a : Rim) : |a.val.2| ≤ 1 := (rim_norm a) ▸ le_max_right _ _

private def coord (a : Rim) : Pants × I :=
  (⟨chord a.val.1, (chord_mem_iff _).mpr (rim_x a)⟩,
   ⟨(a.val.2 + 1) / 2, by constructor <;> linarith [(abs_le.mp (rim_y a)).1, (abs_le.mp (rim_y a)).2]⟩)

private theorem mem_boundary_iff (z : Pants) (t : I) (x : ℝ) (hz : z.val = chord x) :
    (z, t) ∈ pantsProductBoundary ↔ t = 0 ∨ t = 1 ∨ |x| = 1 := by
  change ((t = 0 ∨ t = 1 ∨ ‖z.val‖ = _ ∨ ‖z.val - 1‖ = _) ∨ (z, t) ∈ range pantsAnnulus) ↔ _
  rw [mem_outerWall, show ((z, t).1 : ℂ) = chord x from hz, chord_outer_iff]
  grind [(chord_lower x).1, (chord_lower x).2]

private theorem coord_boundary (a : Rim) : coord a ∈ pantsProductBoundary := by
  apply (mem_boundary_iff _ _ _ rfl).mpr
  have he := rim_norm a
  rcases le_total |a.val.1| |a.val.2| with h | h
  · rw [max_eq_right h, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at he
    rcases he with he | he
    · exact Or.inr (Or.inl (Subtype.ext (by change (a.val.2 + 1) / 2 = 1; linarith)))
    · exact Or.inl (Subtype.ext (by change (a.val.2 + 1) / 2 = 0; linarith))
  · exact Or.inr (Or.inr ((max_eq_left h).symm.trans he))

private def rectRim : C(Rim, pantsProductBoundary) :=
  ⟨fun a ↦ ⟨coord a, coord_boundary a⟩, by
    apply Continuous.subtype_mk
    apply Continuous.prodMk <;> apply Continuous.subtype_mk
    · simp only [chord, Complex.mk_eq_add_mul_I]
      fun_prop
    · fun_prop⟩

/-- The real coordinate of a point in the model boundary measures which hole its pants
coordinate faces. -/
def realCoordinate : C(pantsProductBoundary, ℝ) :=
  ⟨fun q ↦ (q.val.1 : ℂ).re, by fun_prop⟩

private theorem rectRim_closed : IsClosedEmbedding rectRim := by
  refine rectRim.continuous.isClosedEmbedding fun a b h ↦ Subtype.ext (Prod.ext ?_ ?_)
  · have e := congrArg (fun q : pantsProductBoundary ↦ (q.val.1 : ℂ).im) h
    exact mul_left_cancel₀ halfLength_pos.ne' e
  · have e := congrArg (fun q : pantsProductBoundary ↦ (q.val.2 : ℝ)) h
    change (a.val.2 + 1) / 2 = (b.val.2 + 1) / 2 at e
    linarith

private theorem rectRim_range : range rectRim = {q | realCoordinate q = 1 / 2} := by
  ext q
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro h
    let z := q.val.1
    let t := q.val.2
    let x := z.val.im / halfLength
    have hz : z.val = chord x :=
      Complex.ext h (by change z.val.im = halfLength * (z.val.im / halfLength); field_simp [halfLength_pos.ne'])
    have hx := (chord_mem_iff x).mp (hz ▸ z.property)
    have ht : |2 * t.val - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.property.1],
      by linarith [t.property.2]⟩
    have hmax : max |x| |2 * t.val - 1| = 1 := by
      apply le_antisymm (max_le hx ht)
      rcases (mem_boundary_iff z t x hz).mp q.property with h | h | h
      · simp [h]
      · norm_num [h]
      · simp [h]
    let a : Rim := ⟨(x, 2 * t.val - 1), mem_sphere_zero_iff_norm.mpr hmax⟩
    refine ⟨a, Subtype.ext (Prod.ext (Subtype.ext hz.symm) (Subtype.ext ?_))⟩
    change (2 * t.val - 1 + 1) / 2 = t.val
    ring

private def circleRim : Circle ≃ₜ Rim :=
  TauCeti.sphereHomeomorphOfFinrankEq (by simp)

/-- The full rectangular perimeter in the pants-product boundary. -/
def modelCuff : C(Circle, pantsProductBoundary) := rectRim.comp circleRim.toContinuousMap

theorem modelCuff_closed : IsClosedEmbedding modelCuff :=
  rectRim_closed.comp circleRim.isClosedEmbedding

theorem modelCuff_range : range modelCuff = {q | realCoordinate q = 1 / 2} := by
  change range (rectRim ∘ circleRim) = _
  rw [circleRim.surjective.range_comp, rectRim_range]

/-- A peripheral point on the lower pants, in the coordinates used to base the return. -/
def lowPoint (z : Circle) : pantsProductBoundary :=
  ⟨(outerCuff z, 0), Or.inl (Or.inl rfl)⟩

private theorem lowPoint_re (z : Circle) : realCoordinate (lowPoint z) = 2 * (z : ℂ).re := by
  change (2 * (z : ℂ)).re = _
  simp

private def endPants (t : I) (ht : t = 0 ∨ t = 1) : C(Pants, pantsProductBoundary) :=
  ⟨fun z ↦ ⟨(z, t), Or.inl (ht.imp_right Or.inl)⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

private theorem joined_low (q : pantsProductBoundary) : Joined q (lowPoint 1) := by
  let _ : PathConnectedSpace StandardMarking.planarPants :=
    inferInstanceAs (PathConnectedSpace TauCeti.ThricePuncturedSphere)
  let _ : PathConnectedSpace Pants := StandardMarking.compactPantsHomotopyEquiv.symm.pathConnectedSpace
  have along (t : I) (ht : t = 0 ∨ t = 1) (z : Pants) :
      Joined (endPants t ht z) (endPants t ht (outerCuff 1)) :=
    (PathConnectedSpace.joined z _).map (endPants t ht).continuous
  have down (z : Pants) (hz : ∀ t : I, (z, t) ∈ pantsProductBoundary) (t : I) :
      Joined (⟨(z, t), hz t⟩ : pantsProductBoundary) ⟨(z, 0), hz 0⟩ :=
    (PathConnectedSpace.joined t 0).map
      ((continuous_const.prodMk continuous_id).subtype_mk hz)
  obtain ⟨⟨z, t⟩, h⟩ := q
  by_cases ht : t = 0 ∨ t = 1
  · exact (along t ht z).trans (down (outerCuff 1) (fun s ↦ Or.inr ⟨(1, s), rfl⟩) t)
  · have wall (s : I) : (z, s) ∈ pantsProductBoundary := by
      obtain (he | ⟨a, ha⟩) := h
      · rcases he with h₀ | h₁ | hh
        · exact (ht (Or.inl h₀)).elim
        · exact (ht (Or.inr h₁)).elim
        · exact Or.inl (Or.inr (Or.inr hh))
      · have he : outerCuff a.1 = z := congrArg (fun q : Pants × I ↦ q.1) ha
        exact Or.inr ⟨(a.1, s), Prod.ext he rfl⟩
    exact (down z wall t).trans (along 0 (Or.inl rfl) z)

private theorem modelCuff_separates : ¬IsPreconnected (range modelCuff)ᶜ := by
  rw [modelCuff_range]
  intro hs
  let s := {q : pantsProductBoundary | realCoordinate q = 1 / 2}ᶜ
  have hl : realCoordinate (lowPoint (-1)) = -2 := by simp [lowPoint_re]
  have hr : realCoordinate (lowPoint 1) = 2 := by simp [lowPoint_re]
  have left : -2 ∈ realCoordinate '' s := ⟨lowPoint (-1), by change ¬_ = _; rw [hl]; norm_num, hl⟩
  have right : 2 ∈ realCoordinate '' s := ⟨lowPoint 1, by change ¬_ = _; rw [hr]; norm_num, hr⟩
  obtain ⟨q, hq, he⟩ := (hs.image realCoordinate realCoordinate.continuous.continuousOn).ordConnected.out
    left right (show (1 / 2 : ℝ) ∈ Icc (-2) 2 by constructor <;> norm_num)
  exact hq he

open DrilledTube

variable (p : ℕ) (hp : Odd p)

/-- Place the product boundary on the physical drilled bar using the indicated outside winding. -/
def placement (n : ℤ) : C(pantsProductBoundary, physicalExterior p hp) :=
  (physicalBar p hp).toContinuousMap.comp <|
    (boundarySurface p hp).comp (boundaryTwist n).toContinuousMap

theorem placement_closed (n : ℤ) : IsClosedEmbedding (placement p hp n) :=
  (physicalBar p hp).isClosedEmbedding.comp
    ((boundarySurface_closed p hp).comp (boundaryTwist n).isClosedEmbedding)

theorem placement_range (n : ℤ) : range (placement p hp n) = boundaryFaces p hp := by
  change range (((physicalBar p hp) ∘ (boundarySurface p hp)) ∘ (boundaryTwist n)) = _
  rw [(boundaryTwist n).surjective.range_comp, range_comp]
  rfl

/-- Before cutting the circle, the entire physical boundary surface is path connected. -/
theorem boundaryFaces_pathConnected : IsPathConnected (boundaryFaces p hp) := by
  let _ : PathConnectedSpace pantsProductBoundary :=
    ⟨⟨lowPoint 1⟩, fun x y ↦ (joined_low x).trans (joined_low y).symm⟩
  rw [← placement_range p hp 0]
  exact isPathConnected_range (placement p hp 0).continuous

/-- The winding convention on the meridian of angle zero gives the published spanning arc
pointwise, traveling from the high pants to the low pants. -/
theorem placement_spanningArc (n : ℤ) (t : I) :
    placement p hp n ⟨pantsAnnulus (1, σ t), Or.inr ⟨_, rfl⟩⟩ = spanningArc p hp n t := by
  change physicalBar p hp (boundarySurface p hp (boundaryTwist n _)) = _
  rw [boundaryTwist_outer, boundarySurface_outer, spanningArc_eq_outsideAnnulus]
  congr 2
  simp [outerWallTurn, unitInterval.coe_symm_eq]

/-- The rectangle's four edges form one embedded circle on the physical satellite boundary. -/
def cuff (n : ℤ) : C(Circle, physicalExterior p hp) := (placement p hp n).comp modelCuff

theorem cuff_closed (n : ℤ) : IsClosedEmbedding (cuff p hp n) :=
  (placement_closed p hp n).comp modelCuff_closed

/-- Removing this single circle disconnects the embedded satellite boundary, for every
outside winding and hence also for the preferred longitude winding of the given tube. -/
theorem cuff_separates (n : ℤ) : ¬IsPreconnected (boundaryFaces p hp \ range (cuff p hp n)) := by
  have hr : (placement p hp n) '' (range modelCuff)ᶜ = boundaryFaces p hp \ range (cuff p hp n) := by
    rw [image_compl_eq_range_sdiff_image (placement_closed p hp n).injective, placement_range]
    change _ = _ \ range (placement p hp n ∘ modelCuff)
    rw [range_comp]
  rw [← hr, (placement_closed p hp n).isInducing.isPreconnected_image]
  exact modelCuff_separates

private def cornerAngle : ℝ := Real.arccos (1 / 4)

/-- Follow the low outer meridian from its marked basepoint to the upper endpoint of the chord. -/
def lowAccess : Path (lowPoint 1) (lowPoint (Circle.exp cornerAngle)) where
  toFun t := lowPoint (Circle.exp (t.val * cornerAngle))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((outerCuff.continuous.comp (by fun_prop)).prodMk continuous_const)
  source' := by simp
  target' := by simp

private theorem lowAccess_corner : lowPoint (Circle.exp cornerAngle) ∈ range modelCuff := by
  rw [modelCuff_range]
  change realCoordinate _ = _
  rw [lowPoint_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    cornerAngle, Real.cos_arccos (by norm_num) (by norm_num)]
  norm_num

private theorem placement_lowPoint (n : ℤ) (z : Circle) :
    placement p hp n (lowPoint z) = physicalSlice p hp 0 (outerCuff z) := by
  change physicalBar p hp (boundarySurface p hp (boundaryTwist n _)) = _
  rw [show lowPoint z = ⟨(outerCuff z, 0), Or.inl (Or.inl rfl)⟩ from rfl,
    boundaryTwist_retained n ⟨_, Or.inl rfl⟩, boundarySurface_retained p hp ⟨_, Or.inl rfl⟩]
  rfl

/-- The lower end's actual marked basepoint has an access path to the cuff, entirely on the
physical boundary and compatible with the specified longitude winding. -/
theorem low_end_access (n : ℤ) : ∃ q ∈ range (cuff p hp n),
    JoinedIn (boundaryFaces p hp) (endBase p hp 0) q := by
  refine ⟨placement p hp n (lowPoint (Circle.exp cornerAngle)), ?_, ?_⟩
  · obtain ⟨w, hw⟩ := lowAccess_corner
    exact ⟨w, congrArg (placement p hp n) hw⟩
  · change JoinedIn _ (physicalSlice p hp 0 (outerCuff 1)) _
    rw [← placement_lowPoint p hp n 1]
    exact ⟨lowAccess.map (placement p hp n).continuous, fun t ↦
      placement_range p hp n ▸ mem_range_self (lowAccess t)⟩

end SeparatingSlit
end ExoticS4.KnotBar.Satellite.MarkedSatellite
