import ExoticS4.Paper.Manifold.SatelliteContourPieces
import ExoticS4.Paper.Manifold.SatelliteSeparatingSlit

/-!
# The oriented rectangular slit in the marked satellite boundary

The two vertical sides wind on the same complementary annulus. Sliding the upper
and lower meridian approaches over this annulus replaces the four sides by the
two opposite strand meridians and their outside transport (X l.868–883).
-/

open Set
open scoped unitInterval commutatorElement

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace SeparatingSlit
open DrilledTube OneHoleContour

variable (p : ℕ) (hp : Odd p) (n : ℤ)

private def place (q : pantsProductBoundary) : boundaryFaces p hp :=
  ⟨placement p hp n q, placement_range p hp n ▸ mem_range_self q⟩

private theorem place_continuous : Continuous (place p hp n) :=
  (placement p hp n).continuous.subtype_mk _

private abbrev low := endPantsOnBoundary p hp 0 (Or.inl rfl)
private abbrev high := endPantsOnBoundary p hp 1 (Or.inr rfl)

private theorem place_end (q : Pants) (t : I) (ht : t = 0 ∨ t = 1) :
    place p hp n ⟨(q, t), Or.inl (ht.imp_right Or.inl)⟩ = endPantsOnBoundary p hp t ht q := by
  apply Subtype.ext
  change physicalBar p hp (boundarySurface p hp (boundaryTwist n _)) = _
  rw [boundaryTwist_retained n ⟨(q, t), ht.imp_right Or.inl⟩,
    boundarySurface_retained p hp ⟨(q, t), ht.imp_right Or.inl⟩]
  rfl

private def onWall (z : Pants) (h : ‖(z : ℂ)‖ = 2) (t : I) : pantsProductBoundary :=
  ⟨(z, t), Or.inr ((mem_outerWall _).mpr h)⟩

/-- Ascend from the low pants to the high pants on the wound outside annulus at the
given outer-cuff point. -/
def ascend (z : Pants) (hz : ‖(z : ℂ)‖ = 2) : Path (low p hp z) (high p hp z) where
  toFun t := place p hp n (onWall z hz t)
  continuous_toFun := (place_continuous p hp n).comp
    ((continuous_const.prodMk continuous_id).subtype_mk _)
  source' := place_end p hp n z 0 (Or.inl rfl)
  target' := place_end p hp n z 1 (Or.inr rfl)

private theorem central_norm : ‖(outerCuff 1 : ℂ)‖ = 2 := by change ‖2 * ((1 : Circle) : ℂ)‖ = 2; simp

private theorem ascend_central : ascend p hp n (outerCuff 1) central_norm =
    (outsidePathOnBoundary p hp n).symm := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change placement p hp n ⟨pantsAnnulus (1, t), Or.inr ⟨_, rfl⟩⟩ = spanningArc p hp n (σ t)
  simpa only [unitInterval.symm_symm] using placement_spanningArc p hp n (σ t)

private theorem rim_square {a b : Pants} (γ : Path a b)
    (ha : ‖(a : ℂ)‖ = 2) (hb : ‖(b : ℂ)‖ = 2) (h : ∀ t, ‖(γ t : ℂ)‖ = 2) :
    ((γ.map (low p hp).continuous).trans (ascend p hp n b hb)).Homotopic
      ((ascend p hp n a ha).trans (γ.map (high p hp).continuous)) := by
  let H : C(I × I, boundaryFaces p hp) :=
    ⟨fun q ↦ place p hp n (onWall (γ q.1) (h q.1) q.2), (place_continuous p hp n).comp
      (((γ.continuous.comp continuous_fst).prodMk continuous_snd).subtype_mk _)⟩
  apply homotopic_of_square H
  · intro s
    exact (place_end p hp n (γ s) 0 (Or.inl rfl)).symm
  · intro t
    apply congrArg (place p hp n)
    apply Subtype.ext
    exact Prod.ext γ.target.symm rfl
  · intro t
    apply congrArg (place p hp n)
    apply Subtype.ext
    exact Prod.ext γ.source.symm rfl
  · intro s
    exact (place_end p hp n (γ s) 1 (Or.inr rfl)).symm

private theorem upperCorner_norm : ‖(loop upperCut : ℂ)‖ = 2 := by
  simpa only [upperApproach.target] using upperApproach_norm 1

private theorem lowerCorner_norm : ‖(loop lowerCut : ℂ)‖ = 2 := by
  simpa only [lowerReturn.source] using lowerReturn_norm 0

private abbrev upperRise := ascend p hp n (loop upperCut) upperCorner_norm
private abbrev lowerRise := ascend p hp n (loop lowerCut) lowerCorner_norm
/-- Access from the marked low outer basepoint to the upper corner of the perimeter. -/
abbrev perimeterAccess := upperApproach.map (low p hp).continuous
private abbrev upperHigh := upperApproach.map (high p hp).continuous
private abbrev chordLow := chordCrossing.map (low p hp).continuous
private abbrev chordHigh := chordCrossing.map (high p hp).continuous
private abbrev returnLow := lowerReturn.map (low p hp).continuous
private abbrev returnHigh := lowerReturn.map (high p hp).continuous

/-- Travel down the low chord, up the lower corner, back along the high chord, and
down the upper corner. This loop is based on the upper corner of the low pants. -/
def perimeter : Path (low p hp (loop upperCut)) (low p hp (loop upperCut)) :=
  (((chordLow p hp).trans (lowerRise p hp n)).trans (chordHigh p hp).symm).trans
    (upperRise p hp n).symm

private theorem place_on_cuff (q : pantsProductBoundary) (hq : realCoordinate q = 1 / 2) :
    (place p hp n q).val ∈ range (cuff p hp n) := by
  have h : q ∈ range modelCuff := modelCuff_range ▸ hq
  obtain ⟨w, rfl⟩ := h
  exact ⟨w, rfl⟩

private theorem end_on_cuff (z : Pants) (hz : (z : ℂ).re = 1 / 2) (t : I) (ht : t = 0 ∨ t = 1) :
    (endPantsOnBoundary p hp t ht z).val ∈ range (cuff p hp n) := by
  rw [← place_end p hp n z t ht]
  exact place_on_cuff p hp n _ hz

private theorem upperCorner_re : (loop upperCut : ℂ).re = 1 / 2 := by
  simpa only [chordCrossing.source] using chordCrossing_re 0

private theorem lowerCorner_re : (loop lowerCut : ℂ).re = 1 / 2 := by
  simpa only [chordCrossing.target] using chordCrossing_re 1

/-- All four oriented sides of the actual perimeter lie on the single embedded separating
circle, before adding the access from the marked basepoint. -/
theorem perimeter_supported (t : I) : ((perimeter p hp n t).val) ∈ range (cuff p hp n) := by
  let s := {q : boundaryFaces p hp | q.val ∈ range (cuff p hp n)}
  have h₀ : range (chordLow p hp) ⊆ s := range_subset_iff.mpr fun t ↦
    end_on_cuff p hp n _ (chordCrossing_re t) 0 (Or.inl rfl)
  have h₁ : range (lowerRise p hp n) ⊆ s := range_subset_iff.mpr fun t ↦
    place_on_cuff p hp n _ lowerCorner_re
  have h₂ : range (chordHigh p hp) ⊆ s := range_subset_iff.mpr fun t ↦
    end_on_cuff p hp n _ (chordCrossing_re t) 1 (Or.inr rfl)
  have h₃ : range (upperRise p hp n) ⊆ s := range_subset_iff.mpr fun t ↦
    place_on_cuff p hp n _ upperCorner_re
  have hall : range (perimeter p hp n) ⊆ s := by
    simp only [perimeter, Path.trans_range, Path.symm_range, union_subset_iff]
    exact ⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩
  exact hall (mem_range_self t)

private theorem rectangle_transport {X : Type*} [TopologicalSpace X] {l h a b A B : X}
    (u : Path l a) (U : Path h A) (c : Path a b) (C : Path A B)
    (r : Path b l) (R : Path B h) (v : Path l h) (s : Path a A) (t : Path b B)
    (hu : (u.trans s).Homotopic (v.trans U)) (hr : (r.trans v).Homotopic (t.trans R)) :
    PathGroup.conjPath u (pathClass (((c.trans t).trans C.symm).trans s.symm)) =
      pathClass ((u.trans c).trans r) *
        PathGroup.conjPath v (pathClass ((U.trans C).trans R))⁻¹ := by
  have reverse : (Path.Homotopic.Quotient.mk U.symm).trans (Path.Homotopic.Quotient.mk v.symm) =
      (Path.Homotopic.Quotient.mk s.symm).trans (Path.Homotopic.Quotient.mk u.symm) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.trans_symm, ← Path.trans_symm, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_symm]
    exact congrArg Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.eq.mpr hu).symm
  have slide {y : X} (d : Path.Homotopic.Quotient B y) :
      (Path.Homotopic.Quotient.mk r).trans ((Path.Homotopic.Quotient.mk v).trans ((Path.Homotopic.Quotient.mk R.symm).trans d)) =
        (Path.Homotopic.Quotient.mk t).trans d := by
    rw [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.mpr hr, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk R) (Path.Homotopic.Quotient.mk R.symm) d,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  rw [← pathClass_symm, PathGroup.conjPath_pathClass, PathGroup.conjPath_pathClass, ← pathClass_trans]
  apply pathClass_eq
  apply Path.Homotopic.Quotient.eq.mp
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [reverse, slide]

private theorem end_pieces (t : I) (ht : t = 0 ∨ t = 1) :
    let f := endPantsOnBoundary p hp t ht
    pathClass (((upperApproach.map f.continuous).trans (chordCrossing.map f.continuous)).trans
      (lowerReturn.map f.continuous)) = PathGroup.map f _ innerMeridianOne := by
  dsimp only
  rw [← three_pieces_class, PathGroup.map_pathClass, Path.map_trans, Path.map_trans]

/-- Basing the four geometric edges by the upper meridian approach gives precisely the
return with winding `n`, in the fundamental group of the actual boundary faces. -/
theorem perimeter_class (n : ℤ) :
    PathGroup.conjPath (perimeterAccess p hp) (pathClass (perimeter p hp n)) =
      PathGroup.map (low p hp) _ innerMeridianOne *
        PathGroup.conjPath (outsidePathOnBoundary p hp n).symm
          (PathGroup.map (high p hp) _ innerMeridianOne)⁻¹ := by
  have he := rectangle_transport (perimeterAccess p hp) (upperHigh p hp) (chordLow p hp) (chordHigh p hp)
    (returnLow p hp) (returnHigh p hp) (ascend p hp n (outerCuff 1) central_norm)
    (upperRise p hp n) (lowerRise p hp n)
    (rim_square p hp n upperApproach central_norm upperCorner_norm upperApproach_norm)
    (rim_square p hp n lowerReturn lowerCorner_norm central_norm lowerReturn_norm)
  rw [ascend_central] at he
  exact he.trans (congrArg₂ (· * ·) (end_pieces p hp 0 (Or.inl rfl))
    (congrArg (fun g ↦ PathGroup.conjPath (outsidePathOnBoundary p hp n).symm g⁻¹)
      (end_pieces p hp 1 (Or.inr rfl))))

/-- With the preferred longitude winding, the based slit word is the canonical external
boundary return of X l.876–883. -/
theorem perimeter_preferred :
    PathGroup.conjPath (perimeterAccess p hp) (pathClass (perimeter p hp longitudeWinding)) =
      boundaryReturn p hp innerMeridianOne :=
  perimeter_class p hp longitudeWinding

/-- Inclusion of the based slit perimeter in the drilled satellite bar gives the commutator
with the inverse preferred longitude. -/
theorem perimeter_preferred_commutator :
    PathGroup.map (ContinuousMap.subtypeVal _) _
      (PathGroup.conjPath (perimeterAccess p hp) (pathClass (perimeter p hp longitudeWinding))) =
        ⁅endWord p hp 0 innerMeridianOne,
          (pathClass (peripheralLoop p hp (closingLoop longitudeWinding)))⁻¹⁆ := by
  rw [perimeter_preferred, boundaryReturn_preferred]

end SeparatingSlit
end ExoticS4.KnotBar.Satellite.MarkedSatellite
