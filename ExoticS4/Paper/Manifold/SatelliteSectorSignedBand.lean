import ExoticS4.Paper.Manifold.SatelliteSectorSlitLimit

/-!
# The angular change of bank along the physical external slit

Reflection of the logarithmic angle pairs approach rays on the two cut pants.
On the common limiting chord, their meridian directions have opposite real
parts and equal imaginary parts in the native pants coordinates
(X l.652–656, 864–883).
-/

open Filter Metric Set Topology
open scoped unitInterval ComplexConjugate

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding

private def flip (v : SectorRim) : SectorRim :=
  ⟨(-v.val.1,v.val.2),mem_sphere_zero_iff_norm.mpr (by
    simp only [Prod.norm_def, norm_neg]
    exact mem_sphere_zero_iff_norm.mp v.property)⟩

/-- Reflect the logarithmic angle and retain the axial coordinate on the full square perimeter. -/
def reflectSector : SectorRim ≃ₜ SectorRim where
  toFun := flip
  invFun := flip
  left_inv _ := Subtype.ext (Prod.ext (neg_neg _) rfl)
  right_inv _ := Subtype.ext (Prod.ext (neg_neg _) rfl)
  continuous_toFun := ((continuous_fst.comp continuous_subtypeVal).neg.prodMk
    (continuous_snd.comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtypeVal).neg.prodMk
    (continuous_snd.comp continuous_subtypeVal)).subtype_mk _

private theorem slit_model (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) (v : SectorRim) :
    let q := logarithmicCylinder b v.val
    ((placementHomeomorph p hp n).symm (sectorSlit p hp n b v)).val =
      ((halfAnnulus b (q.1,1)).val,(openRimParam q.2).val.2) := by
  dsimp only
  change ((placementHomeomorph p hp n).symm ((placementHomeomorph p hp n) _)).val = _
  rw [Homeomorph.symm_apply_apply]
  change ((halfAnnulus b ((logarithmicCylinder b ((1:ℝ) • v.val)).1,
    (openRimParam (logarithmicCylinder b ((1:ℝ) • v.val)).2).val.1)).val,
    (openRimParam (logarithmicCylinder b ((1:ℝ) • v.val)).2).val.2) = _
  rw [one_smul, (openRimParam_outer _).mpr (logarithmicCylinder_square b (x:=v.val) (by simp)).2]

private theorem common_chord (w : Circle) (hw : 1/4 ≤ (w:ℂ).re) :
    (halfAnnulus true (-w⁻¹,1)).val = (halfAnnulus false (w,1)).val := by
  let a := outerRadius false w
  let b := outerRadius true (-w⁻¹)
  have hc : ((-w⁻¹ : Circle):ℂ) = -conj (w:ℂ) := by rw [Circle.coe_neg, Circle.coe_inv_eq_conj]
  have h₀ := (halfAnnulus_on_chord false w).mpr (show 1/4 ≤ facing false w from hw)
  have h₁ := (halfAnnulus_on_chord true (-w⁻¹)).mpr (by simpa [facing,hc] using hw)
  rw [halfAnnulus_outer] at h₀ h₁
  change (0+(a:ℂ)*(w:ℂ)).re = 1/2 at h₀
  change (1+(b:ℂ)*((-w⁻¹:Circle):ℂ)).re = 1/2 at h₁
  simp [hc] at h₀ h₁
  have he : a = b := mul_right_cancel₀ (by linarith : (w:ℂ).re ≠ 0) (by linarith)
  apply Subtype.ext
  rw [halfAnnulus_outer, halfAnnulus_outer]
  change 1+(b:ℂ)*((-w⁻¹:Circle):ℂ) = 0+(a:ℂ)*(w:ℂ)
  rw [hc, ← he]
  apply Complex.ext <;> simp
  linarith

/-- The two physical limiting parametrizations agree pointwise after reflecting angle. -/
theorem sectorSlit_reflect (p : ℕ) (hp : Odd p) (n : ℤ) (v : SectorRim) :
    sectorSlit p hp n true (reflectSector v) = sectorSlit p hp n false v := by
  apply (placementHomeomorph p hp n).symm.injective
  apply Subtype.ext
  rw [slit_model, slit_model]
  apply Prod.ext
  · rw [logarithmicCylinder_angle, logarithmicCylinder_angle]
    change (halfAnnulus true (-Circle.exp (aperture*(-v.val.1)),1)).val =
      (halfAnnulus false (Circle.exp (aperture*v.val.1),1)).val
    rw [mul_neg, Circle.exp_neg]
    apply common_chord
    have hh := (logarithmicCylinder_square false (x:=v.val) (by simp)).1
    rwa [logarithmicCylinder_angle] at hh
  · have hh : (logarithmicCylinder true (reflectSector v).val).2 = (logarithmicCylinder false v.val).2 := by
      apply Subtype.ext
      rw [logarithmicCylinder_height, logarithmicCylinder_height]
      rfl
    rw [hh]

/-- Signed logarithmic depths in the two physical closed bands. -/
abbrev SignedSectorDepth := Icc (-(1:ℝ)/5) (1/5)

private def radius (t : SignedSectorDepth) : SectorDepth :=
  ⟨1+|t.val|,by linarith [abs_nonneg t.val],by
    have h : |t.val| ≤ 1/5 := abs_le.mpr ⟨by linarith [t.property.1],t.property.2⟩
    linarith⟩

private theorem radius_cont : Continuous radius :=
  (continuous_const.add continuous_subtypeVal.abs).subtype_mk _

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- Glue the actual closed banks in their common angular parametrization across signed zero. -/
def signedSectorBand : C(SectorRim × SignedSectorDepth,boundaryFaces p hp) where
  toFun q := if q.2.val ≤ 0 then closedSectorBand p hp n false (q.1,radius q.2)
    else closedSectorBand p hp n true (reflectSector q.1,radius q.2)
  continuous_toFun := by
    apply Continuous.if_le
      ((closedSectorBand p hp n false).continuous.comp (continuous_fst.prodMk (radius_cont.comp continuous_snd)))
      ((closedSectorBand p hp n true).continuous.comp ((reflectSector.continuous.comp continuous_fst).prodMk (radius_cont.comp continuous_snd)))
      (continuous_subtypeVal.comp continuous_snd) continuous_const
    rintro ⟨v,t⟩ ht
    have hr : radius t = ⟨1,by norm_num,by norm_num⟩ := Subtype.ext (by change 1+|t.val|=1; simp [show t.val=0 from ht])
    change closedSectorBand p hp n false (v,radius t) = closedSectorBand p hp n true (reflectSector v,radius t)
    rw [hr]
    exact (sectorSlit_reflect p hp n v).symm

private def horizontal (q : boundaryFaces p hp) : ℝ := realCoordinate ((placementHomeomorph p hp n).symm q)

/-- Every nonzero signed depth belongs to its actual cut-pants side and has the
displayed reflected native argument on the positive bank. -/
theorem signedSectorBand_parallel (v : SectorRim) (t : SignedSectorDepth) (ht : t.val ≠ 0) :
    ∃ r : Ioc (1:ℝ) (6/5), r.val = 1+|t.val| ∧ signedSectorBand p hp n (v,t) =
      if t.val ≤ 0 then (sectorParallelPoint p hp n false v r).val
      else (sectorParallelPoint p hp n true (reflectSector v) r).val := by
  have hr : 1 < (radius t).val := by change 1 < 1+|t.val|; linarith [abs_pos.mpr ht]
  let r : Ioc (1:ℝ) (6/5) := ⟨(radius t).val,hr,(radius t).property.2⟩
  refine ⟨r,rfl,?_⟩
  change (if t.val ≤ 0 then _ else _) = _
  split_ifs
  · exact closedSectorBand_parallel p hp n false v r
  · exact closedSectorBand_parallel p hp n true _ r

private theorem right_positive (v : SectorRim) (t : SignedSectorDepth) (ht : 0 < t.val) :
    1/2 < horizontal p hp n (closedSectorBand p hp n true (reflectSector v,radius t)) := by
  have hr : 1 < (radius t).val := by change 1 < 1+|t.val|; rw [abs_of_pos ht]; linarith
  let r : Ioc (1:ℝ) (6/5) := ⟨(radius t).val,hr,(radius t).property.2⟩
  rw [show closedSectorBand p hp n true (reflectSector v,radius t) =
    (sectorParallelPoint p hp n true (reflectSector v) r).val from closedSectorBand_parallel p hp n true _ r]
  exact (sectorParallelPoint p hp n true (reflectSector v) r).property.1

private theorem left_nonpos (v : SectorRim) (t : SignedSectorDepth) (ht : t.val ≤ 0) :
    horizontal p hp n (closedSectorBand p hp n false (v,radius t)) ≤ 1/2 := by
  obtain hh|hh := ht.eq_or_lt
  · have hr : radius t = ⟨1,by norm_num,by norm_num⟩ := Subtype.ext (by change 1+|t.val|=1; simp [hh])
    rw [hr]
    exact (sectorSlit_on_chord p hp n false v).le
  · have hr : 1 < (radius t).val := by change 1 < 1+|t.val|; rw [abs_of_neg hh]; linarith
    let r : Ioc (1:ℝ) (6/5) := ⟨(radius t).val,hr,(radius t).property.2⟩
    rw [show closedSectorBand p hp n false (v,radius t) = (sectorParallelPoint p hp n false v r).val from
      closedSectorBand_parallel p hp n false _ r]
    exact le_of_lt (show horizontal p hp n (sectorParallelPoint p hp n false v r).val < 1/2 from
      (sectorParallelPoint p hp n false v r).property.1)

/-- The two entire physical closed banks give one embedded signed annulus. -/
theorem signedSectorBand_embedding : IsClosedEmbedding (signedSectorBand p hp n) := by
  apply (signedSectorBand p hp n).continuous.isClosedEmbedding
  rintro ⟨v,t⟩ ⟨w,u⟩ he
  change (if t.val ≤ 0 then _ else _) = (if u.val ≤ 0 then _ else _) at he
  split_ifs at he with ht hu hu
  · have h := (closedSectorBand_embedding p hp n false).injective he
    have h' := congrArg (fun q : SectorRim × SectorDepth ↦ q.2.val) h
    change 1+|t.val| = 1+|u.val| at h'
    rw [abs_of_nonpos ht, abs_of_nonpos hu] at h'
    exact Prod.ext (congrArg (fun q : SectorRim × SectorDepth ↦ q.1) h) (Subtype.ext (by linarith))
  · have h := left_nonpos p hp n v t ht
    rw [he] at h
    exact (not_lt_of_ge h (right_positive p hp n w u (lt_of_not_ge hu))).elim
  · have h := left_nonpos p hp n w u hu
    rw [← he] at h
    exact (not_lt_of_ge h (right_positive p hp n v t (lt_of_not_ge ht))).elim
  · have h := (closedSectorBand_embedding p hp n true).injective he
    have h' := congrArg (fun q : SectorRim × SectorDepth ↦ q.2.val) h
    change 1+|t.val| = 1+|u.val| at h'
    rw [abs_of_pos (lt_of_not_ge ht), abs_of_pos (lt_of_not_ge hu)] at h'
    exact Prod.ext (reflectSector.injective (congrArg (fun q : SectorRim × SectorDepth ↦ q.1) h))
      (Subtype.ext (by linarith))

/-- The signed center circle retains the full geometric external cuff. -/
theorem signedSectorBand_zero (v : SectorRim) : signedSectorBand p hp n (v,⟨0,by norm_num,by norm_num⟩) =
    sectorSlit p hp n false v := by
  change (if (0:ℝ) ≤ 0 then _ else _) = _
  rw [ite_eq_left le_rfl]
  apply congrArg (closedSectorBand p hp n false)
  exact Prod.ext rfl (Subtype.ext (by change 1+|(0:ℝ)|=1; simp))

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
