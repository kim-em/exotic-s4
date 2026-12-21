import ExoticS4.Paper.Manifold.SatelliteBoundaryHandleFeet
import ExoticS4.Paper.Manifold.SatelliteBandBoundary
import ExoticS4.Paper.Manifold.SatelliteIntrinsicBoundary

/-! # The compact complement of the satellite boundary handle

X l.1445–1451, 3421–3425, 3532–3541. The middle of the actual band
block is relatively open in the bar, including along its four lateral
faces. Its complement is therefore compact. The two retained feet meet
the intrinsic bar boundary in exactly their four edges. These statements
do not supply the smooth exterior identification or a rounded attachment.
-/

open Set Topology CategoryTheory Limits
open scoped unitInterval Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk

/-- The middle normal slices in native pants coordinates. The positive real
coordinate selects the segment between the two holes, rather than the
opposite sides of their circles (X l.1445–1451). -/
def middlePants : Set (Pants × I) :=
  {q | (q.1 : ℂ).im ∈ Ioo (-(1 / 8) : ℝ) (1 / 8) ∧
    (q.1 : ℂ).re ∈ Ioo (0 : ℝ) 1}

private theorem isOpen_middlePants : IsOpen middlePants := by
  exact (isOpen_Ioo.preimage (Complex.continuous_im.comp
    (continuous_subtypeVal.comp continuous_fst))).inter
    (isOpen_Ioo.preimage (Complex.continuous_re.comp
      (continuous_subtypeVal.comp continuous_fst)))

private theorem lip_pos {y : ℝ} (hy : y ∈ Ioo (-(1 / 8) : ℝ) (1 / 8)) :
    0 < lip y := by
  apply Real.sqrt_pos.mpr
  nlinarith [mul_nonneg (show 0 ≤ y + 1 / 8 by linarith [hy.1])
    (show 0 ≤ 1 / 8 - y by linarith [hy.2])]

private theorem lip_sq_of_middle {y : ℝ} (hy : y ∈ Ioo (-(1 / 8) : ℝ) (1 / 8)) :
    lip y ^ 2 = 1 / 16 - y ^ 2 := by
  apply Real.sq_sqrt
  nlinarith [mul_nonneg (show 0 ≤ y + 1 / 8 by linarith [hy.1])
    (show 0 ≤ 1 / 8 - y by linarith [hy.2])]

private theorem gap_pos (y : ℝ) : 0 < 1 - 2 * lip y := by
  have h : lip y ≤ 1 / 4 :=
    (Real.sqrt_le_sqrt (sub_le_self (1 / 16) (sq_nonneg y))).trans (by norm_num)
  linarith

/-- The inverse band coordinates parametrize exactly the relatively open
middle region, with the full closed arc and height factors
(X l.1445–1451). -/
theorem pantsBlock_image_middle :
    pantsBlock '' {q | q.2.2.val ∈ Ioo (-(1 / 8) : ℝ) (1 / 8)} = middlePants := by
  apply Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨hq, ?_⟩
    change 0 < lip q.2.2 + q.1.val * (1 - 2 * lip q.2.2) ∧
      lip q.2.2 + q.1.val * (1 - 2 * lip q.2.2) < 1
    have hpos := lip_pos hq
    have hlo := mul_nonneg q.1.property.1 (gap_pos q.2.2).le
    have hhi := mul_le_mul_of_nonneg_right q.1.property.2 (gap_pos q.2.2).le
    constructor <;> linarith
  · rintro ⟨z, t⟩ ⟨hy, hx⟩
    let y : Normal := ⟨(z : ℂ).im, hy.1.le, hy.2.le⟩
    have hs := lip_sq_of_middle hy
    have hl := (lip_pos hy).le
    have hn₀ := z.property.1
    have hn₁ := z.property.2.1
    have hsq₀ := Complex.sq_norm_sub_sq_re (z : ℂ)
    have hsq₁ := Complex.sq_norm_sub_sq_re ((z : ℂ) - 1)
    have hz₀ := norm_nonneg (z : ℂ)
    have hz₁ := norm_nonneg ((z : ℂ) - 1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      sub_zero] at hsq₁
    have hleft : lip (z : ℂ).im ≤ (z : ℂ).re := by
      apply (sq_le_sq₀ hl hx.1.le).mp
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hn₀ 2]
    have hright : (z : ℂ).re ≤ 1 - lip (z : ℂ).im := by
      have h : lip (z : ℂ).im ≤ 1 - (z : ℂ).re := by
        apply (sq_le_sq₀ hl (by linarith [hx.2])).mp
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hn₁ 2]
      linarith
    let u : I := ⟨((z : ℂ).re - lip (z : ℂ).im) / (1 - 2 * lip (z : ℂ).im),
      div_nonneg (sub_nonneg.mpr hleft) (gap_pos _).le,
      (div_le_one (gap_pos _)).mpr (by linarith)⟩
    refine ⟨(u, t, y), hy, ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      exact arc_coordinates z
    · rfl

variable (p : ℕ) (hp : Odd p)

/-- The actual removed middle of the band is the image of the native open
region between the two holes (X l.1445–1451). -/
theorem thickening_image_middle :
    thickening p hp '' {q | q.2.2.val ∈ Ioo (-(1 / 8) : ℝ) (1 / 8)} =
      fromPants p hp '' middlePants := by
  rw [← pantsBlock_image_middle, image_image]
  rfl

/-- The removed middle is relatively open in the compact bar, even on its
four lateral boundary faces (X l.1445–1451). -/
theorem isOpen_thickening_middle :
    IsOpen (thickening p hp '' {q | q.2.2.val ∈ Ioo (-(1 / 8) : ℝ) (1 / 8)}) := by
  rw [thickening_image_middle]
  apply TauCeti.TopCat.isOpen_image_of_isPushout (IsPushout.of_hasPushout
    (TopCat.ofHom pantsAnnulus) (TopCat.ofHom (meridionalAnnulus p hp))).flip
  · exact isOpen_middlePants
  · rintro q hq ⟨w, hw⟩
    have hq' : q ∈ pantsBlock '' {q | q.2.2.val ∈ Ioo (-(1 / 8) : ℝ) (1 / 8)} :=
      pantsBlock_image_middle.symm ▸ hq
    obtain ⟨x, hx, he⟩ := hq'
    apply disjoint_range_iff.mp (thickening_disjoint_exterior p hp)
      x (meridionalAnnulus p hp w)
    exact (congrArg (fromPants p hp) (he.trans hw.symm)).trans
      ((bar_identify_iff p hp _ _).mpr ⟨w, rfl, rfl⟩)

/-- Cutting the middle of the boundary handle leaves a closed subset of
the actual compact bar (X l.1445–1451). -/
theorem isClosed_cutComplement : IsClosed (cutComplement p hp) :=
  (isOpen_thickening_middle p hp).isClosed_compl

/-- The actual cut complement is compact, before any smooth exterior
identification or rounding is constructed (X l.1445–1451). -/
theorem isCompact_cutComplement : IsCompact (cutComplement p hp) :=
  (isClosed_cutComplement p hp).isCompact

/-- The part of the pants product retained by the cut is exactly the
complement of the middle region (X l.1445–1451). -/
theorem fromPants_preimage_cutComplement :
    fromPants p hp ⁻¹' cutComplement p hp = middlePantsᶜ := by
  ext q
  change (fromPants p hp q ∉ thickening p hp ''
    {q | q.2.2.val ∈ Ioo (-(1 / 8) : ℝ) (1 / 8)}) ↔ q ∉ middlePants
  rw [thickening_image_middle]
  exact not_congr (fromPants_closed p hp).injective.mem_set_image

/-- The actual complement consists of the unchanged exterior and the
retained part of the pants product. This specifies the enlargement that
must subsequently be compared smoothly with the exterior
(X l.1445–1451, 3532–3541). -/
theorem cutComplement_eq_exterior_union_pants :
    cutComplement p hp = range (fromExterior p hp) ∪ fromPants p hp '' middlePantsᶜ := by
  apply Subset.antisymm
  · intro x hx
    have hc := TauCeti.TopCat.range_union_range_of_isPushout
      (IsPushout.of_hasPushout (TopCat.ofHom pantsAnnulus)
        (TopCat.ofHom (meridionalAnnulus p hp)))
    have hx' : x ∈ range (fromPants p hp) ∪ range (fromExterior p hp) := hc.symm ▸ mem_univ x
    rcases hx' with ⟨q, rfl⟩ | hx'
    · exact Or.inr ⟨q, (Set.ext_iff.mp (fromPants_preimage_cutComplement p hp) q).mp hx, rfl⟩
    · exact Or.inl hx'
  · rintro x (hx | ⟨q, hq, rfl⟩)
    · exact exterior_subset_cutComplement p hp hx
    · exact (Set.ext_iff.mp (fromPants_preimage_cutComplement p hp) q).mpr hq

/-- Precisely the four edges of each retained foot lie on the intrinsic
boundary of the smooth compact bar (X l.1445–1451). -/
theorem foot_mem_boundary_iff (i : Fin 2) (u t : I) :
    foot p hp i (u, t) ∈ (𝓡∂ 3).boundary (Bar p hp) ↔
      t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1 := by
  rw [BarAtlas.boundary_eq_boundarySurface]
  exact thickening_mem_boundarySurface_iff p hp u t (footLevel i)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk
