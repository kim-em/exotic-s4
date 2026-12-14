import ExoticS4.Paper.Manifold.SatelliteBoundaryHandleSmooth
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-! # A compact round tube in the satellite boundary handle

Use only the interior band coordinates: the closed round cross-section misses
every edge and corner of the original rectangular feet (X l.1445–1451).
The ambient partial diffeomorphism extends beyond both round feet and the
whole closed co-core thickening. This is the local tube, not its extension to
the exterior Heegaard surface or a complete disk system for a splitting.
-/

open Set Topology TopologicalSpace Manifold TauCeti
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk

private abbrev threeModel := 𝓘(ℝ, ℝ × ℝ × ℝ)
private abbrev tubeModel := 𝓘(ℝ, ℂ × ℝ)

private instance : Nonempty interiorDomain := ⟨⟨(1 / 2, 1 / 2, 0), by
  norm_num [interiorDomain]⟩⟩

private def coordinateDiffeomorph :
    (ℂ × ℝ) ≃ₘ⟮tubeModel, threeModel⟯ (ℝ × ℝ × ℝ) where
  toFun q := (1 / 2 + q.1.re / 8, 1 / 2 + q.1.im / 8, q.2 / 8)
  invFun q := (⟨8 * (q.1 - 1 / 2), 8 * (q.2.1 - 1 / 2)⟩, 8 * q.2.2)
  left_inv q := Prod.ext (Complex.ext (by ring) (by ring)) (by ring)
  right_inv q := Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  contMDiff_toFun :=
    ((contDiff_const.add ((Complex.reCLM.contDiff.comp contDiff_fst).div_const 8)).prodMk
      ((contDiff_const.add ((Complex.imCLM.contDiff.comp contDiff_fst).div_const 8)).prodMk
        (contDiff_snd.div_const 8))).contMDiff
  contMDiff_invFun :=
    ((Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk
        (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).sub contDiff_const)))).prodMk
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).contMDiff

private def interiorDomainDiffeomorph :
    PartialDiffeomorph threeModel threeModel interiorDomain (ℝ × ℝ × ℝ) ∞ :=
  (show IsLocalDiffeomorphOn threeModel threeModel ∞
    (Subtype.val : interiorDomain → ℝ × ℝ × ℝ) univ from
      fun x ↦ isLocalDiffeomorph_subtype_val x.val).partialDiffeomorphOfInjOn
        isOpen_univ (Subtype.val_injective.injOn)

private def interiorBandDiffeomorph (p : ℕ) (hp : Odd p) :
    PartialDiffeomorph threeModel (𝓡∂ 3) interiorDomain (Bar p hp) ∞ :=
  (show IsLocalDiffeomorphOn threeModel (𝓡∂ 3) ∞
    (interiorParam p hp) univ from fun x ↦ interiorParam_local p hp x.val)
      |>.partialDiffeomorphOfInjOn isOpen_univ
        (interiorParam_openEmbedding p hp).injective.injOn

private theorem interiorDomainDiffeomorph_target :
    interiorDomainDiffeomorph.target = (interiorDomain : Set (ℝ × ℝ × ℝ)) := by
  change (Subtype.val : interiorDomain → ℝ × ℝ × ℝ) '' univ = _
  simp

/-- Ambient coordinates extending the entire closed round tube in the
actual satellite bar, smooth in both directions (X l.1445–1451). -/
def roundTubeDiffeomorph (p : ℕ) (hp : Odd p) :
    PartialDiffeomorph tubeModel (𝓡∂ 3) (ℂ × ℝ) (Bar p hp) ∞ :=
  coordinateDiffeomorph.toPartialDiffeomorph.trans
    (interiorDomainDiffeomorph.symm.trans (interiorBandDiffeomorph p hp))

/-- The exact open domain of the smooth tube coordinates (X l.1445–1451).
It extends beyond the closed normal interval and the round cross-section. -/
theorem roundTubeDiffeomorph_source (p : ℕ) (hp : Odd p) :
    (roundTubeDiffeomorph p hp).source =
      {q | (1 / 2 + q.1.re / 8) ∈ Ioo (0 : ℝ) 1 ∧
        (1 / 2 + q.1.im / 8) ∈ Ioo (0 : ℝ) 1 ∧
        q.2 / 8 ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)} := by
  rw [roundTubeDiffeomorph, PartialDiffeomorph.trans_source,
    PartialDiffeomorph.trans_source]
  change univ ∩ coordinateDiffeomorph ⁻¹' (interiorDomainDiffeomorph.target ∩ univ) = _
  simp [interiorDomainDiffeomorph_target, coordinateDiffeomorph, interiorDomain]
  rfl

private theorem closedTube_coordinates_mem (q : ℂ × ℝ)
    (hq : q ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    (1 / 2 + q.1.re / 8, 1 / 2 + q.1.im / 8, q.2 / 8) ∈ interiorDomain := by
  have hn : ‖q.1‖ ≤ 1 := by simpa using hq.1
  have hr := abs_le.mp ((Complex.abs_re_le_norm q.1).trans hn)
  have hi := abs_le.mp ((Complex.abs_im_le_norm q.1).trans hn)
  exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩,
    ⟨by linarith [hi.1], by linarith [hi.2]⟩,
    ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩

/-- The whole closed round tube lies inside those ambient smooth
coordinates, including both feet (X l.1445–1451). -/
theorem roundTubeDiffeomorph_source_contains (p : ℕ) (hp : Odd p) :
    Metric.closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆
      (roundTubeDiffeomorph p hp).source := by
  rw [roundTubeDiffeomorph_source]
  exact closedTube_coordinates_mem

/-- Evaluation in the original band coordinates, pointwise in the actual
bar, wherever the tube is defined (X l.1445–1451). -/
theorem roundTubeDiffeomorph_apply (p : ℕ) (hp : Odd p) (q : ℂ × ℝ)
    (hq : (1 / 2 + q.1.re / 8, 1 / 2 + q.1.im / 8, q.2 / 8) ∈ interiorDomain) :
    roundTubeDiffeomorph p hp q =
      interiorParam p hp ⟨(1 / 2 + q.1.re / 8, 1 / 2 + q.1.im / 8, q.2 / 8), hq⟩ := by
  simp only [roundTubeDiffeomorph, PartialDiffeomorph.coe_trans,
    Function.comp_apply, Diffeomorph.toPartialDiffeomorph]
  change interiorParam p hp (interiorDomainDiffeomorph.symm (coordinateDiffeomorph q)) = _
  apply congrArg (interiorParam p hp)
  exact interiorDomainDiffeomorph.left_inv
    (x := (⟨coordinateDiffeomorph q, hq⟩ : interiorDomain)) (mem_univ _)

private abbrev RoundDisk := Metric.closedBall (0 : ℂ) 1
private abbrev TubeInterval := Icc (-1 : ℝ) 1

/-- Compact round coordinates on each original rectangular foot. The
image stays strictly inside all four original edges (X l.1445–1451). -/
def roundCrossSection (z : RoundDisk) : I × I :=
  let h := closedTube_coordinates_mem (z.val, 0) ⟨z.property, by norm_num⟩
  (⟨1 / 2 + z.val.re / 8, h.1.1.le, h.1.2.le⟩,
    ⟨1 / 2 + z.val.im / 8, h.2.1.1.le, h.2.1.2.le⟩)

/-- The round cross-section is a closed embedded disk in the original
square (X l.1445–1451). -/
theorem roundCrossSection_closed : IsClosedEmbedding roundCrossSection :=
  (((continuous_const.add
        ((Complex.reCLM.continuous.comp
          (continuous_subtypeVal : Continuous (Subtype.val : RoundDisk → ℂ))).div_const 8))
        |>.subtype_mk (fun z ↦ (roundCrossSection z).1.property)).prodMk
    ((continuous_const.add
        ((Complex.imCLM.continuous.comp continuous_subtypeVal).div_const 8)).subtype_mk
        (fun z ↦ (roundCrossSection z).2.property))).isClosedEmbedding
      fun z w h ↦ Subtype.ext (Complex.ext
        (by linarith [show 1 / 2 + z.val.re / 8 = 1 / 2 + w.val.re / 8 from
          congrArg (fun q : I × I ↦ q.1.val) h])
        (by linarith [show 1 / 2 + z.val.im / 8 = 1 / 2 + w.val.im / 8 from
          congrArg (fun q : I × I ↦ q.2.val) h]))

/-- Both square coordinates of every point of the round disk are
strictly between zero and one (X l.1445–1451). -/
theorem roundCrossSection_strict (z : RoundDisk) :
    (roundCrossSection z).1.val ∈ Ioo (0 : ℝ) 1 ∧
      (roundCrossSection z).2.val ∈ Ioo (0 : ℝ) 1 :=
  ⟨(closedTube_coordinates_mem (z.val, 0) ⟨z.property, by norm_num⟩).1,
    (closedTube_coordinates_mem (z.val, 0) ⟨z.property, by norm_num⟩).2.1⟩

private def roundNormal (t : TubeInterval) : Normal :=
  ⟨t.val / 8, by linarith [t.property.1], by linarith [t.property.2]⟩

/-- The actual compact round tube in the original satellite bar. The
ambient partial diffeomorphism provides smooth extensions through all
of its boundary points (X l.1445–1451). -/
def roundTubeBlock (p : ℕ) (hp : Odd p) : C(RoundDisk × TubeInterval, Bar p hp) where
  toFun q := roundTubeDiffeomorph p hp (q.1.val, q.2.val)
  continuous_toFun := (roundTubeDiffeomorph p hp).contMDiffOn.continuousOn.comp_continuous
    (by fun_prop) (fun q ↦ roundTubeDiffeomorph_source_contains p hp
      ⟨q.1.property, q.2.property⟩)

/-- The compact tube is a subblock of the original boundary handle,
with its normal parameter and both tangential coordinates specified
pointwise (X l.1445–1451). -/
theorem roundTubeBlock_eq_thickening (p : ℕ) (hp : Odd p) (q : RoundDisk × TubeInterval) :
    roundTubeBlock p hp q =
      thickening p hp ((roundCrossSection q.1).1, (roundCrossSection q.1).2,
        roundNormal q.2) := by
  change roundTubeDiffeomorph p hp (q.1.val, q.2.val) = _
  rw [roundTubeDiffeomorph_apply p hp (q.1.val, q.2.val)
    (closedTube_coordinates_mem _ ⟨q.1.property, q.2.property⟩)]
  rfl

/-- The entire compact tube is embedded, not just each individual
cross-section (X l.1445–1451). -/
theorem roundTubeBlock_closed (p : ℕ) (hp : Odd p) :
    IsClosedEmbedding (roundTubeBlock p hp) := by
  apply (roundTubeBlock p hp).continuous.isClosedEmbedding
  intro a b h
  have he : (a.1.val, a.2.val) = (b.1.val, b.2.val) := (roundTubeDiffeomorph p hp).injOn
    (roundTubeDiffeomorph_source_contains p hp ⟨a.1.property, a.2.property⟩)
    (roundTubeDiffeomorph_source_contains p hp ⟨b.1.property, b.2.property⟩) h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

/-- The round tube misses the intrinsic boundary of the original bar,
including at the edges of both round feet (X l.1445–1451). -/
theorem roundTubeBlock_mem_interior (p : ℕ) (hp : Odd p) (q : RoundDisk × TubeInterval) :
    roundTubeBlock p hp q ∈ (𝓡∂ 3).interior (Bar p hp) := by
  have hl : IsLocalDiffeomorphAt tubeModel (𝓡∂ 3) ∞
      (roundTubeDiffeomorph p hp) (q.1.val, q.2.val) :=
    ⟨roundTubeDiffeomorph p hp,
      roundTubeDiffeomorph_source_contains p hp ⟨q.1.property, q.2.property⟩,
      fun _ _ ↦ rfl⟩
  exact (hl.isInteriorPoint_iff (by simp)).mp BoundarylessManifold.isInteriorPoint

private def tubeEnd (i : Fin 2) : TubeInterval :=
  ⟨if i = 0 then -1 else 1, by split <;> norm_num⟩

private theorem roundNormal_tubeEnd (i : Fin 2) : roundNormal (tubeEnd i) = footLevel i := by
  apply Subtype.ext
  simp [roundNormal, tubeEnd, footLevel, ite_div]
  norm_num

/-- A complete compact round subdisk of an original rectangular foot,
with smooth ambient product coordinates beyond its boundary
(X l.1445–1451). It is not the whole original proper foot. -/
def roundTubeFoot (p : ℕ) (hp : Odd p) (i : Fin 2) : C(RoundDisk, Bar p hp) :=
  (roundTubeBlock p hp).comp ⟨fun z ↦ (z, tubeEnd i), continuous_id.prodMk continuous_const⟩

/-- Both round feet agree pointwise with subdisks of the actual retained
feet, rather than with disks in an abstract handle (X l.1445–1451). -/
theorem roundTubeFoot_eq_foot (p : ℕ) (hp : Odd p) (i : Fin 2) (z : RoundDisk) :
    roundTubeFoot p hp i z = foot p hp i (roundCrossSection z) := by
  exact (roundTubeBlock_eq_thickening p hp (z, tubeEnd i)).trans
    (congrArg (fun y ↦ thickening p hp ((roundCrossSection z).1,
      (roundCrossSection z).2, y)) (roundNormal_tubeEnd i))

/-- The round tube feet are contained in the corresponding original
topological feet (X l.1445–1451). -/
theorem roundTubeFoot_subset_foot (p : ℕ) (hp : Odd p) (i : Fin 2) :
    range (roundTubeFoot p hp i) ⊆ range (foot p hp i) :=
  fun _ ⟨z, hz⟩ ↦ ⟨roundCrossSection z, (roundTubeFoot_eq_foot p hp i z).symm.trans hz⟩

/-- The complete round feet are disjoint in the original satellite bar
(X l.1445–1451). -/
theorem roundTubeFeet_disjoint (p : ℕ) (hp : Odd p) :
    Pairwise fun i j ↦ Disjoint (range (roundTubeFoot p hp i))
      (range (roundTubeFoot p hp j)) :=
  fun i j hij ↦ (feet_disjoint p hp hij).mono
    (roundTubeFoot_subset_foot p hp i) (roundTubeFoot_subset_foot p hp j)

/-- Each compact round foot is closed and embedded (X l.1445–1451). -/
theorem roundTubeFoot_closed (p : ℕ) (hp : Odd p) (i : Fin 2) :
    IsClosedEmbedding (roundTubeFoot p hp i) := by
  exact (roundTubeFoot p hp i).continuous.isClosedEmbedding fun _ _ h ↦
    congrArg Prod.fst ((roundTubeBlock_closed p hp).injective h)

/-- Both compact round feet survive in the actual cut complement
(X l.1445–1451). -/
theorem roundTubeFoot_mem_cutComplement (p : ℕ) (hp : Odd p) (i : Fin 2) (z : RoundDisk) :
    roundTubeFoot p hp i z ∈ cutComplement p hp :=
  roundTubeFoot_eq_foot p hp i z ▸ foot_mem_cutComplement p hp i (roundCrossSection z)

/-- The compact round middle disk of the actual tube, with its ambient
smooth thickening already supplied by `roundTubeDiffeomorph`
(X l.1445–1451). -/
def roundTubeCoCore (p : ℕ) (hp : Odd p) : C(RoundDisk, Bar p hp) :=
  (roundTubeBlock p hp).comp
    ⟨fun z ↦ (z, ⟨0, by norm_num⟩), continuous_id.prodMk continuous_const⟩

/-- The new round middle disk agrees pointwise with a subdisk of the
original rectangular band co-core (X l.1445–1451). -/
theorem roundTubeCoCore_eq_coCore (p : ℕ) (hp : Odd p) (z : RoundDisk) :
    roundTubeCoCore p hp z = coCore p hp (roundCrossSection z) := by
  change roundTubeBlock p hp (z, ⟨0, by norm_num⟩) = _
  rw [roundTubeBlock_eq_thickening]
  simp [roundNormal, coCore]

/-- The round co-core is a subdisk of the original band co-core
(X l.1445–1451). -/
theorem roundTubeCoCore_subset_coCore (p : ℕ) (hp : Odd p) :
    range (roundTubeCoCore p hp) ⊆ range (coCore p hp) :=
  fun _ ⟨z, hz⟩ ↦ ⟨roundCrossSection z,
    (roundTubeCoCore_eq_coCore p hp z).symm.trans hz⟩

/-- The entire compact round co-core is closed and embedded
(X l.1445–1451). -/
theorem roundTubeCoCore_closed (p : ℕ) (hp : Odd p) :
    IsClosedEmbedding (roundTubeCoCore p hp) := by
  exact (roundTubeCoCore p hp).continuous.isClosedEmbedding fun _ _ h ↦
    congrArg Prod.fst ((roundTubeBlock_closed p hp).injective h)

/-- The round co-core stays in the removed handle, away from the
compact cut complement (X l.1445–1451). -/
theorem roundTubeCoCore_disjoint_cutComplement (p : ℕ) (hp : Odd p) :
    Disjoint (range (roundTubeCoCore p hp)) (cutComplement p hp) :=
  (coCore_disjoint_cutComplement p hp).mono_left
    (roundTubeCoCore_subset_coCore p hp)

/-- The compact tube meets the actual cut complement only at its two
round feet, including their boundary circles (X l.1445–1451). -/
theorem roundTubeBlock_mem_cutComplement_iff (p : ℕ) (hp : Odd p)
    (q : RoundDisk × TubeInterval) :
    roundTubeBlock p hp q ∈ cutComplement p hp ↔ q.2.val = -1 ∨ q.2.val = 1 := by
  rw [roundTubeBlock_eq_thickening]
  change ¬thickening p hp _ ∈ thickening p hp ''
    {r | r.2.2.val ∈ Ioo (-(1 / 8) : ℝ) (1 / 8)} ↔ _
  rw [(thickening_closed p hp).injective.mem_set_image]
  change ¬ (-(1 / 8) < q.2.val / 8 ∧ q.2.val / 8 < 1 / 8) ↔ _
  exact ⟨fun hn ↦ (not_and_or.mp hn).elim
    (fun h ↦ Or.inl (le_antisymm (by linarith [not_lt.mp h]) q.2.property.1))
    (fun h ↦ Or.inr (le_antisymm q.2.property.2 (by linarith [not_lt.mp h]))),
    fun h ↦ h.elim (fun he ↦ by norm_num [he]) (fun he ↦ by norm_num [he])⟩

/-- The exact two-disk intersection of the compact round tube with the
retained complement. The outer rectangular foot edges are not used
(X l.1445–1451). -/
theorem roundTubeBlock_inter_cutComplement (p : ℕ) (hp : Odd p) :
    range (roundTubeBlock p hp) ∩ cutComplement p hp =
      ⋃ i : Fin 2, range (roundTubeFoot p hp i) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨q, rfl⟩, hq⟩
    have he : ∃ i : Fin 2, q.2 = tubeEnd i :=
      ((roundTubeBlock_mem_cutComplement_iff p hp q).mp hq).elim
        (fun h ↦ ⟨0, Subtype.ext (by simpa [tubeEnd] using h)⟩)
        (fun h ↦ ⟨1, Subtype.ext (by simpa [tubeEnd] using h)⟩)
    obtain ⟨i, hi⟩ := he
    exact mem_iUnion.mpr ⟨i, q.1, congrArg (roundTubeBlock p hp)
      (show (q.1, tubeEnd i) = q from Prod.ext rfl hi.symm)⟩
  · rintro _ hx
    obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hx
    exact ⟨⟨(z, tubeEnd i), rfl⟩, roundTubeFoot_mem_cutComplement p hp i z⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk
