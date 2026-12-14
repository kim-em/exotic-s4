import ExoticS4.Paper.Manifold.FourPlatCrossingOutsideHeightTransport
import ExoticS4.Paper.Manifold.FourPlatOutsideBasisComparison
import ExoticS4.Paper.Manifold.FourPlatOutsideMarkStrandWords

/-!
# Positive meridians at the original outside marking

At height zero, the annular marking path and the transported cutoff access
form a single exterior whisker. Based homotopy identifies the positive strand
meridians from both cutoffs, and the physical winding comparison determines
their classes in the exterior free basis (X, lines 947–955 and 1034–1039).
-/

open TauCeti Set Metric Complex Topology
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private def inclusion : C(OutsideZeroSlice, Side ((closedBall (-1 : ℂ) 1)ᶜ)) :=
  ⟨fun z => zeroOutsideSidePoint z.val z.property, by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_subtypeVal.comp continuous_subtypeVal).prodMk continuous_const⟩

private theorem mark_eq : outsideMark = inclusion outsideZeroMark :=
  Subtype.ext (Subtype.ext (Prod.ext outsideProjection_val.symm rfl))

private def annularBase (b : Bool) : OutsideZeroSlice :=
  ⟨annularBaseZero b, (annularBaseZero_upper_outside b).2⟩

private def annularPath (b : Bool) : Path outsideZeroMark (annularBase b) where
  toFun t := ⟨outsideMarkAnnularZeroPath b t, outsideMarkAnnularZeroPath_outside b t⟩
  continuous_toFun := (outsideMarkAnnularZeroPath b).continuous.subtype_mk _
  source' := Subtype.ext (outsideMarkAnnularZeroPath b).source
  target' := Subtype.ext (outsideMarkAnnularZeroPath b).target

private def cutoffPath {i : Fin 4} (hi : 2 ≤ i.val) (b : Bool)
    (B : StrandMeridianBall (cutoffHeight b) i) (p : Path (outsideCutoffRay b) (B.meridian 1))
    (hp : ∀ t, 1 < ‖(p t).val + 1‖) : Path (annularBase b) (outsideBandMeridian hi B 1) where
  toFun t := ⟨bandSliceToZero (cutoffHeight b) (p t), by
    change 1 < ‖(bandStraighten (cutoffHeight b, (p t).val)).2 + 1‖
    exact bandStraighten_outside (cutoffHeight b) (w := (p t).val) (hp t)⟩
  continuous_toFun := ((bandSliceToZero _).continuous.comp p.continuous).subtype_mk _
  source' := Subtype.ext (congrArg (bandSliceToZero _) (p.source.trans (outsideCutoffRay_eq b)))
  target' := Subtype.ext (congrArg (bandSliceToZero _) p.target)

private def markedAccess {i : Fin 4} (hi : 2 ≤ i.val) (b : Bool)
    (B : StrandMeridianBall (cutoffHeight b) i) (p : Path (outsideCutoffRay b) (B.meridian 1))
    (hp : ∀ t, 1 < ‖(p t).val + 1‖) := (annularPath b).trans (cutoffPath hi b B p hp)

private theorem markedAccess_upper {i : Fin 4} (hi : 2 ≤ i.val) (b : Bool)
    (B : StrandMeridianBall (cutoffHeight b) i) (p : Path (outsideCutoffRay b) (B.meridian 1))
    (hp : ∀ t, 1 < ‖(p t).val + 1‖) (him : ∀ t, 0 ≤ (p t).val.im) (t : I) :
    0 ≤ (markedAccess hi b B p hp t).val.val.im := by
  have hv (u : I) : 0 ≤ (cutoffPath hi b B p hp u).val.val.im :=
    bandStraighten_outside_im_nonneg (cutoffHeight b) (p u).val (hp u) (him u)
  rw [markedAccess, Path.trans_apply]
  split_ifs
  · exact (outsideMarkAnnularZeroPath_im_pos b _).le
  · exact hv _

private theorem regroup {X : Type*} [TopologicalSpace X] {x y z : X}
    (a : Path x y) (p : Path y z) (m : Path z z) :
    (a.trans (((p.trans m).trans p.symm).trans a.symm)).Homotopic
      ((a.trans p).trans (m.trans (a.trans p).symm)) := by
  apply Path.Homotopic.Quotient.eq.mp
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    rev_trans, Path.Homotopic.Quotient.trans_assoc]

private theorem trans_compare {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ x₁ x₂ : X} {y₀ y₁ y₂ : Y} (f : X → Z) (g : Y → Z)
    (a : Path x₀ x₁) (b : Path x₁ x₂) (c : Path y₀ y₁) (d : Path y₁ y₂)
    (ha : ∀ t, f (a t) = g (c t)) (hb : ∀ t, f (b t) = g (d t)) (t : I) :
    f ((a.trans b) t) = g ((c.trans d) t) := by
  simp only [Path.trans_apply]
  split <;> first | apply ha | apply hb

set_option maxHeartbeats 650000 in
-- Elaborating the comparison reduces the mapped paths and their endpoint casts through
-- the nested subtypes for the height-zero exterior and the outside overlap.
set_option backward.isDefEq.respectTransparency false in
private theorem markedLoop_compare {i : Fin 4} (hi : 2 ≤ i.val) (b : Bool)
    (B : StrandMeridianBall (cutoffHeight b) i) (p : Path (outsideCutoffRay b) (B.meridian 1))
    (hp : ∀ t, 1 < ‖(p t).val + 1‖)
    (he : ∀ t, 1 < ‖(((p.trans B.meridianLoop).trans p.symm) t).val + 1‖) :
    (outsideMarkedCutoffLoop b ((p.trans B.meridianLoop).trans p.symm) he).Homotopic
      (((outsideMeridianZeroLoop hi B (markedAccess hi b B p hp)).map inclusion.continuous).cast
        mark_eq mark_eq) := by
  let a := annularPath b
  let v := cutoffPath hi b B p hp
  let m := Circle.expLoop.map (outsideBandMeridian hi B).continuous
  let f (z : OutsideZeroSlice) := z.val.val
  let g (z : Slice (cutoffHeight b)) := (bandSliceToZero (cutoffHeight b) z).val
  have hv (t) : f (v t) = g (p t) := rfl
  have hm (t) : f (m t) = g (B.meridianLoop t) := rfl
  have hcut (t) : f (((v.trans m).trans v.symm) t) =
      (outsideCutoffLoopZero b ((p.trans B.meridianLoop).trans p.symm) t).val :=
    trans_compare f g (v.trans m) v.symm (p.trans B.meridianLoop) p.symm
      (trans_compare f g v m p B.meridianLoop hv hm)
      (fun u => hv (unitInterval.symm u)) t
  let root := outsideMarkAnnularZeroPath b
  have ha (t) : f (a t) = (root t).val := rfl
  let middle := (v.trans m).trans v.symm
  let cut := outsideCutoffLoopZero b ((p.trans B.meridianLoop).trans p.symm)
  have main := trans_compare f Subtype.val a (middle.trans a.symm) root (cut.trans root.symm) ha
    (trans_compare f Subtype.val middle a.symm cut root.symm hcut
      (fun u => ha (unitInterval.symm u)))
  have H := ((regroup a v m).map inclusion).pathCast mark_eq mark_eq
  refine Eq.subst (motive := fun q : Path outsideMark outsideMark => q.Homotopic _) ?_ H
  apply Path.ext
  funext t
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : ℂ => (z,(0:ℝ))) (main t)

private theorem innerAccess_outside (b : Bool) (A : OutsideCutoffInnerAccess b) (t : I) :
    1 < ‖(((outsideAnnularSpoke (cutoffHeight b)).trans A.whisker) t).val + 1‖ := by
  rw [Path.trans_apply]
  split_ifs
  · exact outsideAnnularSpoke_outside _ _
  · exact A.outside _

private theorem innerAccess_upper (b : Bool) (A : OutsideCutoffInnerAccess b) (t : I) :
    0 ≤ (((outsideAnnularSpoke (cutoffHeight b)).trans A.whisker) t).val.im := by
  rw [Path.trans_apply]
  split_ifs
  · change 0 ≤ ((Real.sqrt _ : ℂ) * Complex.I).im
    simp [Complex.mul_im]
  · exact A.upper _

/-- Given the upper exterior basing data at two cutoffs, the positive meridian
loops of the inner exterior strand are homotopic at the original outside marking
(X, lines 947–955 and 1034–1039). -/
theorem outsideMarkedInnerMeridian_homotopic (b c : Bool)
    (A : OutsideCutoffInnerAccess b) (D : OutsideCutoffInnerAccess c) :
    (outsideMarkedInnerMeridian b A).Homotopic (outsideMarkedInnerMeridian c D) := by
  let p := (outsideAnnularSpoke (cutoffHeight b)).trans A.whisker
  let q := (outsideAnnularSpoke (cutoffHeight c)).trans D.whisker
  have L := markedLoop_compare (by decide : 2 ≤ (2 : Fin 4).val) b A.meridianBall p
    (innerAccess_outside b A) (outsideCutoffInnerMeridian_outside b A)
  have R := markedLoop_compare (by decide : 2 ≤ (2 : Fin 4).val) c D.meridianBall q
    (innerAccess_outside c D) (outsideCutoffInnerMeridian_outside c D)
  have H := outsideMeridianZeroLoop_homotopic (by decide : 2 ≤ (2 : Fin 4).val)
    A.meridianBall D.meridianBall (markedAccess _ b _ p (innerAccess_outside b A))
    (markedAccess _ c _ q (innerAccess_outside c D))
    (markedAccess_upper _ b _ p _ (innerAccess_upper b A))
    (markedAccess_upper _ c _ q _ (innerAccess_upper c D))
  exact L.trans (((H.map inclusion).pathCast mark_eq mark_eq).trans R.symm)

/-- Given the upper exterior basing data at two cutoffs, the positive meridian
loops of the outer exterior strand are homotopic at the original outside marking
(X, lines 947–955 and 1034–1039). -/
theorem outsideMarkedOuterMeridian_homotopic (b c : Bool)
    (A : OutsideCutoffOuterAccess b) (D : OutsideCutoffOuterAccess c) :
    (outsideMarkedOuterMeridian b A).Homotopic (outsideMarkedOuterMeridian c D) := by
  have L := markedLoop_compare (by decide : 2 ≤ (3 : Fin 4).val) b A.meridianBall A.whisker
    A.outside (outsideCutoffOuterMeridian_outside b A)
  have R := markedLoop_compare (by decide : 2 ≤ (3 : Fin 4).val) c D.meridianBall D.whisker
    D.outside (outsideCutoffOuterMeridian_outside c D)
  have H := outsideMeridianZeroLoop_homotopic (by decide : 2 ≤ (3 : Fin 4).val)
    A.meridianBall D.meridianBall (markedAccess _ b _ A.whisker A.outside)
    (markedAccess _ c _ D.whisker D.outside)
    (markedAccess_upper _ b _ A.whisker A.outside A.upper)
    (markedAccess_upper _ c _ D.whisker D.outside D.upper)
  exact L.trans (((H.map inclusion).pathCast mark_eq mark_eq).trans R.symm)

private def meridianZeroHeight : Height := ⟨0, by norm_num⟩

private theorem outsidePoint_norm (x : Side ((closedBall (-1 : ℂ) 1)ᶜ)) :
    1 < ‖x.val.val.1 + 1‖ := by
  simpa only [mem_compl_iff, mem_closedBall, dist_eq_norm, sub_neg_eq_add, not_le]
    using x.property.2

private def outsideSideToZero : C(Side ((closedBall (-1 : ℂ) 1)ᶜ), OutsideZeroSlice) :=
  ⟨fun x ↦ ⟨overlapProjectionZero (outsideIntoOverlap x),
    bandStraighten_outside _ (outsidePoint_norm x)⟩,
    ((overlapProjectionZero.comp outsideIntoOverlap).continuous).subtype_mk _⟩

private theorem outsideSideToZero_mark :
    outsideSideToZero outsideMark = outsideZeroMark :=
  Subtype.ext (congrArg overlapProjectionZero outsideIntoOverlap_mark)

private theorem outsideSideToZero_meridian {i : Fin 4} (hi : 2 ≤ i.val)
    (D : StrandMeridianBall meridianZeroHeight i) (z : Circle) :
    outsideSideToZero (outsideStrandMeridian D hi z) = outsideBandMeridian hi D z :=
  Subtype.ext (Subtype.ext rfl)

private theorem inclusion_meridian_at_zero {i : Fin 4} (hi : 2 ≤ i.val)
    (D : StrandMeridianBall meridianZeroHeight i) (z : Circle) :
    inclusion (outsideBandMeridian hi D z) = outsideStrandMeridian D hi z := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · change (bandStraighten (meridianZeroHeight, (D.meridian z).val)).2 = (D.meridian z).val
    exact bandStraighten_zero_height (D.meridian z).val
  · rfl

private theorem markedLoop_zero_basis {i : Fin 2} (b : Bool)
    (B : StrandMeridianBall (cutoffHeight b) i.succ.succ)
    (p : Path (outsideCutoffRay b) (B.meridian 1))
    (hp : ∀ t, 1 < ‖(p t).val + 1‖) (him : ∀ t, 0 ≤ (p t).val.im)
    (he : ∀ t, 1 < ‖(((p.trans B.meridianLoop).trans p.symm) t).val + 1‖) :
    outsideMarkGeometricGroup (FundamentalGroup.fromPath (.mk
      (outsideMarkedCutoffLoop b ((p.trans B.meridianLoop).trans p.symm) he))) =
        FreeGroup.of i.succ := by
  let hi : 2 ≤ i.succ.succ.val := by simp
  obtain ⟨δ, hδ, hchoose⟩ :=
    exists_outsideMarkStrandMeridian_basis_radius meridianZeroHeight rfl i
  obtain ⟨D, hD⟩ := exists_strandMeridianBall meridianZeroHeight i.succ.succ δ hδ
  obtain ⟨⟨q, hq⟩, hword⟩ := hchoose D hD
  let a : Path outsideZeroMark (outsideBandMeridian hi D 1) :=
    (q.map outsideSideToZero.continuous).cast outsideSideToZero_mark.symm
      (outsideSideToZero_meridian hi D 1).symm
  have ha (t : I) : 0 ≤ (a t).val.val.im := by
    change 0 ≤ (bandStraighten (overlapHeight (outsideIntoOverlap (q t)),
      (q t).val.val.1)).2.im
    exact bandStraighten_outside_im_nonneg _ _ (outsidePoint_norm (q t)) (hq t)
  let a' : Path outsideMark (outsideStrandMeridian D hi 1) :=
    (a.map inclusion.continuous).cast mark_eq (inclusion_meridian_at_zero hi D 1).symm
  have ha' (t : I) : 0 ≤ (a' t).val.val.1.im := ha t
  have hcompare := markedLoop_compare hi b B p hp he
  have htransport := (outsideMeridianZeroLoop_homotopic hi B D (markedAccess hi b B p hp) a
    (markedAccess_upper hi b B p hp him) ha).map inclusion
  have h := hcompare.trans (htransport.pathCast mark_eq mark_eq)
  have heq : (((outsideMeridianZeroLoop hi D a).map inclusion.continuous).cast mark_eq mark_eq) =
      outsideBasedStrandMeridianLoop D hi a' := by
    apply Path.ext
    funext t
    let m := Circle.expLoop.map (outsideBandMeridian hi D).continuous
    let m' := Circle.expLoop.map (outsideStrandMeridian D hi).continuous
    change inclusion ((a.trans (m.trans a.symm)) t) = (a'.trans (m'.trans a'.symm)) t
    simp only [Path.trans_apply, Path.symm_apply, a', Path.cast_coe, Path.map_coe,
      Function.comp_apply]
    split_ifs
    · rfl
    · exact inclusion_meridian_at_zero hi D _
    · rfl
  rw [heq] at h
  have hclasses := congrArg (fun γ : Arrow outsideMark outsideMark ↦
    outsideMarkGeometricGroup (FundamentalGroup.fromPath γ)) (Path.Homotopic.Quotient.eq.mpr h)
  exact hclasses.trans (hword a' ha')

/-- Given the upper exterior basing data at a cutoff, the positive meridian of the
inner exterior strand represents `FreeGroup.of 1` in the basis at the original outside
marking (X, lines 947–955 and 1034–1039). -/
theorem outsideMarkedInnerMeridian_basis (b : Bool) (A : OutsideCutoffInnerAccess b) :
    outsideMarkGeometricGroup (FundamentalGroup.fromPath (.mk (outsideMarkedInnerMeridian b A))) =
      FreeGroup.of 1 := by
  exact markedLoop_zero_basis (i := 0) b A.meridianBall
    ((outsideAnnularSpoke (cutoffHeight b)).trans A.whisker)
    (innerAccess_outside b A) (innerAccess_upper b A) (outsideCutoffInnerMeridian_outside b A)

/-- Given the upper exterior basing data at a cutoff, the positive meridian of the
outer exterior strand represents `FreeGroup.of 2` in the basis at the original outside
marking (X, lines 947–955 and 1034–1039). -/
theorem outsideMarkedOuterMeridian_basis (b : Bool) (B : OutsideCutoffOuterAccess b) :
    outsideMarkGeometricGroup (FundamentalGroup.fromPath (.mk (outsideMarkedOuterMeridian b B))) =
      FreeGroup.of 2 := by
  exact markedLoop_zero_basis (i := 1) b B.meridianBall B.whisker
    B.outside B.upper (outsideCutoffOuterMeridian_outside b B)

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
