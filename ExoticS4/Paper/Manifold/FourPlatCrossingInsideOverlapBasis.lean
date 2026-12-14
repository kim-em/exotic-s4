import ExoticS4.Paper.Manifold.FourPlatCrossingInsideMarkBasis
import ExoticS4.Paper.Manifold.FourPlatCrossingInsideMarkCutoff
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

/-!
# The positive meridian basis of the original inside overlap

The zero-height slice includes into the inside crossing overlap as a deformation retract.
The height contraction uses the actual height-preserving product. At the original marking,
the inclusion takes the two positive disk meridians to a basis of the overlap group.
See X, lines 947–955 and 1034–1039.
-/

open TauCeti Set Metric Topology
open OAI.AlgebraicTopology.VanKampen
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- The height of the common horizontal plane (X, lines 947–955 and 1034–1039). -/
def crossingZeroHeight : Height := ⟨0, by norm_num⟩

/-- Include a physical punctured crossing disk in the inside overlap at its original height
(X, lines 947–955 and 1034–1039). -/
def insideDiskIntoOverlap (h : Height) : C(InsideDisk h, Side (ball (-1 : ℂ) 1)) where
  toFun w := by
    have hr : ‖w.val + 1‖ < 1 := by
      simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add] using w.property.1
    have hh : |h.val| < 1 / 12 := abs_lt.mpr ⟨by linarith [h.property.1], h.property.2⟩
    refine ⟨⟨(w.val, h.val), ?_⟩, ⟨hh, hr.ne⟩, w.property.1⟩
    rintro (⟨z, hz⟩ | ⟨z, hz⟩)
    · exact w.property.2 ⟨z, hz⟩
    · have he : (z : ℂ) - 1 = w.val := congrArg Prod.fst hz
      exact hr.ne (by rw [← he, sub_add_cancel, Circle.norm_coe])
  continuous_toFun := ((continuous_subtypeVal.prodMk continuous_const).subtype_mk _).subtype_mk _

private theorem insideProduct_symm_height (x : Side (ball (-1 : ℂ) 1)) :
    (insideProduct.symm x).1.val = x.val.val.2 := by
  rw [← insideProduct_height (insideProduct.symm x), Homeomorph.apply_symm_apply]

private def atInsideModelHeight (h : Height) : C(InsideModel, InsideDisk h) where
  toFun z := ⟨(insideProduct (h, z)).val.val.1, (insideProduct (h, z)).property.2, by
    intro hm
    obtain ⟨t, ht⟩ := hm
    have hh := insideProduct_height (h, z)
    exact (insideProduct (h, z)).val.property (Or.inl ⟨t, Prod.ext (congrArg Prod.fst ht)
      ((congrArg Prod.snd ht).trans hh.symm)⟩)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).comp
      (insideProduct.continuous.comp (continuous_const.prodMk continuous_id))

private def insideDiskRetraction (h : Height) : C(Side (ball (-1 : ℂ) 1), InsideDisk h) :=
  (atInsideModelHeight h).comp
    (ContinuousMap.snd.comp insideProduct.symm.toContinuousMap)

private theorem insideDiskIntoOverlap_retraction (h : Height) (x : Side (ball (-1 : ℂ) 1)) :
    insideDiskIntoOverlap h (insideDiskRetraction h x) =
      insideProduct (h, (insideProduct.symm x).2) := by
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext rfl (insideProduct_height (h, (insideProduct.symm x).2)).symm

private theorem insideDiskRetraction_leftInverse (h : Height) (w : InsideDisk h) :
    insideDiskRetraction h (insideDiskIntoOverlap h w) = w := by
  let x := insideDiskIntoOverlap h w
  have hh : h = (insideProduct.symm x).1 :=
    Subtype.ext (insideProduct_symm_height x).symm
  have he := insideDiskIntoOverlap_retraction h x
  rw [show (h, (insideProduct.symm x).2) = insideProduct.symm x from Prod.ext hh rfl,
    Homeomorph.apply_symm_apply] at he
  exact Subtype.ext (congrArg (fun y : Side (ball (-1 : ℂ) 1) ↦ y.val.val.1) he)

private def interpolate (h : Height) : C(I × Height, Height) where
  toFun q := ⟨(1 - q.1.val) * q.2.val + q.1.val * h.val,
    convex_Ioo (-1 / 12 : ℝ) (1 / 12) q.2.property h.property
      (sub_nonneg.mpr q.1.property.2) q.1.property.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

private def insideDiskDeformation (h : Height) :
    (ContinuousMap.id (Side (ball (-1 : ℂ) 1))).Homotopy
      ((insideDiskIntoOverlap h).comp (insideDiskRetraction h)) where
  toContinuousMap := by
    let f : C(I × Side (ball (-1 : ℂ) 1), Height × InsideModel) :=
      insideProduct.symm.toContinuousMap.comp ContinuousMap.snd
    let g : C(I × Side (ball (-1 : ℂ) 1), I × Height) :=
      ContinuousMap.fst.prodMk (ContinuousMap.fst.comp f)
    exact insideProduct.toContinuousMap.comp
      (((interpolate h).comp g).prodMk (ContinuousMap.snd.comp f))
  map_zero_left x := by
    change insideProduct (interpolate h (0, (insideProduct.symm x).1),
      (insideProduct.symm x).2) = x
    have hh : interpolate h (0, (insideProduct.symm x).1) = (insideProduct.symm x).1 :=
      Subtype.ext (by simp [interpolate])
    exact (congrArg (fun k ↦ insideProduct (k, (insideProduct.symm x).2)) hh).trans
      (insideProduct.apply_symm_apply x)
  map_one_left x := by
    change insideProduct (interpolate h (1, (insideProduct.symm x).1),
      (insideProduct.symm x).2) = insideDiskIntoOverlap h (insideDiskRetraction h x)
    have hh : interpolate h (1, (insideProduct.symm x).1) = h :=
      Subtype.ext (by simp [interpolate])
    exact (congrArg (fun k ↦ insideProduct (k, (insideProduct.symm x).2)) hh).trans
      (insideDiskIntoOverlap_retraction h x).symm

/-- Every physical punctured disk is a deformation retract of its original inside overlap
via the height-preserving product (X, lines 947–955 and 1034–1039). -/
def insideDiskOverlapEquiv (h : Height) :
    ContinuousMap.HomotopyEquiv (InsideDisk h) (Side (ball (-1 : ℂ) 1)) :=
  ContinuousMap.HomotopyEquiv.ofDeformationRetraction
    (insideDiskIntoOverlap h) (insideDiskRetraction h) (insideDiskRetraction_leftInverse h)
    ⟨(insideDiskDeformation h).symm⟩

/-- The zero-plane disk inclusion has the original inside marking as its basepoint
(X, lines 947–955 and 1034–1039). -/
theorem insideDiskIntoOverlap_zero_mark :
    insideDiskIntoOverlap crossingZeroHeight (insideDiskMark crossingZeroHeight) = insideMark :=
  rfl

/-- The induced fundamental group homomorphism of the actual zero-height inclusion
at the original inside marking (X, lines 947–955 and 1034–1039). -/
def insideZeroDiskPi1 : FundamentalGroup (InsideDisk crossingZeroHeight)
    (insideDiskMark crossingZeroHeight) ≃*
      FundamentalGroup (Side (ball (-1 : ℂ) 1)) insideMark :=
  MulEquiv.ofBijective
    (FundamentalGroup.map (insideDiskIntoOverlap crossingZeroHeight)
      (insideDiskMark crossingZeroHeight))
    ((insideDiskOverlapEquiv crossingZeroHeight).fundamentalGroup_map_bijective _)

/-- The equivalence on fundamental groups is induced by inclusion
(X, lines 947–955 and 1034–1039). -/
@[simp]
theorem insideZeroDiskPi1_apply (g : FundamentalGroup (InsideDisk crossingZeroHeight)
    (insideDiskMark crossingZeroHeight)) :
    insideZeroDiskPi1 g = FundamentalGroup.map (insideDiskIntoOverlap crossingZeroHeight)
      (insideDiskMark crossingZeroHeight) g :=
  rfl

/-- The positive zero-slice meridian included into the original inside overlap
(X, lines 947–955 and 1034–1039). -/
def InsideMeridianWhisker.overlapMeridianClass {i : Fin 4}
    (W : InsideMeridianWhisker crossingZeroHeight i) (hi : i.val < 2)
    (hW : ∀ t, (W.whisker t).val ∈ ball (-1 : ℂ) 1) :
    FundamentalGroup (Side (ball (-1 : ℂ) 1)) insideMark :=
  insideZeroDiskPi1 (W.diskMeridianClass hi hW)

/-- The positive meridians with their straight disk whiskers are a free basis of the original
inside overlap at its actual marking. The local meridians can be chosen arbitrarily small
(X, lines 947–955 and 1034–1039). -/
theorem exists_insideOverlapMeridianBasis (ε : ℝ) (hε : 0 < ε) :
    ∃ (W : ∀ i : Fin 2, InsideMeridianWhisker crossingZeroHeight (i.castLE (by decide)))
      (e : FundamentalGroup (Side (ball (-1 : ℂ) 1)) insideMark ≃* FreeGroup (Fin 2))
      (hW : ∀ i, (W i).IsSmallAndInUpperDisk),
      (∀ i, (W i).meridianBall.radius < ε) ∧
        ∀ i, e ((W i).overlapMeridianClass i.isLt (hW i).2.1) = FreeGroup.of i := by
  obtain ⟨W, e, hW, hr, he⟩ := exists_insideDiskMeridianBasis crossingZeroHeight ε hε
  refine ⟨W, insideZeroDiskPi1.symm.trans e, hW, hr, fun i ↦ ?_⟩
  simpa only [MulEquiv.trans_apply, InsideMeridianWhisker.overlapMeridianClass,
    MulEquiv.symm_apply_apply] using he i

/-- Include the inside component into the full crossing overlap
(X, lines 947–955 and 1034–1039). -/
def insideComponentIntoOverlap : C(Side (ball (-1 : ℂ) 1), crossingOverlap) :=
  ⟨fun x ↦ ⟨x.val, x.property.1⟩, continuous_subtypeVal.subtype_mk _⟩

/-- Include the zero-height disk into the punctured common plane
(X, lines 947–955 and 1034–1039). -/
def insideDiskIntoZeroPlane : C(InsideDisk crossingZeroHeight, ZeroSlice) :=
  ⟨fun w ↦ ⟨w.val, w.property.2⟩, continuous_subtypeVal.subtype_mk _⟩

/-- The zero-height disk inclusion and the common-plane projection agree on the horizontal
coordinates (X, lines 947–955 and 1034–1039). -/
theorem insideDiskIntoZeroPlane_eq :
    overlapProjectionZero.comp
        (insideComponentIntoOverlap.comp (insideDiskIntoOverlap crossingZeroHeight)) =
      insideDiskIntoZeroPlane := by
  ext w
  change (bandStraighten (overlapHeight
    (insideComponentIntoOverlap (insideDiskIntoOverlap crossingZeroHeight w)), w.val)).2 = w.val
  exact bandStraighten_zero_apply _ rfl _

/-- The common-plane image of the original inside marking is its zero-height disk marking
(X, lines 947–955 and 1034–1039). -/
theorem insideDiskIntoZeroPlane_mark :
    insideDiskIntoZeroPlane (insideDiskMark crossingZeroHeight) =
      overlapProjectionZero insideMarkInOverlap :=
  (ContinuousMap.congr_fun insideDiskIntoZeroPlane_eq (insideDiskMark crossingZeroHeight)).symm

/-- The positive overlap meridian projects to the physical zero-height circuit with its
original upper-half-disk whisker (X, lines 947–955 and 1034–1039). -/
theorem InsideMeridianWhisker.overlapMeridianClass_projection {i : Fin 4}
    (W : InsideMeridianWhisker crossingZeroHeight i) (hi : i.val < 2)
    (hW : ∀ t, (W.whisker t).val ∈ ball (-1 : ℂ) 1) :
    FundamentalGroup.map (overlapProjectionZero.comp insideComponentIntoOverlap) insideMark
        (W.overlapMeridianClass hi hW) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((W.whisker.trans W.meridianBall.meridianLoop).trans W.whisker.symm).cast
          insideDiskIntoZeroPlane_mark.symm insideDiskIntoZeroPlane_mark.symm)) := by
  let f := overlapProjectionZero.comp insideComponentIntoOverlap
  let g := insideDiskIntoOverlap crossingZeroHeight
  change FundamentalGroup.fromPath
      (((Path.Homotopic.Quotient.mk (W.diskMeridianLoop hi hW)).map g).map f) = _
  rw [← Path.Homotopic.Quotient.map_comp]
  apply congrArg (fun q ↦ FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
  calc
    _ = ((W.diskMeridianLoop hi hW).map insideDiskIntoZeroPlane.continuous).cast
        insideDiskIntoZeroPlane_mark.symm insideDiskIntoZeroPlane_mark.symm := by
      apply Path.ext
      funext t
      exact ContinuousMap.congr_fun insideDiskIntoZeroPlane_eq (W.diskMeridianLoop hi hW t)
    _ = _ := by
      congr 1
      simp only [InsideMeridianWhisker.diskMeridianLoop, Path.map_trans, ← Path.map_symm]
      rfl

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
