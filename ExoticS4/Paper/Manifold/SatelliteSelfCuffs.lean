import ExoticS4.Paper.Manifold.MarkedPantsWord
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.InfinityGenerator

/-! # The based strand circles on the compact satellite pants

X 864–879. An annulus of explicit loops connects the inverse image of the
standard puncture-one loop under inversion to the round circle on the strand
annulus. For the zero strand, invert the upper access path to the large clockwise
circle and shorten its radius from one third to one quarter. Both sweeps specify
their access paths at the common outer basepoint.
-/

open TauCeti ThricePuncturedSphere
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

private def denom (t : I) (w : Circle) : ℂ :=
  ((2 + 2 * t.val : ℝ) : ℂ) - ((1 - t.val : ℝ) : ℂ) * w

private theorem denom_bounds (t : I) (w : Circle) : 1 ≤ ‖denom t w‖ ∧ ‖denom t w‖ ≤ 4 :=
  have h₁ : ‖((2 + 2 * t.val : ℝ) : ℂ)‖ = 2 + 2 * t.val :=
    Complex.norm_real _ |>.trans (Real.norm_of_nonneg (by linarith [t.property.1]))
  have h₂ : ‖((1 - t.val : ℝ) : ℂ) * (w : ℂ)‖ = 1 - t.val := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)]
  have hlo := norm_sub_norm_le ((2 + 2 * t.val : ℝ) : ℂ) (((1 - t.val : ℝ) : ℂ) * w)
  have hhi := norm_sub_le ((2 + 2 * t.val : ℝ) : ℂ) (((1 - t.val : ℝ) : ℂ) * w)
  by dsimp [denom]; rw [h₁, h₂] at hlo hhi; constructor <;> linarith [t.property.1, t.property.2]

private theorem circle_mem (t : I) (w : Circle) :
    1 + (w : ℂ) / denom t w ∈ StandardMarking.compactPants :=
  have h := denom_bounds t w
  have hd : 0 < ‖denom t w‖ := lt_of_lt_of_le zero_lt_one h.1
  have he : 1 + (w : ℂ) / denom t w = (denom t w + w) / denom t w :=
    by field_simp [norm_pos_iff.mp hd]
  have hn : 2 ≤ ‖denom t w + w‖ :=
    have e : denom t w + w = ((2 + 2 * t.val : ℝ) : ℂ) - (-((t.val : ℝ) : ℂ) * w) :=
      by dsimp [denom]; push_cast; ring
    have h₁ := norm_sub_norm_le ((2 + 2 * t.val : ℝ) : ℂ) (-((t.val : ℝ) : ℂ) * w)
    by rw [e]; simp only [norm_mul, norm_neg, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg t.property.1, Real.norm_of_nonneg (show 0 ≤ 2 + 2 * t.val by
          linarith [t.property.1])] at h₁; linarith [t.property.1]
  have hrad : ‖(w : ℂ) / denom t w‖ = 1 / ‖denom t w‖ := by simp
  have hupper := norm_add_le (1 : ℂ) ((w : ℂ) / denom t w)
  ⟨by rw [he, norm_div, le_div_iff₀ hd]; linarith [h.2],
   by rw [add_sub_cancel_left, hrad, le_div_iff₀ hd]; linarith [h.2],
   by rw [norm_one, hrad] at hupper; linarith [(div_le_one hd).mpr h.1]⟩

private theorem continuous_denom : Continuous (fun q : Circle × I ↦ denom q.2 q.1) :=
  (Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
    (continuous_subtypeVal.comp continuous_snd)))).sub
    ((Complex.continuous_ofReal.comp (continuous_const.sub
      (continuous_subtypeVal.comp continuous_snd))).mul (continuous_subtypeVal.comp continuous_fst))

/-- At time zero inversion reads the standard based puncture-one loop, and at time
one the circle lies on the actual strand of radius one quarter (X 864–870). -/
def oneCuffSweep : C(Circle × I, Pants) :=
  have hw : Continuous (fun q : Circle × I ↦ (q.1 : ℂ)) :=
    (continuous_subtypeVal : Continuous ((↑) : Circle → ℂ)).comp continuous_fst
  have hden : ∀ q : Circle × I, denom q.2 q.1 ≠ 0 :=
    fun q ↦ norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (denom_bounds q.2 q.1).1)
  have hc : Continuous (fun q : Circle × I ↦ 1 + (q.1 : ℂ) / denom q.2 q.1) :=
    continuous_const.add (hw.div continuous_denom hden)
  ⟨_, hc.subtype_mk fun q ↦ circle_mem q.2 q.1⟩

private def sweepLoop (s : I) :=
  (Circle.expLoop.prod (Path.refl s)).map oneCuffSweep.continuous

private theorem sweep_base : outerCuff 1 = oneCuffSweep (1, 0) :=
  Subtype.ext (by norm_num [outerCuff, oneCuffSweep, denom])

/-- The access arc from 2 to the positive real point on the inner circle about 1
(X 869–871), parametrized by the moving basepoint of the loop homotopy. -/
def oneCuffAccess :=
  (((Path.refl (1 : Circle)).prod Path.id).map oneCuffSweep.continuous).cast sweep_base rfl

/-- The positively oriented loop actually on the inner strand annulus of X 868. -/
def oneCuffLoop := sweepLoop 1

theorem oneCuffLoop_apply (t : I) :
    (oneCuffLoop t : ℂ) = 1 + (Circle.expLoop t : ℂ) / 4 := by
  norm_num [oneCuffLoop, sweepLoop, oneCuffSweep, denom, Path.prod_coe, Path.map_coe]

/-- The upper end of the sweep parametrizes the round inner strand meridian
pointwise (X 868–870). -/
theorem oneCuffSweep_top (w : Circle) : (oneCuffSweep (w, 1) : ℂ) = 1 + (w : ℂ) / 4 := by
  norm_num [oneCuffSweep, denom]

/-- The access path to the strand runs along the real segment, with this
parametrization from the sweep (X 869–871). -/
theorem oneCuffAccess_apply (s : I) :
    (oneCuffAccess s : ℂ) = 1 + 1 / (((1 + 3 * s.val : ℝ) : ℂ)) := by
  change 1 + (1 : Circle).val / denom s 1 = _
  have he : denom s 1 = ((1 + 3 * s.val : ℝ) : ℂ) := by
    simp only [denom, Circle.coe_one]
    push_cast
    ring
  rw [he, Circle.coe_one]

private def initialLoop := (sweepLoop 0).cast sweep_base sweep_base

private theorem initialLoop_inverted (t : I) :
    mob0Inf (StandardMarking.compactPantsHomotopyEquiv (initialLoop t)) = γ1 t :=
  Subtype.ext <| (coe_mob0Inf _).trans <| Eq.trans (b := 1 - 1 / 2 * Complex.exp
    (2 * Real.pi * Complex.I * t)) (by
    change 1 / (1 + (Circle.expLoop t : ℂ) / denom 0 (Circle.expLoop t)) = _
    have hd := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (denom_bounds 0 (Circle.expLoop t)).1)
    have e : denom 0 (Circle.expLoop t) = 2 - (Circle.expLoop t : ℂ) := by simp [denom]
    have hw : (Circle.expLoop t : ℂ) = Complex.exp (2 * Real.pi * Complex.I * t) := by
      rw [Circle.expLoop_apply, Circle.coe_exp]; push_cast; congr 1; ring
    rw [← hw, e]
    rw [e] at hd
    field_simp
    ring) (coe_γ1_eq_exp t).symm

/-- The geometrically based round strand circle reads exactly a (X 864–869). -/
theorem oneCuff_based :
    PathGroup.conjPath oneCuffAccess (pathClass oneCuffLoop) = innerMeridianOne :=
  have hstart : pathClass initialLoop = innerMeridianOne :=
    invertedPantsGroup.injective <| (invertedPantsGroup_pathClass _ _ initialLoop_inverted).trans
      (by rw [innerMeridianOne, MulEquiv.apply_symm_apply]; rfl)
  (conjPath_eq_of_homotopic (homotopic_of_square
    (oneCuffSweep.comp (Circle.expLoop.toContinuousMap.prodMap (ContinuousMap.id I)))
    initialLoop oneCuffAccess oneCuffAccess oneCuffLoop
    (fun _ ↦ rfl)
    (fun t ↦ congrArg (fun w : Circle ↦ oneCuffSweep (w, t)) Circle.expLoop.target.symm)
    (fun t ↦ congrArg (fun w : Circle ↦ oneCuffSweep (w, t)) Circle.expLoop.source.symm)
    (fun _ ↦ rfl))).trans hstart

/-! ### The zero-strand meridian -/
private theorem small_annulus {z : ℂ} (lo : 1 / 4 ≤ ‖z‖) (hi : ‖z‖ ≤ 1 / 3) :
    z ∈ StandardMarking.compactPants :=
  have h := norm_sub_norm_le (1 : ℂ) z
  ⟨lo, by rw [norm_one, norm_sub_rev] at h; linarith, by linarith⟩

private theorem access_mem (t : I) : (1 / (αPlus t : ℂ)) ∈ StandardMarking.compactPants :=
  let z : ℂ := αPlus t
  have hre : z.re = 1 / 2 := by simp [z]
  have hlo : 1 / 2 ≤ ‖z‖ := hre ▸ Complex.re_le_norm z
  have hhi : ‖z‖ ≤ 4 :=
    have h := norm_add_le (1 / 2 : ℂ) ((t * (√35 / 2) : ℝ) * Complex.I)
    have hs : √(35 : ℝ) ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    by change ‖(αPlus t : ℂ)‖ ≤ 4
       rw [coe_αPlus]
       norm_num [norm_mul, abs_of_nonneg t.property.1, abs_of_nonneg (Real.sqrt_nonneg _)] at h ⊢
       nlinarith [mul_le_mul_of_nonneg_right t.property.2 (Real.sqrt_nonneg 35)]
  have hn : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hs : 1 - z = star z := Complex.ext (by simp [hre]; norm_num) (by simp)
  have hr : ‖1 / z - 1‖ = 1 :=
    have he : 1 / z - 1 = (1 - z) / z := by field_simp
    by rw [he, hs, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hn)]
  have hd := norm_pos_iff.mpr hn
  ⟨by change 1 / 4 ≤ ‖1 / z‖; rw [norm_div, norm_one, le_div_iff₀ hd]; linarith,
   by change 1 / 4 ≤ ‖1 / z - 1‖; rw [hr]; norm_num,
   by change ‖1 / z‖ ≤ 2; rw [norm_div, norm_one, div_le_iff₀ hd]; linarith⟩

private def reciprocal : C(ThricePuncturedSphere, ℂ) :=
  ⟨fun z ↦ 1 / (z : ℂ), continuous_const.div continuous_subtypeVal (fun z ↦ z.ne_zero)⟩

private theorem large_norm (t : I) : ‖reciprocal (δ.symm t)‖ = 1 / 3 := by
  change ‖1 / ((δ (unitInterval.symm t)) : ℂ)‖ = _
  rw [norm_div, norm_one, norm_coe_δ]

private def largeBase : Pants :=
  ⟨reciprocal pPlus, (αPlus.target ▸ access_mem 1)⟩

private def largeAccess : Path (outerCuff 1) largeBase where
  toFun t := ⟨reciprocal (αPlus t), access_mem t⟩
  continuous_toFun := (reciprocal.continuous.comp αPlus.continuous).subtype_mk _
  source' := Subtype.ext <| (congrArg reciprocal αPlus.source).trans
    (by norm_num [outerCuff, reciprocal])
  target' := Subtype.ext (congrArg reciprocal αPlus.target)

private def zeroSweep : C(I × I, Pants) :=
  let z (q : I × I) : ℂ := ((1 - q.2.val / 4 : ℝ) : ℂ) * reciprocal (δ.symm q.1)
  have hc : Continuous z :=
    (Complex.continuous_ofReal.comp (continuous_const.sub
      ((continuous_subtypeVal.comp continuous_snd).div_const 4))).mul
      (reciprocal.continuous.comp (δ.symm.continuous.comp continuous_fst))
  have hm (q : I × I) : z q ∈ StandardMarking.compactPants :=
    have hp : 0 ≤ 1 - q.2.val / 4 := by linarith [q.2.property.2]
    have he : ‖z q‖ = (1 - q.2.val / 4) * (1 / 3) := by
      dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp, large_norm]
    small_annulus (by rw [he]; linarith [q.2.property.2])
      (by rw [he]; linarith [q.2.property.1])
  ⟨_, hc.subtype_mk hm⟩

private theorem zeroSweep_ends (s : I) : zeroSweep (1, s) = zeroSweep (0, s) :=
  Subtype.ext (congrArg (fun z ↦ ((1 - s.val / 4 : ℝ) : ℂ) * reciprocal z)
    (δ.symm.target.trans δ.symm.source.symm))

private def zeroLoopAt (s : I) : Path (zeroSweep (0, s)) (zeroSweep (0, s)) where
  toFun t := zeroSweep (t, s)
  continuous_toFun := zeroSweep.continuous.comp (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := zeroSweep_ends s

private theorem zeroStart : largeBase = zeroSweep (0, 0) :=
  Subtype.ext (by change reciprocal pPlus = ((1 - (0 : I).val / 4 : ℝ) : ℂ) * reciprocal (δ.symm 0)
                  simp)

private def radial :=
  (Path.id.map (zeroSweep.continuous.comp (continuous_const.prodMk continuous_id))).cast
    zeroStart rfl

/-- The zero-strand circle is based by the inverted upper access path followed by
a radial segment from radius one third to the actual cuff (X 864–869). -/
def zeroCuffAccess := largeAccess.trans radial

/-- Positive meridian on the zero-strand cuff (X 864–869). -/
def zeroCuffLoop := zeroLoopAt 1

theorem zeroCuffLoop_apply (t : I) : (zeroCuffLoop t : ℂ) = (3 / 4) / (δ.symm t : ℂ) := by
  change (((1 - (1 : I).val / 4 : ℝ) : ℂ) * (1 / (δ.symm t : ℂ))) = _
  norm_num [div_eq_mul_inv]

/-- In the strand coordinate the zero cuff has radius one quarter and its
angle increases by one positive turn (X 864–869). -/
theorem zeroCuffLoop_angle (t : I) : (zeroCuffLoop t : ℂ) =
    (Circle.exp (-Real.arccos (1 / 6) + 2 * Real.pi * t) : ℂ) / 4 :=
  have e := (coe_directionAtInf (δInf t)).symm.trans
    (congrArg (fun w : Circle ↦ (w : ℂ)) (directionAtInf_δInf t))
  have hn := large_norm t
  by change ‖1 / (δ.symm t : ℂ)‖ = _ at hn
     change (1 / (δ.symm t : ℂ)) / (‖1 / (δ.symm t : ℂ)‖ : ℝ) = _ at e
     rw [hn] at e
     rw [zeroCuffLoop_apply, ← e]
     push_cast
     ring

private def largeLoop := (zeroLoopAt 0).cast zeroStart zeroStart

private theorem largeLoop_apply (t : I) : (largeLoop t : ℂ) = reciprocal (δ.symm t) := by
  change (((1 - (0 : I).val / 4 : ℝ) : ℂ) * reciprocal (δ.symm t)) = _
  norm_num

private def largeCircuit := (largeAccess.trans largeLoop).trans largeAccess.symm

private theorem largeCircuit_inverted (t : I) :
    mob0Inf (StandardMarking.compactPantsHomotopyEquiv (largeCircuit t)) =
      ((αPlus.trans δ.symm).trans αPlus.symm) t := by
  apply Subtype.ext
  apply (coe_mob0Inf _).trans
  change 1 / (largeCircuit t : ℂ) = _
  simp only [largeCircuit, Path.trans_apply, Path.symm_apply]
  have access (s : I) : 1 / (largeAccess s : ℂ) = (αPlus s : ℂ) :=
    one_div_one_div _
  have cuff (s : I) : 1 / (largeLoop s : ℂ) = (δ.symm s : ℂ) :=
    (congrArg (fun z : ℂ ↦ 1 / z) (largeLoop_apply s)).trans (one_div_one_div _)
  split_ifs
  exacts [access _, cuff _, access _]

/-- The based circle on the other strand reads exactly b with the same outer
basepoint used for a (X 864–869). -/
theorem zeroCuff_based : PathGroup.conjPath zeroCuffAccess (pathClass zeroCuffLoop) =
    innerMeridianZero :=
  have hfill : PathGroup.conjPath radial (pathClass zeroCuffLoop) = pathClass largeLoop :=
    conjPath_eq_of_homotopic (homotopic_of_square zeroSweep largeLoop radial radial zeroCuffLoop
      (fun _ ↦ rfl) (fun t ↦ (zeroSweep_ends t).symm) (fun _ ↦ rfl) (fun _ ↦ rfl))
  have hstart : pathClass largeCircuit = innerMeridianZero :=
    invertedPantsGroup.injective <| (invertedPantsGroup_pathClass _ _ largeCircuit_inverted).trans
      (by rw [innerMeridianZero, MulEquiv.apply_symm_apply, periphInf_eq_fromPath]; rfl)
  (PathGroup.conjPath_trans largeAccess radial _).trans <|
    (congrArg (PathGroup.conjPath largeAccess) hfill).trans <|
      (PathGroup.conjPath_pathClass largeAccess largeLoop).trans hstart

end ExoticS4.KnotBar.Satellite.MarkedSatellite
