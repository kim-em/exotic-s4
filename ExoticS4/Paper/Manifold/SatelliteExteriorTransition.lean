import ExoticS4.Paper.Manifold.SatelliteOuterTransition
import ExoticS4.Paper.Manifold.SatelliteKnotCollar

/-!
# Smooth annulus charts on the native satellite exterior

A short longitude window in the surviving physical half-tube gives genuine
smooth torus and normal coordinates on the exterior bank. Each signed or
rounded annulus chart changes smoothly to these coordinates on its overlap.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff unitInterval NNReal

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.ExteriorBank

open AnnulusEndpoint

/-- Open part of the satellite exterior off the closed contact annulus. -/
def away (p : ℕ) (hp : Odd p) : Opens (Exterior p hp) :=
  ⟨(range (meridionalAnnulus p hp))ᶜ,(isCompact_range (meridionalAnnulus p hp).continuous).isClosed.isOpen_compl⟩

/-- The native inclusion of the open exterior bank into the actual compact bar. -/
def includeBank (p : ℕ) (hp : Odd p) (x : away p hp) : Bar p hp := fromExterior p hp x.val

theorem includeBank_isOpenEmbedding (p : ℕ) (hp : Odd p) : IsOpenEmbedding (includeBank p hp) :=
  exteriorOffAnnulus_isOpenEmbedding p hp

private def window : Opens CornerSpace :=
  ⟨{w | w.1.2 ∈ Ioo (-1:ℝ) 2},isOpen_Ioo.preimage (continuous_snd.comp continuous_fst)⟩

private def physical (p : ℕ) (hp : Odd p) (w : CornerSpace) : Exterior p hp :=
  knotBoundaryCollar p hp ((w.1.1,Circle.exp (w.1.2-1/2)),⟨w.2.val 0,w.2.property⟩)

private def tube (p : ℕ) (hp : Odd p) (w : window) : Exterior p hp := physical p hp w.val

private theorem tube_local (p : ℕ) (hp : Odd p) : IsLocalDiffeomorph CornerModel (𝓡∂ 3) ∞ (tube p hp) :=
  fun w ↦ (isLocalDiffeomorph_subtype_val w).comp (hg := annulusExteriorBank_local p hp _)

private theorem tube_injective (p : ℕ) (hp : Odd p) : Injective (tube p hp) := by
  intro w v eq
  have hh := (knotBoundaryCollar_isOpenEmbedding p hp).injective eq
  have arg (x : window) : Complex.arg (Circle.exp (x.val.1.2-1/2) : ℂ) = x.val.1.2-1/2 := by
    apply Circle.arg_exp <;> linarith [x.property.1,x.property.2,Real.pi_gt_three]
  have ht := congrArg (fun z : (Circle × Circle) × ℝ≥0 ↦ Complex.arg (z.1.2 : ℂ)) hh
  change Complex.arg (Circle.exp (w.val.1.2-1/2) : ℂ) = Complex.arg (Circle.exp (v.val.1.2-1/2) : ℂ) at ht
  rw [arg,arg] at ht
  apply Subtype.ext
  refine Prod.ext (Prod.ext (congrArg (fun z : (Circle × Circle) × ℝ≥0 ↦ z.1.1) hh) (by linarith)) ?_
  rw [← EuclideanHalfSpace.normalRay_normalCoord w.val.2,← EuclideanHalfSpace.normalRay_normalCoord v.val.2]
  exact congrArg EuclideanHalfSpace.normalRay (congrArg (fun z : (Circle × Circle) × ℝ≥0 ↦ (z.2:ℝ)) hh)

private def tubeOpen (p : ℕ) (hp : Odd p) : Opens (Exterior p hp) :=
  ⟨range (tube p hp),(tube_local p hp).isOpenMap.isOpen_range⟩

private def tubeChart (p : ℕ) (hp : Odd p) : window ≃ₘ⟮CornerModel,𝓡∂ 3⟯ tubeOpen p hp := by
  let j (w : window) : tubeOpen p hp := ⟨tube p hp w,mem_range_self w⟩
  have h : IsLocalDiffeomorph CornerModel (𝓡∂ 3) ∞ j := fun w ↦
    IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : tubeOpen p hp → Exterior p hp))
      (tube_local p hp w) (isLocalDiffeomorph_subtype_val _) ((tube_local p hp).contMDiff.continuous.subtype_mk _).continuousAt
  exact h.diffeomorphOfBijective ⟨fun _ _ h' ↦ tube_injective p hp (congrArg Subtype.val h'),
    fun ⟨_,q,hq⟩ ↦ ⟨q,Subtype.ext hq⟩⟩

private theorem away_nonempty (p : ℕ) (hp : Odd p) : Nonempty (away p hp) := by
  let x := knotBoundaryCollar p hp ((1,1),1)
  refine ⟨⟨x,?_⟩⟩
  rintro ⟨q,hq⟩
  have he : knotBoundaryCollar p hp ((q.1,longitudeArc q.2),0) = x := (knotBoundaryCollar_zero p hp _).trans hq
  have ht := congrArg (fun z : (Circle × Circle) × ℝ≥0 ↦ z.2) ((knotBoundaryCollar_isOpenEmbedding p hp).injective he)
  exact zero_ne_one ht

/-- The actual change from the native exterior off the contact annulus to a chosen
signed or rounded annulus chart. -/
def change (p : ℕ) (hp : Odd p) (i : Option Bool) : OpenPartialHomeomorph (away p hp) CornerSpace :=
  have : Nonempty (away p hp) := away_nonempty p hp
  ((includeBank_isOpenEmbedding p hp).toOpenPartialHomeomorph _).trans (typedChart p hp i)

private def signed (w : CornerSpace) : ℝ × ℝ := (w.2.val 0,w.1.2)

private theorem signed_smooth : ContMDiff CornerModel 𝓘(ℝ,ℝ × ℝ) ∞ signed :=
  (EuclideanHalfSpace.contMDiff_val_zero.comp contMDiff_snd).prodMk_space (contMDiff_snd.comp contMDiff_fst)

private theorem window_reading (p : ℕ) (hp : Odd p) (i : Option Bool) (x : away p hp)
    (hx : x ∈ (change p hp i).source) : ∃ w : window, tube p hp w = x.val ∧
    (change p hp i x).1.1 = w.val.1.1 ∧ planePosition (change p hp i x) = rounding i (signed w.val) := by
  obtain ⟨b,hb,hθ,hz⟩ := typedChart_representation p hp i _ hx.2
  have hn := (toBar_mem_exterior_iff p hp b).mp (hb.symm ▸ mem_range_self x.val)
  let w : window := ⟨((angle b,height b),EuclideanHalfSpace.normalRay (normal b)),by
    have hh := b.val.2.2.property
    change -(1/4) ≤ height b ∧ height b ≤ 5/4 at hh
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩⟩
  have hs : signed w.val = (normal b,height b) :=
    Prod.ext (EuclideanHalfSpace.normalRay_coe_apply_of_nonneg hn) rfl
  refine ⟨w,?_,hθ,hs.symm ▸ hz⟩
  have he := (fromExterior_closed p hp).injective ((toBar_exterior p hp b hn).symm.trans hb)
  refine Eq.trans (congrArg (knotBoundaryCollar p hp) ?_) he
  refine Prod.ext rfl (Subtype.ext ?_)
  exact EuclideanHalfSpace.normalRay_coe_apply_of_nonneg hn

private def domain (p : ℕ) (hp : Odd p) (i : Option Bool) : Opens (away p hp) :=
  ⟨(change p hp i).source,(change p hp i).open_source⟩

private def included (p : ℕ) (hp : Odd p) (i : Option Bool) (x : domain p hp i) : tubeOpen p hp :=
  ⟨x.val.val,by
    obtain ⟨w,hw,-⟩ := window_reading p hp i x.val x.property
    exact ⟨w,hw⟩⟩

private def read (p : ℕ) (hp : Odd p) (i : Option Bool) (x : domain p hp i) : window :=
  (tubeChart p hp).symm (included p hp i x)

private theorem read_smooth (p : ℕ) (hp : Odd p) (i : Option Bool) :
    ContMDiff (𝓡∂ 3) CornerModel ∞ (read p hp i) := by
  have hh : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (included p hp i) := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff (tubeOpen p hp) _).mp
    exact (contMDiff_subtypeVal («I» := 𝓡∂ 3) (U := away p hp)).comp
      (contMDiff_subtypeVal («I» := 𝓡∂ 3) (U := domain p hp i))
  exact (tubeChart p hp).symm.contMDiff.comp hh

private theorem tube_read (p : ℕ) (hp : Odd p) (i : Option Bool) (x : domain p hp i) :
    tube p hp (read p hp i x) = x.val.val :=
  congrArg Subtype.val ((tubeChart p hp).apply_symm_apply (included p hp i x))

private theorem change_read (p : ℕ) (hp : Odd p) (i : Option Bool) (x : domain p hp i) :
    (change p hp i x.val).1.1 = (read p hp i x).val.1.1 ∧
    planePosition (change p hp i x.val) = rounding i (signed (read p hp i x).val) := by
  obtain ⟨w,hw,hθ,hz⟩ := window_reading p hp i x.val x.property
  obtain rfl : w = read p hp i x := tube_injective p hp (hw.trans (tube_read p hp i x).symm)
  exact ⟨hθ,hz⟩

private theorem read_avoids (p : ℕ) (hp : Odd p) (i : Option Bool) (x : domain p hp i) (u : Bool) :
    signed (read p hp i x).val ≠ cornerPoint u := by
  let w := (read p hp i x).val
  intro he
  have ht : w.1.2 = (endpointHeight u : ℝ) := congrArg Prod.snd he
  have hs : w.2.val 0 = 0 := congrArg Prod.fst he
  apply x.val.property
  refine ⟨(w.1.1,endpointHeight u),?_⟩
  rw [← tube_read p hp i x]
  change knotBoundary p hp (w.1.1,longitudeArc (endpointHeight u)) =
    knotBoundaryCollar p hp ((w.1.1,Circle.exp (w.1.2-1/2)),⟨w.2.val 0,w.2.property⟩)
  rw [ht,← knotBoundaryCollar_zero p hp]
  exact congrArg (knotBoundaryCollar p hp) (Prod.ext rfl (Subtype.ext hs.symm))

/-- The angular and nonnegative normal coordinates of every exterior overlap are
smooth functions of its original compact knot exterior point. -/
theorem change_smooth (p : ℕ) (hp : Odd p) (i : Option Bool) :
    ContMDiffOn (𝓡∂ 3) CornerModel ∞ (change p hp i) (change p hp i).source := by
  let w (x : domain p hp i) := (read p hp i x).val
  have hw : ContMDiff (𝓡∂ 3) CornerModel ∞ w := contMDiff_subtypeVal.comp (read_smooth p hp i)
  let r := (rounding i) ∘ signed ∘ w
  have hr : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ × ℝ) ∞ r := by
    cases i with
    | none => exact signed_smooth.comp hw
    | some u =>
      apply (plane_smooth_away u).contMDiffOn.comp_contMDiff (signed_smooth.comp hw)
      exact fun x ↦ read_avoids p hp _ x u
  have hnon (x : domain p hp i) : 0 ≤ (r x).2 := by
    change 0 ≤ (rounding i (signed (read p hp i x).val)).2
    rw [← (change_read p hp i x).2]
    exact (change p hp i x.val).2.property
  have h : ContMDiff (𝓡∂ 3) CornerModel ∞
      (fun x : domain p hp i ↦ (((w x).1.1,(r x).1),EuclideanHalfSpace.normalRay (r x).2)) :=
    ((contMDiff_fst.comp (contMDiff_fst.comp hw)).prodMk (contDiff_fst.contMDiff.comp hr)).prodMk
      ((contDiff_snd.contMDiff.comp hr).normalRay hnon)
  have hc : ContMDiff (𝓡∂ 3) CornerModel ∞ (fun x : domain p hp i ↦ change p hp i x.val) := by
    apply h.congr
    intro x
    have H := change_read p hp i x
    symm
    refine Prod.ext (Prod.ext H.1.symm (congrArg Prod.fst H.2).symm) ?_
    exact (congrArg EuclideanHalfSpace.normalRay (congrArg Prod.snd H.2).symm).trans
      (EuclideanHalfSpace.normalRay_normalCoord _)
  exact fun x hx ↦ (contMDiffAt_subtype_iff.mp (hc (⟨x,hx⟩ : domain p hp i))).contMDiffWithinAt

private def unflatten (i : Option Bool) (y : CornerSpace) : ℝ × ℝ :=
  (rounding i).symm (planePosition y)

private def restore (i : Option Bool) (y : CornerSpace) : CornerSpace :=
  let v := unflatten i y
  ((y.1.1,v.2),EuclideanHalfSpace.normalRay v.1)

private def inversePoint (p : ℕ) (hp : Odd p) (i : Option Bool) (y : CornerSpace)
    (hy : y ∈ (change p hp i).target) : domain p hp i :=
  ⟨(change p hp i).symm y,(change p hp i).map_target hy⟩

private theorem target_read (p : ℕ) (hp : Odd p) (i : Option Bool) (y : CornerSpace)
    (hy : y ∈ (change p hp i).target) :
    let w := (read p hp i (inversePoint p hp i y hy)).val
    y.1.1 = w.1.1 ∧ unflatten i y = signed w := by
  let x := inversePoint p hp i y hy
  have H := change_read p hp i x
  have he : change p hp i x.val = y := (change p hp i).right_inv hy
  rw [he] at H
  exact ⟨H.1,(rounding i).symm_apply_eq.mpr H.2⟩

private theorem restore_eq (p : ℕ) (hp : Odd p) (i : Option Bool) (y : CornerSpace)
    (hy : y ∈ (change p hp i).target) : restore i y = (read p hp i (inversePoint p hp i y hy)).val := by
  obtain ⟨hθ,hv⟩ := target_read p hp i y hy
  have ht := congrArg (fun z : ℝ × ℝ ↦ z.2) hv
  refine Prod.ext (Prod.ext hθ ht) ?_
  exact (congrArg EuclideanHalfSpace.normalRay (congrArg Prod.fst hv)).trans (EuclideanHalfSpace.normalRay_normalCoord _)

/-- The inverse chart on the exterior bank has the physical half-tube formula
in meridian, longitude and nonnegative depth. -/
theorem change_symm_physical (p : ℕ) (hp : Odd p) (i : Option Bool) (y : CornerSpace)
    (hy : y ∈ (change p hp i).target) :
    ((change p hp i).symm y).val =
      let v := (rounding i).symm (planePosition y)
      knotBoundaryCollar p hp ((y.1.1,Circle.exp (v.2-1/2)),v.1.toNNReal) := by
  let x := inversePoint p hp i y hy
  exact ((congrArg (physical p hp) (restore_eq p hp i y hy)).trans (tube_read p hp i x)).symm

private theorem target_avoids (p : ℕ) (hp : Odd p) (i : Option Bool) :
    MapsTo planePosition (change p hp i).target ({(0,0)} : Set (ℝ × ℝ))ᶜ := by
  intro y hy H
  let x := inversePoint p hp i y hy
  have h := (target_read p hp i y hy).2.symm
  cases i with
  | none => exact read_avoids p hp none _ false (h.trans H)
  | some u =>
    apply read_avoids p hp (some u) _ u
    apply h.trans
    change (plane u).symm (planePosition y) = cornerPoint u
    exact (plane u).symm_apply_eq.mpr (H.trans (plane_cornerPoint u).symm)

theorem change_symm_smooth (p : ℕ) (hp : Odd p) (i : Option Bool) :
    ContMDiffOn CornerModel (𝓡∂ 3) ∞ (change p hp i).symm (change p hp i).target := by
  let S := (change p hp i).target
  have hv : ContMDiffOn CornerModel 𝓘(ℝ,ℝ × ℝ) ∞ (unflatten i) S :=
    (inverse_smooth i).contMDiffOn.comp planePosition_smooth.contMDiffOn (target_avoids p hp i)
  have ht := contDiff_snd.contMDiff.comp_contMDiffOn hv
  have hs := contDiff_fst.contMDiff.comp_contMDiffOn hv
  have hr : ContMDiffOn CornerModel CornerModel ∞ (restore i) S := by
    refine ((contMDiff_fst.comp contMDiff_fst).contMDiffOn.prodMk ht).prodMk
      (EuclideanHalfSpace.contMDiffOn_normalRay.comp hs ?_)
    intro y hy
    change 0 ≤ (unflatten i y).1
    rw [show (unflatten i y).1 = (read p hp i (inversePoint p hp i y hy)).val.2.val 0 from congrArg Prod.fst (target_read p hp i y hy).2]
    exact (read p hp i (inversePoint p hp i y hy)).val.2.property
  have hf : ContMDiffOn CornerModel (𝓡∂ 3) ∞ (fun w ↦ ((change p hp i).symm w).val) S := by
    apply ((annulusExteriorBank_local p hp).contMDiff.comp_contMDiffOn hr).congr
    intro w hw
    exact ((congrArg (physical p hp) (restore_eq p hp i w hw)).trans
      (tube_read p hp i (inversePoint p hp i w hw))).symm
  exact fun w hw ↦ (ContMDiffWithinAt.subtypeVal_comp_iff (away p hp) _ _ _).mp (hf w hw)

/-- Each of the three named outer charts changes diffeomorphically to the actual
compact exterior bank, with both smooth structures and both markings fixed. -/
def partialDiffeomorph (p : ℕ) (hp : Odd p) (i : Option Bool) :
    PartialDiffeomorph (𝓡∂ 3) CornerModel (away p hp) CornerSpace ∞ where
  toPartialEquiv := (change p hp i).toPartialEquiv
  open_source := (change p hp i).open_source
  open_target := (change p hp i).open_target
  contMDiffOn_toFun := change_smooth p hp i
  contMDiffOn_invFun := change_symm_smooth p hp i

end ExoticS4.KnotBar.Satellite.MarkedSatellite.ExteriorBank
