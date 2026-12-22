/-
The two self annuli of the rounded product-bar boundary.
-/
module

public import ExoticS4.Paper.Manifold.ProductBarExternal
public import ExoticS4.Paper.Manifold.ProductBarCut

-- Compute the source and target of a full-domain diffeomorphism viewed as a partial one.
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# The self annuli of the rounded product bar

The first self circle is the horizontal cutting circle on the positive-height sheet,
and the second is the vertical cutting circle on the negative-height sheet
(X l.626–632, l.650–656). In the direction transverse to a self circle we restrict
to the arc where the real part is greater than `1/2`. This keeps both self collars
disjoint from the external collar.
-/

public section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

private def selfArc : Opens Circle :=
  ⟨{u | 1 / 2 < (u : ℂ).re}, isOpen_lt continuous_const
    (Complex.continuous_re.comp continuous_subtypeVal)⟩

private theorem mem_selfArc (u : Circle) :
    u ∈ selfArc ↔ |Complex.arg (u : ℂ)| < Real.pi / 3 := by
  have hcos : Real.cos |Complex.arg (u : ℂ)| = (u : ℂ).re := by
    rw [Real.cos_abs, Complex.cos_arg (Circle.coe_ne_zero u), Circle.norm_coe, div_one]
  have harg : |Complex.arg (u : ℂ)| ≤ Real.pi :=
    (abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩)
  change 1 / 2 < (u : ℂ).re ↔ _
  rw [← hcos, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos.lt_iff_gt
    ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨abs_nonneg _, harg⟩

private def selfArcChart :
    selfArc ≃ₘ⟮𝓡 1, 𝓘(ℝ, ℝ)⟯ externalHeightInterval where
  toFun u := ⟨Complex.arg (u.val : ℂ) / (Real.pi / 3), by
    have hp : 0 < Real.pi / 3 := by positivity
    have h := abs_lt.mp ((mem_selfArc u.val).mp u.property)
    exact ⟨(lt_div_iff₀ hp).mpr (by simpa using h.1), (div_lt_iff₀ hp).mpr (by simpa using h.2)⟩⟩
  invFun t := ⟨Circle.exp ((Real.pi / 3) * t.val), by
    apply (mem_selfArc _).mpr
    have ht : |(Real.pi / 3) * t.val| < Real.pi / 3 := by
      rw [abs_mul, abs_of_pos (show 0 < Real.pi / 3 by positivity)]
      exact mul_lt_of_lt_one_right (by positivity) (abs_lt.mpr t.property)
    rw [Circle.arg_exp (by linarith [(abs_lt.mp ht).1, Real.pi_pos])
      (by linarith [(abs_lt.mp ht).2, Real.pi_pos])]
    exact ht⟩
  left_inv u := by
    apply Subtype.ext
    change Circle.exp (Real.pi / 3 * (Complex.arg (u.val : ℂ) / (Real.pi / 3))) = u.val
    rw [show Real.pi / 3 * (Complex.arg (u.val : ℂ) / (Real.pi / 3)) =
      Complex.arg (u.val : ℂ) by field_simp [Real.pi_ne_zero], Circle.exp_arg]
  right_inv t := by
    apply Subtype.ext
    change Complex.arg (Circle.exp ((Real.pi / 3) * t.val) : ℂ) / (Real.pi / 3) = t.val
    have ht : |(Real.pi / 3) * t.val| < Real.pi / 3 := by
      rw [abs_mul, abs_of_pos (show 0 < Real.pi / 3 by positivity)]
      exact mul_lt_of_lt_one_right (by positivity) (abs_lt.mpr t.property)
    rw [Circle.arg_exp (by linarith [(abs_lt.mp ht).1, Real.pi_pos])
      (by linarith [(abs_lt.mp ht).2, Real.pi_pos])]
    field_simp [Real.pi_ne_zero]
  contMDiff_toFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff externalHeightInterval _).mp
    have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun u : selfArc ↦ Complex.arg (u.val : ℂ)) := by
      intro u
      have h : |Complex.arg (u.val : ℂ)| < Real.pi := by
        linarith [(mem_selfArc u.val).mp u.property, Real.pi_pos]
      exact (TauCeti.contMDiffAt_circle_arg h).comp u contMDiff_subtypeVal.contMDiffAt
    exact hc.div_const _
  contMDiff_invFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff selfArc _).mp
    exact contMDiff_circleExp.comp ((contMDiff_const (c := Real.pi / 3)).mul contMDiff_subtypeVal)

/-- The horizontal self circle lies on the positive sheet, the vertical one on the negative sheet. -/
@[expose] def sheetSign (horizontal : Bool) : ℝ := if horizontal then 1 else -1

theorem sheetSign_sq (horizontal : Bool) : sheetSign horizontal ^ 2 = 1 := by
  cases horizontal <;> norm_num [sheetSign]

/-- Put the coordinate along the self circle first and its transverse coordinate second. -/
@[expose] def selfAxes (horizontal : Bool) :
    (Circle × Circle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) :=
  if horizontal then Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) _ ∞
  else Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞

private theorem coordRadius (horizontal : Bool) (q : Circle × Circle) :
    torusRadiusSq (selfAxes horizontal q) = torusRadiusSq q := by
  cases horizontal <;> simp [selfAxes, torusRadiusSq]; ring

private theorem coordRadius_symm (horizontal : Bool) (q : Circle × Circle) :
    torusRadiusSq ((selfAxes horizontal).symm q) = torusRadiusSq q := by
  rw [← coordRadius horizontal ((selfAxes horizontal).symm q), Diffeomorph.apply_symm_apply]

private theorem coordRadius_gt (q : Circle × selfArc) :
    3 / 2 < torusRadiusSq (q.1, q.2.val) := by
  have h₁ := (abs_le.mp (Complex.abs_re_le_norm (q.1 : ℂ))).1
  have h₂ : 1 / 2 < (q.2.val : ℂ).re := q.2.property
  rw [Circle.norm_coe] at h₁
  unfold torusRadiusSq
  linarith

private instance roundedBoundary_isManifold : IsManifold (𝓡 2) ∞ RoundedBoundary :=
  TauCeti.isManifold_boundary roundedCore

/-- The open annulus of the horizontal self cuff on the positive sheet, or the vertical
self cuff on the negative sheet (X l.626–632, l.650–656). -/
def selfStrip (horizontal : Bool) : Opens RoundedBoundary :=
  signedSheet (sheetSign horizontal) ⊓
    selfArc.comap ⟨fun p ↦ (selfAxes horizontal p.val.val.1).2, by fun_prop⟩

private def selfFoot (horizontal : Bool) (q : Circle × selfArc) : cutTorus :=
  ⟨(selfAxes horizontal).symm (q.1, q.2.val), by
    change 1 / 2 < torusRadiusSq ((selfAxes horizontal).symm (q.1, q.2.val))
    rw [coordRadius_symm]
    exact (by norm_num : (1 / 2 : ℝ) < 3 / 2).trans (coordRadius_gt q)⟩

private def toSelfStrip (horizontal : Bool) (q : Circle × selfArc) : selfStrip horizontal :=
  let p := (signedSheetDiffeomorph _ (sheetSign_sq horizontal)).symm (selfFoot horizontal q)
  ⟨p.val, p.property, by
    change (selfAxes horizontal p.val.val.val.1).2 ∈ selfArc
    have h := congrArg Prod.fst
      (signedSheetDiffeomorph_symm_apply_val _ (sheetSign_sq horizontal) (selfFoot horizontal q))
    rw [show p.val.val.val.1 = (selfFoot horizontal q).val from h]
    exact (show (selfAxes horizontal ((selfAxes horizontal).symm (q.1, q.2.val))).2 ∈ selfArc
      by rw [Diffeomorph.apply_symm_apply]; exact q.2.property)⟩

private def selfDirection (horizontal : Bool) (p : selfStrip horizontal) : Circle × selfArc :=
  let q := selfAxes horizontal p.val.val.val.1
  (q.1, ⟨q.2, p.property.2⟩)

private def rawSelfStripChart (horizontal : Bool) :
    selfStrip horizontal ≃ₘ⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × selfArc) where
  toFun := selfDirection horizontal
  invFun := toSelfStrip horizontal
  left_inv p := by
    let u : signedSheet (sheetSign horizontal) := ⟨p.val, p.property.1⟩
    have he : selfFoot horizontal (selfDirection horizontal p) =
        signedSheetDiffeomorph _ (sheetSign_sq horizontal) u := by
      apply Subtype.ext
      simp [selfFoot, selfDirection, u]
    apply Subtype.ext
    change ((signedSheetDiffeomorph _ (sheetSign_sq horizontal)).symm
      (selfFoot horizontal (selfDirection horizontal p))).val = p.val
    rw [he, Diffeomorph.symm_apply_apply]
  right_inv q := by
    have he := congrArg Prod.fst
      (signedSheetDiffeomorph_symm_apply_val _ (sheetSign_sq horizontal) (selfFoot horizontal q))
    change (toSelfStrip horizontal q).val.val.val.1 = (selfFoot horizontal q).val at he
    change ((selfAxes horizontal (toSelfStrip horizontal q).val.val.val.1).1,
      ⟨(selfAxes horizontal (toSelfStrip horizontal q).val.val.val.1).2, _⟩) = q
    apply Prod.ext
    · simp [he, selfFoot]
    · apply Subtype.ext
      simp [he, selfFoot]
  contMDiff_toFun := by
    have hv : ContMDiff (𝓡 2) ambientModel ∞ (fun p : selfStrip horizontal ↦ p.val.val.val) :=
      ((roundedBoundary_contMDiff_iff_ambient (id : RoundedBoundary → RoundedBoundary)).mp
        contMDiff_id).comp contMDiff_subtypeVal
    have h := (selfAxes horizontal).contMDiff.comp (contMDiff_fst.comp hv)
    exact (contMDiff_fst.comp h).prodMk
      ((TauCeti.ContMDiff.subtypeVal_comp_iff selfArc _).mp (contMDiff_snd.comp h))
  contMDiff_invFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff (selfStrip horizontal) _).mp
    have hf : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (selfFoot horizontal) :=
      (TauCeti.ContMDiff.subtypeVal_comp_iff cutTorus _).mp
        ((selfAxes horizontal).symm.contMDiff.comp
          (contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd)))
    change ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ (fun q ↦ (toSelfStrip horizontal q).val)
    have h := (signedSheetDiffeomorph _ (sheetSign_sq horizontal)).symm.contMDiff.comp hf
    exact (contMDiff_subtypeVal.comp h).congr (fun _ ↦ rfl)

/-- The smooth annulus about an actual self cuff (X l.626–632 and l.650–656). -/
def selfStripDiffeomorph (horizontal : Bool) :
    selfStrip horizontal ≃ₘ⟮𝓡 2, (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ (Circle × ℝ) :=
  let normal : selfArc ≃ₘ⟮𝓡 1, 𝓘(ℝ, ℝ)⟯ ℝ := selfArcChart.trans externalHeightDiffeomorph.symm
  let chart : (Circle × selfArc) ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ (Circle × ℝ) :=
    { toEquiv := (Equiv.refl Circle).prodCongr normal.toEquiv
      contMDiff_toFun := contMDiff_fst.prodMk (normal.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk (normal.symm.contMDiff.comp contMDiff_snd) }
  (rawSelfStripChart horizontal).trans chart

/-- The full annular neighborhood of an actual self cuff in the rounded boundary. -/
def selfCuffCollar (horizontal : Bool) :
    PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) (Circle × ℝ) RoundedBoundary ∞ :=
  (selfStripDiffeomorph horizontal).symm.toPartialDiffeomorph.trans
    (PartialDiffeomorph.subtypeVal _ ∞ (selfStrip horizontal)
      ⟨(selfStripDiffeomorph horizontal).symm (1, 0)⟩)

@[simp] theorem selfCuffCollar_source (horizontal : Bool) :
    (selfCuffCollar horizontal).source = univ := by
  rw [selfCuffCollar, PartialDiffeomorph.trans_source]
  simp [Diffeomorph.toPartialDiffeomorph]

@[simp] theorem selfCuffCollar_target (horizontal : Bool) :
    (selfCuffCollar horizontal).target = selfStrip horizontal := by
  rw [selfCuffCollar, PartialDiffeomorph.trans_target]
  simp [Diffeomorph.toPartialDiffeomorph]

/-- The central circle of a self annulus, continuously parametrized by the circle factor. -/
def selfCuff (horizontal : Bool) : C(Circle, RoundedBoundary) where
  toFun u := ((selfStripDiffeomorph horizontal).symm (u, 0)).val
  continuous_toFun := continuous_subtypeVal.comp
    ((selfStripDiffeomorph horizontal).symm.continuous.comp
      (continuous_id.prodMk continuous_const))

/-- A self circle is embedded in the rounded boundary. -/
theorem selfCuff_isEmbedding (horizontal : Bool) : IsEmbedding (selfCuff horizontal) :=
  IsEmbedding.subtypeVal.comp
    ((selfStripDiffeomorph horizontal).symm.toHomeomorph.isEmbedding.comp
      (IsEmbedding.of_leftInverse (f := Prod.fst) (g := fun u : Circle ↦ (u, (0 : ℝ)))
        (fun _ ↦ rfl) continuous_fst (continuous_id.prodMk continuous_const)))

/-- A self circle is smoothly parametrized by the circle factor. -/
theorem selfCuff_contMDiff (horizontal : Bool) : ContMDiff (𝓡 1) (𝓡 2) ∞ (selfCuff horizontal) :=
  contMDiff_subtypeVal.comp ((selfStripDiffeomorph horizontal).symm.contMDiff.comp
    (contMDiff_id.prodMk contMDiff_const))

@[simp] theorem selfCuffCollar_zero (horizontal : Bool) (u : Circle) :
    selfCuffCollar horizontal (u, 0) = selfCuff horizontal u := by
  rw [selfCuffCollar, PartialDiffeomorph.coe_trans]
  simp only [Function.comp_apply, PartialDiffeomorph.coe_subtypeVal]
  rfl

private theorem selfArcChart_symm_zero :
    (selfArcChart.symm (externalHeightDiffeomorph 0)).val = 1 := by
  change Circle.exp (Real.pi / 3 * (externalHeightDiffeomorph 0).val) = 1
  simp

/-- At any collar level, the torus projection keeps the longitudinal parameter
and rotates the transverse coordinate by the prescribed angle (X l.626–632). -/
theorem selfCuffCollar_torus (horizontal : Bool) (u : Circle) (s : ℝ) :
    (selfCuffCollar horizontal (u, s)).val.val.1 =
      (selfAxes horizontal).symm
        (u, Circle.exp ((Real.pi / 3) * (externalHeightDiffeomorph s).val)) := by
  let q : Circle × selfArc := (u, selfArcChart.symm (externalHeightDiffeomorph s))
  let f := selfFoot horizontal q
  have hp := congrArg Prod.fst
    (signedSheetDiffeomorph_symm_apply_val _ (sheetSign_sq horizontal) f)
  rw [selfCuffCollar, PartialDiffeomorph.coe_trans]
  simp only [Function.comp_apply, PartialDiffeomorph.coe_subtypeVal]
  change (toSelfStrip horizontal q).val.val.val.1 = _
  exact hp

/-- The self cuff annuli lie outside the radial change near the puncture. -/
theorem selfCuffCollar_radius_gt (horizontal : Bool) (u : Circle) (s : ℝ) :
    3 / 2 < torusRadiusSq (selfCuffCollar horizontal (u, s)).val.val.1 := by
  let p := selfCuffCollar horizontal (u, s)
  have hp : p ∈ (selfStrip horizontal : Set RoundedBoundary) :=
    (selfCuffCollar_target horizontal) ▸ (selfCuffCollar horizontal).map_source (by simp)
  have h := coordRadius_gt (selfDirection horizontal ⟨p, hp⟩)
  change 3 / 2 < torusRadiusSq (selfAxes horizontal p.val.val.1) at h
  rwa [coordRadius] at h

private theorem selfCuff_torus (horizontal : Bool) (u : Circle) :
    (selfCuff horizontal u).val.val.1 = (selfAxes horizontal).symm (u, 1) := by
  let q : Circle × selfArc := (u, selfArcChart.symm (externalHeightDiffeomorph 0))
  change (toSelfStrip horizontal q).val.val.val.1 = _
  have he := congrArg Prod.fst
    (signedSheetDiffeomorph_symm_apply_val _ (sheetSign_sq horizontal) (selfFoot horizontal q))
  change (toSelfStrip horizontal q).val.val.val.1 = (selfFoot horizontal q).val at he
  rw [he]
  change (selfAxes horizontal).symm (u, (selfArcChart.symm (externalHeightDiffeomorph 0)).val) = _
  rw [selfArcChart_symm_zero]

/-- The first self cuff projects to the positively parametrized horizontal cutting circle. -/
theorem selfCuff_horizontal_torus (u : Circle) :
    (selfCuff true u).val.val.1 = (u, 1) := by
  rw [selfCuff_torus]
  rfl

/-- The second self cuff projects to the positively parametrized vertical cutting circle. -/
theorem selfCuff_vertical_torus (u : Circle) :
    (selfCuff false u).val.val.1 = (1, u) := by
  rw [selfCuff_torus]
  rfl

/-- On its sheet, a self cuff is the locus where the transverse torus coordinate is one. -/
theorem mem_range_selfCuff (horizontal : Bool) (p : RoundedBoundary) :
    p ∈ range (selfCuff horizontal) ↔
      p ∈ signedSheet (sheetSign horizontal) ∧ (selfAxes horizontal p.val.val.1).2 = 1 := by
  have hSheet (u : Circle) : selfCuff horizontal u ∈ signedSheet (sheetSign horizontal) :=
    ((selfStripDiffeomorph horizontal).symm (u, 0)).property.1
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨hSheet u, by rw [selfCuff_torus, Diffeomorph.apply_symm_apply]⟩
  · rintro ⟨hp, h⟩
    let u := (selfAxes horizontal p.val.val.1).1
    let e := signedSheetDiffeomorph (sheetSign horizontal) (sheetSign_sq horizontal)
    have he : e ⟨selfCuff horizontal u, hSheet u⟩ = e ⟨p, hp⟩ := by
      apply Subtype.ext
      simp only [e, signedSheetDiffeomorph_apply_val]
      rw [selfCuff_torus]
      apply (selfAxes horizontal).injective
      change selfAxes horizontal ((selfAxes horizontal).symm (u, 1)) =
        selfAxes horizontal p.val.val.1
      rw [Diffeomorph.apply_symm_apply]
      exact Prod.ext rfl h.symm
    exact ⟨u, congrArg Subtype.val (e.injective he)⟩

/-- Each of the two sheets is path connected, by its identification with the punctured torus. -/
theorem signedSheet_isPathConnected (sign : ℝ) (hSign : sign ^ 2 = 1) :
    IsPathConnected (signedSheet sign : Set RoundedBoundary) :=
  isPathConnected_iff_pathConnectedSpace.mpr
    ((cutTorusHomeomorph.trans (signedSheetHomeomorph sign hSign).symm).pathConnectedSpace)

/-- The external annulus joins the two path-connected sheets of the rounded boundary. -/
theorem roundedBoundary_pathConnected : PathConnectedSpace RoundedBoundary := by
  let A : Set RoundedBoundary := signedSheet 1
  let B : Set RoundedBoundary := externalStrip
  let C : Set RoundedBoundary := signedSheet (-1)
  have hA : IsPathConnected A := signedSheet_isPathConnected 1 (by norm_num)
  have hB : IsPathConnected B :=
    isPathConnected_iff_pathConnectedSpace.mpr
      externalCollarChart.symm.toHomeomorph.pathConnectedSpace
  have hC : IsPathConnected C := signedSheet_isPathConnected (-1) (by norm_num)
  have hheight (t : externalHeightInterval) :
      (externalStripHomeomorph.symm (1, t)).val.val.val.2 = t.val := by
    rw [← externalStripHomeomorph_height, Homeomorph.apply_symm_apply]
  let pos : externalHeightInterval := ⟨1 / 2, by change -1 < (1 / 2 : ℝ) ∧ _; norm_num⟩
  let neg : externalHeightInterval := ⟨-1 / 2, by change -1 < (-1 / 2 : ℝ) ∧ _; norm_num⟩
  let p := externalStripHomeomorph.symm (1, pos)
  let n := externalStripHomeomorph.symm (1, neg)
  have hp : p.val ∈ A := by
    change 0 < (1 : ℝ) * p.val.val.val.2
    rw [hheight pos]
    norm_num [pos]
  have hn : n.val ∈ C := by
    change 0 < (-1 : ℝ) * n.val.val.val.2
    rw [hheight neg]
    norm_num [neg]
  have hAB := hA.union hB ⟨p.val, hp, p.property⟩
  have hABC := hAB.union hC ⟨n.val, Or.inr n.property, hn⟩
  apply pathConnectedSpace_iff_univ.mpr
  have hcover : A ∪ B ∪ C = univ := by
    apply eq_univ_of_forall
    intro x
    rcases lt_trichotomy x.val.val.2 0 with h | h | h
    · exact Or.inr (by change 0 < (-1 : ℝ) * x.val.val.2; linarith)
    · exact Or.inl (Or.inr (by change x.val.val.2 ∈ Ioo (-1 : ℝ) 1; simp [h]))
    · exact Or.inl (Or.inl (by change 0 < (1 : ℝ) * x.val.val.2; simpa using h))
  exact hcover ▸ hABC

/-- Move a point of a self cuff into the rounded interior by keeping the torus point
and replacing its vertical coordinate by the middle slice (X l.626–632, l.720–721). -/
def selfCuffMiddle (horizontal : Bool) (u : Circle) : roundedInterior :=
  let q := selfFoot horizontal (u, selfArcChart.symm (externalHeightDiffeomorph 0))
  roundedInteriorHomeomorph.symm (q, 0)

private theorem selfCuffMiddle_proj (horizontal : Bool) (u : Circle) :
    (roundedInteriorHomeomorph (selfCuffMiddle horizontal u)).1.val =
      (selfCuff horizontal u).val.val.1 := by
  rw [selfCuff_torus]
  change (roundedInteriorHomeomorph
    (roundedInteriorHomeomorph.symm (selfFoot horizontal
      (u, selfArcChart.symm (externalHeightDiffeomorph 0)), 0))).1.val = _
  rw [Homeomorph.apply_symm_apply]
  change (selfAxes horizontal).symm (u, (selfArcChart.symm (externalHeightDiffeomorph 0)).val) = _
  rw [selfArcChart_symm_zero]

private theorem selfCuffMiddle_second (horizontal : Bool) (u : Circle) :
    (roundedInteriorHomeomorph (selfCuffMiddle horizontal u)).2 = 0 :=
  congrArg Prod.snd (roundedInteriorHomeomorph.apply_symm_apply _)

/-- The positive horizontal self cuff moved into the middle slice is exactly the
based horizontal generator loop of the rounded interior. -/
theorem selfCuffMiddle_horizontal (t : unitInterval) :
    selfCuffMiddle true (Circle.expLoop t) = roundedSliceLoop horizontalLoop t := by
  apply roundedInteriorHomeomorph.injective
  rw [roundedSliceLoop_coords]
  refine Prod.ext (Subtype.ext ?_) (selfCuffMiddle_second _ _)
  rw [selfCuffMiddle_proj, selfCuff_horizontal_torus, cutTorusHomeomorph_horizontal,
    horizontalLoop_val]

/-- The positive vertical self cuff moved into the middle slice is exactly the
based vertical generator loop of the rounded interior. -/
theorem selfCuffMiddle_vertical (t : unitInterval) :
    selfCuffMiddle false (Circle.expLoop t) = roundedSliceLoop verticalLoop t := by
  apply roundedInteriorHomeomorph.injective
  rw [roundedSliceLoop_coords]
  refine Prod.ext (Subtype.ext ?_) (selfCuffMiddle_second _ _)
  rw [selfCuffMiddle_proj, selfCuff_vertical_torus, cutTorusHomeomorph_vertical,
    verticalLoop_val]

/-- The two self annuli lie in opposite sheets. -/
theorem selfStrips_disjoint :
    Disjoint (selfStrip true : Set RoundedBoundary) (selfStrip false : Set RoundedBoundary) :=
  signedSheets_disjoint.mono inter_subset_left inter_subset_left

/-- The self annuli lie entirely outside the external annulus. -/
theorem selfStrip_disjoint_externalStrip (horizontal : Bool) :
    Disjoint (selfStrip horizontal : Set RoundedBoundary)
      (externalStrip : Set RoundedBoundary) := by
  refine disjoint_left.mpr fun p hp he ↦ ?_
  have hr := coordRadius_gt (selfDirection horizontal ⟨p, hp⟩)
  change 3 / 2 < torusRadiusSq (selfAxes horizontal p.val.val.1) at hr
  rw [coordRadius] at hr
  have hq := (Set.ext_iff.mp roundedCore_boundary p.val).mp p.property
  change p.val.val.2 ^ 2 + 1 / 2 - torusRadiusSq p.val.val.1 = 0 at hq
  change p.val.val.2 ∈ Ioo (-1 : ℝ) 1 at he
  have ht := (sq_lt_sq₀ (abs_nonneg (p.val.val.2)) zero_le_one).mpr (abs_lt.mpr he)
  rw [sq_abs] at ht
  linarith

end

end ExoticS4.KnotBar.ProductBar
