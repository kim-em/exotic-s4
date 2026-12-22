module

public import ExoticS4.Paper.Manifold.ProductBarThetaSweep
import ExoticS4.Lib.Movie.GraphRounding
import all ExoticS4.Paper.Manifold.ProductBarThetaOuter
import all ExoticS4.Paper.Manifold.ProductBarThetaBand
import all ExoticS4.Paper.Manifold.ProductBarSelf
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Corner coordinates on the bar 45 theta band

In a signed sheet the product of the two longitude coordinates is constant on
each side of the band. Its transverse longitude is constant on the attaching
parallel. Taking these as the two circle coordinates straightens the intersecting
curves simultaneously (X l.1619–1624).
-/

public noncomputable section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

private abbrev torModel := (𝓡 1).prod (𝓡 1)

/-- The corner indexed by its bank and side (X l.1620–1623). -/
def corner (upper right : Bool) : RoundedBoundary := point (edge right, level upper)

private theorem corner_sheet (u r : Bool) : corner u r ∈ signedSheet (sheetSign u) := by
  cases u <;> simpa [corner, level, signedSheet, sheetSign, point, ambient, height]
    using footHeight_pos _ (edge r)

/-- The four centers are distinct even before choosing a rounding radius (X l.1620–1623). -/
theorem corner_injective : Function.Injective (fun p : Bool × Bool => corner p.1 p.2) := by
  rintro ⟨u,r⟩ ⟨v,s⟩ h
  have hp := point_injective h
  cases u <;> cases v <;> cases r <;> cases s <;>
    first | rfl | norm_num [edge, level, Prod.ext_iff] at hp

private def torusShear : (Circle × Circle) ≃ₘ⟮torModel, torModel⟯ (Circle × Circle) where
  toFun q := (q.1 * q.2, q.2)
  invFun q := (q.1 / q.2, q.2)
  left_inv q := Prod.ext (mul_div_cancel_right q.1 q.2) rfl
  right_inv q := Prod.ext (div_mul_cancel q.1 q.2) rfl
  contMDiff_toFun := (contMDiff_fst.mul contMDiff_snd).prodMk contMDiff_snd
  contMDiff_invFun := (contMDiff_fst.div contMDiff_snd).prodMk contMDiff_snd

/-- Product and transverse longitude on either bank (X l.1620–1623). -/
def cornerCoordinates (u : Bool) (p : RoundedBoundary) : Circle × Circle :=
  torusShear (selfAxes u p.val.val.1)

private theorem cornerCoordinates_eq (u : Bool) (p : RoundedBoundary) :
    cornerCoordinates u p = (p.val.val.1.1 * p.val.val.1.2,
      if u then p.val.val.1.2 else p.val.val.1.1) := by
  cases u
  · exact Prod.ext (mul_comm _ _) rfl
  · rfl

/-- Angular parametrization of an attaching parallel (X l.1620–1623). -/
def bankCircle (upper : Bool) (z : Circle) : RoundedBoundary := bank upper z

/-- On a bank the first coordinate is exactly its angular parameter, while the second
is fixed on the entire attaching parallel (X l.1620–1623). -/
theorem bank_coordinates (u : Bool) (z : Circle) :
    cornerCoordinates u (bankCircle u z) =
      (z, if u then attachmentParallel else attachmentParallel⁻¹) := by
  unfold bankCircle
  rw [cornerCoordinates_eq, bank_torus]
  cases u <;> simp [offset, mul_comm, mul_assoc]

/-- On an entire side the first coordinate is fixed, including across the change
of sheet at height zero (X l.1620–1623). -/
private theorem band_product_coordinate (u : Bool) (s : Width) (t : I) :
    (cornerCoordinates u (point (s,t))).1 = phase s ^ 2 := by
  rw [cornerCoordinates_eq]
  change phase s * direction _ * (phase s * (direction _)⁻¹) = _
  simp only [mul_mul_mul_comm (phase s) (direction _) (phase s), mul_inv_cancel, mul_one, pow_two]

/-- The entire side through a corner has that corner's first coordinate (X l.1620–1623). -/
theorem side_coordinates (u r : Bool) (t : I) :
    (cornerCoordinates u (point (⟨if r then 1/16 else -(1/16), by cases r <;> norm_num⟩,t))).1 =
      (cornerCoordinates u (corner u r)).1 :=
  (band_product_coordinate _ _ _).trans (band_product_coordinate _ _ _).symm

/-- The longitude equations at each of the four corners are independent smooth circle
coordinates on the actual surface (X l.1620–1623). -/
theorem cornerCoordinates_local (u r : Bool) :
    IsLocalDiffeomorphAt (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ (cornerCoordinates u) (corner u r) := by
  let S := signedSheet (sheetSign u)
  let x : S := ⟨corner u r, corner_sheet u r⟩
  let D := signedSheetDiffeomorph _ (sheetSign_sq u)
  let L := D.toPartialDiffeomorph.liftOpens ⟨x⟩
  have hs : L.source = S := by
    rw [PartialDiffeomorph.liftOpens_source]
    exact Subtype.coe_image_univ _
  have hloc := (L.isLocalDiffeomorphAt _ _ _ (x := corner u r) (hs ▸ x.property)).comp
    torModel (Circle × Circle) (((selfAxes u).trans torusShear).isLocalDiffeomorph _)
  apply hloc.congr_of_eventuallyEq
  filter_upwards [S.isOpen.mem_nhds x.property] with q hq
  exact congrArg ((selfAxes u).trans torusShear)
    ((D.toPartialDiffeomorph.liftOpens_apply_coe ⟨q,hq⟩).symm)

private theorem corner_mem_outer (u r : Bool) : corner u r ∈ range outerCuff := by
  rw [outerCuff_range]
  cases r
  · exact Or.inl (Or.inl (Or.inr ⟨level u, rfl⟩))
  · exact Or.inr ⟨level u, rfl⟩

/-- Closed portions of the original two smooth cuff collars (X l.1620–1623). -/
def closedSelfCollar (b : Bool) (δ : ℝ) : Set RoundedBoundary :=
  selfCuffCollar b '' (univ ×ˢ Icc (-δ) δ)

private theorem closedSelfCollar_closed (b : Bool) (δ : ℝ) : IsClosed (closedSelfCollar b δ) :=
  ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    ((selfCuffCollar b).toOpenPartialHomeomorph.continuousOn.mono
      (fun q _ => selfCuffCollar_source b ▸ mem_univ q))).isClosed

private theorem exists_protectedCollars :
    ∃ δ : Bool → ℝ, (∀ b, 0 < δ b) ∧
      ∀ b, Disjoint (range outerCuff) (closedSelfCollar b (δ b)) := by
  choose ε hε h using selfCollar_avoids_outer
  refine ⟨fun b => ε b / 2, fun b => half_pos (hε b), fun b => disjoint_left.mpr ?_⟩
  rintro _ hq ⟨⟨z,s⟩, ⟨-, hs⟩, rfl⟩
  exact h b z s ((abs_le.mpr hs).trans_lt (half_lt_self (hε b))) hq

/-- Pairwise disjoint open corner neighborhoods avoid two *closed* positive-width
self collars. The choice of both collar widths precedes shrinking any of the
four neighborhoods (X l.1619–1624). -/
theorem exists_corner_neighborhoods :
    ∃ (δ : Bool → ℝ) (U : Bool × Bool → TopologicalSpace.Opens RoundedBoundary),
      (∀ b, 0 < δ b) ∧ (∀ p, corner p.1 p.2 ∈ U p) ∧
      (Pairwise fun p q => Disjoint (U p : Set RoundedBoundary) (U q)) ∧
      ∀ p b, Disjoint (U p : Set RoundedBoundary) (closedSelfCollar b (δ b)) := by
  obtain ⟨δ, hδ, havoid⟩ := exists_protectedCollars
  let c (p : Bool × Bool) := corner p.1 p.2
  obtain ⟨V, hV, hsep⟩ := (finite_range c).t2_separation
  let K := closedSelfCollar true (δ true) ∪ closedSelfCollar false (δ false)
  have hK : IsClosed K := (closedSelfCollar_closed _ _).union (closedSelfCollar_closed _ _)
  refine ⟨δ, fun p => ⟨V (c p) ∩ Kᶜ, (hV _).2.inter hK.isOpen_compl⟩, hδ, fun p =>
    ⟨(hV _).1, ?_⟩, fun p q hpq => ?_, fun p b => ?_⟩
  · exact fun hk => hk.elim (disjoint_left.mp (havoid true) (corner_mem_outer _ _))
      (disjoint_left.mp (havoid false) (corner_mem_outer _ _))
  · exact (hsep (mem_range_self p) (mem_range_self q) (corner_injective.ne hpq)).mono
      inter_subset_left inter_subset_left
  · exact disjoint_left.mpr fun x hx hx' => hx.2 (by
      cases b <;> [exact Or.inr hx'; exact Or.inl hx'])

private def orientedAngle (a : ℝ) (forward : Bool) : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toFun x := if forward then a + x else a - x
  invFun y := if forward then y - a else a - y
  left_inv x := by cases forward <;> simp
  right_inv y := by cases forward <;> simp
  contMDiff_toFun := by cases forward <;> simp <;> apply ContDiff.contMDiff <;> fun_prop
  contMDiff_invFun := by cases forward <;> simp <;> apply ContDiff.contMDiff <;> fun_prop

private def circleAngle (z : Circle) (forward : Bool) (t : ℝ) : Circle :=
  Circle.exp (orientedAngle (Complex.arg z) forward t)

private theorem circleAngle_local (z : Circle) (b : Bool) :
    IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡 1) ∞ (circleAngle z b) 0 :=
  ((orientedAngle (Complex.arg z) b).isLocalDiffeomorph 0).comp (𝓡 1) Circle
    (TauCeti.isLocalDiffeomorphAt_circleExp _)

private theorem circleAngle_zero (z : Circle) (b : Bool) : circleAngle z b 0 = z := by
  change Circle.exp (if b then Complex.arg z + 0 else Complex.arg z - 0) = z
  simp [Circle.exp_arg]

private abbrev planeModel := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)

/-- Exponentiate physical angular offsets from the indicated corner. The first
positive axis goes out along the surviving bank. The second positive axis
points down the side on the upper sheet and up the side on the lower one
(X l.1620–1623). -/
def cornerAngles (u r : Bool) : ℝ × ℝ → Circle × Circle :=
  let z := cornerCoordinates u (corner u r)
  Prod.map (circleAngle z.1 r) (circleAngle z.2 u)

private theorem cornerAngles_zero (u r : Bool) :
    cornerAngles u r (0,0) = cornerCoordinates u (corner u r) :=
  Prod.ext (circleAngle_zero _ _) (circleAngle_zero _ _)

private theorem angles_local (u r : Bool) :
    IsLocalDiffeomorphAt planeModel torModel ∞ (cornerAngles u r) (0,0) :=
  (circleAngle_local _ _).prodMap (circleAngle_local _ _)

/-- Any prescribed open neighborhood of the physical corner admits a smooth
parametrization by its two oriented angular offsets (X l.1620–1623). -/
theorem exists_corner_chart (u r : Bool) (U : TopologicalSpace.Opens RoundedBoundary)
    (hU : corner u r ∈ U) :
    ∃ e : PartialDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) (ℝ × ℝ) RoundedBoundary ∞,
      (0,0) ∈ e.source ∧ e (0,0) = corner u r ∧ e.target ⊆ U ∧
      ∀ z ∈ e.source, cornerCoordinates u (e z) = cornerAngles u r z := by
  obtain ⟨d, hd, hsub, he⟩ := (cornerCoordinates_local u r).exists_partialDiffeomorph_eqOn
    (U.isOpen.mem_nhds hU)
  obtain ⟨a, ha, haf⟩ := angles_local u r
  have h0 : a (0,0) = d (corner u r) := (haf ha).symm.trans ((cornerAngles_zero u r).trans (he hd))
  let e := a.trans d.symm
  refine ⟨e, ⟨ha, show a (0,0) ∈ d.target from h0 ▸ d.map_source hd⟩, ?_, fun z hz => hsub hz.1, ?_⟩
  · exact (congrArg d.symm h0).trans (d.left_inv hd)
  · intro z hz
    exact (he (d.symm.map_source hz.2)).trans ((d.right_inv hz.2).trans (haf hz.1).symm)

private abbrev roundedAbs := Movie.roundedCornerProfile 1

/-- Diagonal displacement from the original corner, in oriented bank and side
coordinates. The difference of the two coordinates is the parameter at every point
of the replacement, including the middle of the bend (X l.1620–1623). -/
def roundedOffset (t : ℝ) : ℝ × ℝ :=
  ((roundedAbs t + t) / 2, (roundedAbs t - t) / 2)

theorem roundedOffset_bank {t : ℝ} (ht : 1 ≤ t) : roundedOffset t = (t,0) := by
  have h := Movie.roundedCornerProfile_eq_abs zero_lt_one (ht.trans (le_abs_self t))
  simp [roundedOffset, h, abs_of_nonneg (zero_le_one.trans ht), add_self_div_two]

theorem roundedOffset_side {t : ℝ} (ht : t ≤ -1) : roundedOffset t = (0,-t) := by
  have h : roundedAbs t = -t := by
    rw [roundedAbs, Movie.roundedCornerProfile_eq_abs zero_lt_one (by linarith [neg_le_abs t]),
      abs_of_nonpos (by linarith)]
  exact Prod.ext (by simp [roundedOffset, h]) (by dsimp [roundedOffset]; rw [h]; ring)

/-- The replacement leaves both straight rays strictly inside the rounding interval
(X l.1620–1623). -/
theorem roundedOffset_pos {t : ℝ} (ht : |t| < 1) :
    0 < (roundedOffset t).1 ∧ 0 < (roundedOffset t).2 := by
  have ht' : t^2 < 1 := by nlinarith [sq_lt_sq' (abs_lt.mp ht).1 (abs_lt.mp ht).2]
  have hb := Real.smoothTransition.pos_of_pos (sub_pos.mpr ht')
  have hs : roundedAbs t ^ 2 = t^2 + Real.smoothTransition (1-t^2) := by
    simp [roundedAbs, Movie.roundedCornerProfile, Real.sq_sqrt (by positivity :
      0 ≤ t^2 + Real.smoothTransition (1-t^2))]
  have h : |t| < roundedAbs t := by
    nlinarith [sq_abs t, abs_nonneg t,
      show 0 ≤ roundedAbs t from Real.sqrt_nonneg _]
  constructor <;> dsimp [roundedOffset] <;> linarith [le_abs_self t, neg_le_abs t]

private theorem offset_difference (t : ℝ) : (roundedOffset t).1 - (roundedOffset t).2 = t := by
  dsimp [roundedOffset]; ring

private theorem roundedAbs_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ roundedAbs :=
  (Movie.contDiff_roundedCornerProfile zero_lt_one).contMDiff

private def roundStrip : (ℝ × ℝ) ≃ₘ⟮planeModel, planeModel⟯ (ℝ × ℝ) where
  toFun p := ((roundedOffset p.1).1 + p.2, (roundedOffset p.1).2 + p.2)
  invFun q := (q.1 - q.2, q.1 - (roundedOffset (q.1 - q.2)).1)
  left_inv p := by simp [offset_difference]
  right_inv q := Prod.ext (by simp) (by linarith [offset_difference (q.1 - q.2)])
  contMDiff_toFun := (((roundedAbs_smooth.comp contMDiff_fst).add
    contMDiff_fst).div_const 2 |>.add contMDiff_snd).prodMk
      (((roundedAbs_smooth.comp contMDiff_fst).sub contMDiff_fst).div_const 2
        |>.add contMDiff_snd)
  contMDiff_invFun := (contMDiff_fst.sub contMDiff_snd).prodMk
    (contMDiff_fst.sub (((roundedAbs_smooth.comp (contMDiff_fst.sub contMDiff_snd)).add
      (contMDiff_fst.sub contMDiff_snd)).div_const 2))

private def dilate (a : ℝ) (ha : 0 < a) : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toFun t := a * t
  invFun t := t / a
  left_inv t := by field_simp
  right_inv t := by field_simp
  contMDiff_toFun := contMDiff_const.mul contMDiff_id
  contMDiff_invFun := contMDiff_id.div_const _

private def scaledStrip (a : ℝ) (ha : 0 < a) :=
  roundStrip.trans ((dilate a ha).prodCongr (dilate a ha))

private def patchRectangle : Set (ℝ × ℝ) := Icc (-2) 2 ×ˢ Icc (-1) 1

private theorem exists_scale {O : Set (ℝ × ℝ)} (ho : IsOpen O) (h₀ : (0,0) ∈ O) :
    ∃ (a : ℝ) (ha : 0 < a), MapsTo (scaledStrip a ha) patchRectangle O := by
  let f (z : ℝ × (ℝ × ℝ)) : ℝ × ℝ := (z.1 * (roundStrip z.2).1, z.1 * (roundStrip z.2).2)
  have hc : Continuous f := ((continuous_fst.mul (continuous_fst.comp
    (roundStrip.continuous.comp continuous_snd))).prodMk (continuous_fst.mul
      (continuous_snd.comp (roundStrip.continuous.comp continuous_snd))))
  have hsub : ({0} : Set ℝ) ×ˢ patchRectangle ⊆ f ⁻¹' O := by
    rintro ⟨x,p⟩ ⟨rfl : x = 0, -⟩
    simpa [f] using h₀
  obtain ⟨U,V,hU,-,hu,hv,huv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc.prod isCompact_Icc) (ho.preimage hc) hsub
  obtain ⟨a,ha,hball⟩ := Metric.isOpen_iff.mp hU 0 (hu (mem_singleton 0))
  have hm : a / 2 ∈ U := hball (by simpa [Real.dist_eq, abs_of_pos ha] using half_lt_self ha)
  exact ⟨a / 2, half_pos ha, fun p hp => huv (show (a/2,p) ∈ U ×ˢ V from ⟨hm, hv hp⟩)⟩

/-- In every prescribed neighborhood of each actual corner there is an open smooth
strip about the rounded arc. It contains a whole closed rectangle in its domain.
The two end intervals agree with the bank and side coordinate rays, including the
speed of the angle parameter there (X l.1620–1623). -/
theorem exists_roundedCornerStrip (u r : Bool) (U : TopologicalSpace.Opens RoundedBoundary)
    (hU : corner u r ∈ U) :
    ∃ (a : ℝ) (e : PartialDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2)
        (ℝ × ℝ) RoundedBoundary ∞), 0 < a ∧
      Icc (-2 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1 ⊆ e.source ∧ e.target ⊆ U ∧
      (∀ t ∈ Icc (-2 : ℝ) 2, cornerCoordinates u (e (t,0)) =
        cornerAngles u r (a * (roundedOffset t).1, a * (roundedOffset t).2)) ∧
      (∀ t ∈ Icc (1 : ℝ) 2, cornerCoordinates u (e (t,0)) = cornerAngles u r (a*t,0)) ∧
      (∀ t ∈ Icc (-2 : ℝ) (-1), cornerCoordinates u (e (t,0)) = cornerAngles u r (0,a*(-t))) := by
  obtain ⟨d, hd, -, hU', hang⟩ := exists_corner_chart u r U hU
  obtain ⟨a, ha, hscale⟩ := exists_scale d.open_source hd
  let e := (scaledStrip a ha).toPartialDiffeomorph.trans d
  have hrect : patchRectangle ⊆ e.source := fun p hp => ⟨mem_univ _, hscale hp⟩
  have hc (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) 2) :
      cornerCoordinates u (e (t,0)) = cornerAngles u r
        (a * (roundedOffset t).1, a * (roundedOffset t).2) := by
    have hmem : (t,0) ∈ patchRectangle := ⟨ht, by constructor <;> norm_num⟩
    apply (hang _ (hscale hmem)).trans
    change cornerAngles u r (a * (_ + 0), a * (_ + 0)) = _
    simp
  refine ⟨a,e,ha,hrect,fun p hp => hU' hp.1,hc,fun t ht => ?_,fun t ht => ?_⟩
  · simpa [roundedOffset_bank ht.1] using hc t ⟨by linarith [ht.1],ht.2⟩
  · simpa [roundedOffset_side ht.2] using hc t ⟨ht.1,by linarith [ht.2]⟩

/-- All four rounded arcs have disjoint smooth strips at once, relative to the two
original self collars. Each strip retains the exact angular parameter on both of
its straight end intervals (X l.1619–1624). -/
theorem exists_four_roundedCornerStrips :
    ∃ (δ : Bool → ℝ) (a : Bool × Bool → ℝ)
      (e : Bool × Bool → PartialDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2)
        (ℝ × ℝ) RoundedBoundary ∞),
      (∀ b, 0 < δ b) ∧ (Pairwise fun p q => Disjoint (e p).target (e q).target) ∧
      (∀ p b, Disjoint (e p).target (closedSelfCollar b (δ b))) ∧
      ∀ p, 0 < a p ∧ Icc (-2 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1 ⊆ (e p).source ∧
        (∀ t ∈ Icc (-2 : ℝ) 2, cornerCoordinates p.1 (e p (t,0)) =
          cornerAngles p.1 p.2 (a p * (roundedOffset t).1, a p * (roundedOffset t).2)) ∧
        (∀ t ∈ Icc (1 : ℝ) 2, cornerCoordinates p.1 (e p (t,0)) =
          cornerAngles p.1 p.2 (a p * t, 0)) ∧
        (∀ t ∈ Icc (-2 : ℝ) (-1), cornerCoordinates p.1 (e p (t,0)) =
          cornerAngles p.1 p.2 (0, a p * (-t))) := by
  obtain ⟨δ,U,hδ,hc,hd,hself⟩ := exists_corner_neighborhoods
  choose a e ha hrect hsub hprofile hbank hside using
    fun p : Bool × Bool => exists_roundedCornerStrip p.1 p.2 (U p) (hc p)
  exact ⟨δ,a,e,hδ,fun p q hpq => (hd hpq).mono (hsub p) (hsub q),
    fun p b => (hself p b).mono_left (hsub p),
    fun p => ⟨ha p,hrect p,hprofile p,hbank p,hside p⟩⟩

end ExoticS4.KnotBar.ProductBar.ThetaBand
