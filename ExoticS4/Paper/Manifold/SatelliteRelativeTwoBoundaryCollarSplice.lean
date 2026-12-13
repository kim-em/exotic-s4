import ExoticS4.Paper.Manifold.SatellitePeriodicPositiveJacobianStrip

/-!
# Relative smoothing at the two boundary circles of a cylinder

Apply the relative collar splice separately at signed heights zero and one.
The two splices agree with the identity on the interior overlaps, so they
extend to one smoothly locally invertible comparison with fixed boundary
circles (X, lines 652–656 and 864–883).
-/

open TauCeti Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev LiftPlane := ℝ × ℝ

private theorem id_regularLift (S : Set ℝ) : RegularLift S id where
  smooth := contDiff_id.contDiffOn
  deck x t _ := by simp
  center _ := rfl
  normal_pos _ := by simp [fderiv_id]

private theorem cylinderDescent_id (q : Cylinder) :
    cylinderDescent (id : LiftPlane → LiftPlane) q = q := by
  obtain ⟨p, rfl⟩ := cylinderProjection_surjective q
  exact cylinderDescent_projection (S := univ) (fun x t _ ↦ by simp) p (mem_univ _)

private def translateDepthOne : Cylinder ≃ₘ⟮CylinderModel, CylinderModel⟯ Cylinder :=
  (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr
    (show ℝ ≃ₘ[ℝ] ℝ from
      { (Homeomorph.addRight (1 : ℝ)).toEquiv with
        contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
        contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff })

/-- Interpret the upper lift at signed depth measured from height one and
then return to the original cylinder height (X, lines 652–656 and 864–883). -/
def upperBoundaryDescent (U : LiftPlane → LiftPlane) (q : Cylinder) : Cylinder :=
  let v := cylinderDescent U (q.1, q.2 - 1)
  (v.1, v.2 + 1)

private theorem upperBoundaryDescent_local {U : LiftPlane → LiftPlane} {q : Cylinder}
    (h : IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ (cylinderDescent U) (q.1, q.2 - 1)) :
    IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ (upperBoundaryDescent U) q :=
  ((translateDepthOne.symm.isLocalDiffeomorph q).comp (hg := h)).comp
    (hg := translateDepthOne.isLocalDiffeomorph _)

private theorem upperBoundaryDescent_eq_of_eq {F U : LiftPlane → LiftPlane} {q : Cylinder}
    (h : cylinderDescent F (q.1, q.2 - 1) = cylinderDescent U (q.1, q.2 - 1)) :
    upperBoundaryDescent F q = upperBoundaryDescent U q := by
  unfold upperBoundaryDescent
  rw [h]

private theorem upperBoundaryDescent_id (q : Cylinder) :
    upperBoundaryDescent (id : LiftPlane → LiftPlane) q = q := by
  unfold upperBoundaryDescent
  rw [cylinderDescent_id]
  exact Prod.ext rfl (sub_add_cancel _ _)

open private chooseAngle from
  ExoticS4.Paper.Manifold.SatellitePeriodicSmoothingCylinderDescent

private def upperBoundaryLift (T : LiftPlane → LiftPlane) (p : LiftPlane) : LiftPlane :=
  T (p + (0, -1)) + (0, 1)

private theorem upperBoundaryLift_input (p : LiftPlane) :
    p + ((0, -1) : LiftPlane) = (p.1, p.2 - 1) :=
  Prod.ext (add_zero _) (sub_eq_add_neg ..).symm

private theorem upperBoundaryLift_fderiv (T : LiftPlane → LiftPlane) (p : LiftPlane) :
    fderiv ℝ (upperBoundaryLift T) p = fderiv ℝ T (p.1, p.2 - 1) := by
  unfold upperBoundaryLift
  rw [fderiv_add_const, fderiv_comp_add_right]
  exact congrArg (fderiv ℝ T) (upperBoundaryLift_input p)

private theorem upperBoundaryLift_smoothAt {T : LiftPlane → LiftPlane} {p : LiftPlane}
    (h : ContDiffAt ℝ ∞ T (p.1, p.2 - 1)) :
    ContDiffAt ℝ ∞ (upperBoundaryLift T) p := by
  exact (((upperBoundaryLift_input p).symm ▸ h).comp p
    (contDiffAt_id.add contDiffAt_const)).add contDiffAt_const

private theorem upperBoundaryLift_projection {S : Set ℝ} {T : LiftPlane → LiftPlane}
    (hdeck : ∀ x t, t ∈ S → T (x + 1, t) = T (x, t) + (1, 0))
    (p : LiftPlane) (hp : p.2 - 1 ∈ S) :
    cylinderProjection (upperBoundaryLift T p) = upperBoundaryDescent T (cylinderProjection p) := by
  unfold upperBoundaryLift upperBoundaryDescent
  rw [upperBoundaryLift_input, show ((cylinderProjection p).1, (cylinderProjection p).2 - 1) =
      cylinderProjection (p.1, p.2 - 1) from rfl, cylinderDescent_projection hdeck _ hp]
  exact Prod.ext (by simp [cylinderProjection]) rfl

private theorem cylinderDescent_center {S : Set ℝ} {F : LiftPlane → LiftPlane}
    {a c d : ℝ} (ha : 0 < a) (had : 2 * a < d)
    (hs : Ioo (-d) d ⊆ S)
    (hdeck : ∀ x t, t ∈ S → F (x + 1, t) = F (x, t) + (1, 0))
    (hm : ∀ x t, |t| ≤ a → F (x, t) = (x, c * t))
    (q : Cylinder) (hq : |q.2| ≤ a) : cylinderDescent F q = (q.1, c * q.2) := by
  obtain ⟨p, rfl⟩ := cylinderProjection_surjective q
  exact (cylinderDescent_projection hdeck p (hs (abs_lt.mp (hq.trans_lt (by linarith))))).trans
    (congrArg cylinderProjection (hm p.1 p.2 hq))

open private X J exists_uniform_jacobianBound depthMap jacobianBound kbound klarge kc
  central_branch far_branch local_branch branch_smoothAt kmono inj_of_jac
  from ExoticS4.Paper.Manifold.SatelliteNontriangularLiftSmoothing in
/-- The nontriangular smoothing has positive angular partial on the smaller strip,
as required for the periodic strip embedding (X, lines 652–656 and 864–883). -/
private theorem exists_nontriangular_smoothing_with_angular {S : Set ℝ} (hS : IsOpen S) (h₀ : (0 : ℝ) ∈ S)
    {L U : LiftPlane → LiftPlane} (hl : RegularLift S L) (hu : RegularLift S U)
    {R : ℝ} (hR : 0 < R) :
    ∃ (F : LiftPlane → LiftPlane) (c a d : ℝ), 0 < a ∧ 2*a < d ∧ d < R ∧ Ioo (-d) d ⊆ S ∧
      ContDiffOn ℝ ∞ F (Prod.snd ⁻¹' S) ∧
      (∀ x t, |t| ≤ a → F (x,t) = (x,c*t)) ∧
      (∀ x t, t ≤ -(2*a) → F (x,t) = L (x,t)) ∧ (∀ x t, 2*a ≤ t → F (x,t) = U (x,t)) ∧
      (∀ x t, t ∈ S → F (x+1,t) = F (x,t)+X) ∧
      ∀ x t, |t| < d → 0 < angularPartial F (x,t) ∧
        0 < jacobian (fderiv ℝ F (x,t)) ∧ IsLocalDiffeomorphAt J J ∞ F (x,t) := by
  obtain ⟨cl,dl,hcl,hdl,hsl,gl⟩ := exists_uniform_jacobianBound hl hS h₀
  obtain ⟨cu,du,hcu,hdu,_,gu⟩ := exists_uniform_jacobianBound hu hS h₀
  let c := min cl cu
  let d := min (min dl du) R / 2
  let a := d/4
  have hc : 0 < c := lt_min hcl hcu
  have hd : 0 < d := half_pos (lt_min (lt_min hdl hdu) hR)
  have hdm : d < min (min dl du) R := half_lt_self (lt_min (lt_min hdl hdu) hR)
  have hdl' := (hdm.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hdu' := (hdm.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have ha : 0 < a := by dsimp [a]; positivity
  have had : 2*a < d := by dsimp [a]; linarith
  have hsub : Ioo (-d) d ⊆ S := fun t ht ↦ hsl ⟨by linarith [ht.1],ht.2.trans hdl'⟩
  let k := compressedDepth a
  let F := spliceLift a c L U
  have maps (t : ℝ) (ht : t ∈ S) : k t ∈ S := by
    rcases lt_or_ge |t| d with hh|hh
    · exact hsub (abs_lt.mp ((kbound a t).trans_lt hh))
    · rwa [show k t = t from klarge ha (had.le.trans hh)]
  have reg (t : ℝ) : RegularLift S (if t < 0 then L else U) := by split <;> assumption
  have sm : ContDiffOn ℝ ∞ F (Prod.snd ⁻¹' S) := fun p hp ↦
    ((branch_smoothAt (reg p.2) hS a c p (maps p.2 hp)).congr_of_eventuallyEq
      (local_branch hl hu ha c p)).contDiffWithinAt
  refine ⟨F,c,a,d,ha,had,hdm.trans_le (min_le_right _ _),hsub,sm,
    fun x t ht ↦ central_branch (reg t).center ha c (x,t) ht,?_,?_,?_,?_⟩
  · intro x t ht
    have hn : t < 0 := by linarith
    change compressLift c k (if t < 0 then L else U) (x,t) = _
    rw [ite_eq_left hn]
    exact far_branch L ha c _ (by simpa [abs_of_neg hn] using neg_le_neg ht)
  · intro x t ht
    have hn : 0 ≤ t := by linarith
    change compressLift c k (if t < 0 then L else U) (x,t) = _
    rw [ite_eq_right hn.not_gt]
    exact far_branch U ha c _ (by simpa [abs_of_nonneg hn] using ht)
  · intro x t ht
    change (if t < 0 then L else U) (x+1,k t) + _ = ((if t < 0 then L else U) (x,k t) + _) + X
    rw [(reg t).deck x (k t) (maps t ht),add_right_comm]
  · intro x t ht
    let T := if t < 0 then L else U
    let p : LiftPlane := (x,t)
    let A := fderiv ℝ T (depthMap k p)
    have hkt := (kbound a t).trans_lt ht
    have hgood : jacobianBound c A := by
      by_cases hn : t < 0
      · have h := gl x (k t) (hkt.trans hdl')
        simpa only [A,depthMap,p,T,ite_eq_left hn] using
          (show jacobianBound c (fderiv ℝ L (x,k t)) from ⟨h.1,
            (mul_le_mul_of_nonneg_right (min_le_left cl cu) h.1.le).trans_lt h.2⟩)
      · have h := gu x (k t) (hkt.trans hdu')
        simpa only [A,depthMap,p,T,ite_eq_right hn] using
          (show jacobianBound c (fderiv ℝ U (x,k t)) from ⟨h.1,
            (mul_le_mul_of_nonneg_right (min_le_right cl cu) h.1.le).trans_lt h.2⟩)
    have he := (local_branch hl hu ha c p).fderiv_eq (𝕜 := ℝ)
    have hT := (reg t).smooth.contDiffAt ((hS.preimage continuous_snd).mem_nhds
      (show depthMap k p ∈ Prod.snd ⁻¹' S from hsub (abs_lt.mp hkt)))
    have hJ : 0 < jacobian (fderiv ℝ F p) := by
      rw [show fderiv ℝ F p = fderiv ℝ (compressLift c k T) p from he,
        compressLift_jacobian ((kc a).differentiable (by simp) t) (hT.differentiableAt (by simp))]
      exact add_pos_of_pos_of_nonneg (mul_pos hc hgood.1)
        (mul_nonneg (kmono a).deriv_nonneg (sub_nonneg.mpr hgood.2.le))
    have hline (z : ℝ) : HasDerivAt (fun x : ℝ ↦ (x, z)) X x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x z)
    have hder₁ : HasDerivAt (fun y ↦ T (y, k t)) (A X) x :=
      (hT.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x (hline (k t))
    have hder₂ : HasDerivAt (fun y ↦ compressLift c k T (y, t)) (A X) x := by
      have h := hder₁.add (hasDerivAt_const x ((0, c * (t - k t)) : LiftPlane))
      rw [add_zero] at h
      exact h
    have hder : HasFDerivAt (compressLift c k T) (fderiv ℝ (compressLift c k T) p) p :=
      ((branch_smoothAt (reg t) hS a c p (hsub (abs_lt.mp hkt))).differentiableAt
        (by simp)).hasFDerivAt
    have hder₃ := hder.comp_hasDerivAt x (hline t)
    have hX : 0 < angularPartial F p := by
      unfold angularPartial
      rw [show fderiv ℝ F p = fderiv ℝ (compressLift c k T) p from he, hder₃.unique hder₂]
      exact hgood.1
    refine ⟨hX,hJ,?_⟩
    apply isLocalDiffeomorphAt_of_injective_mfderiv sm.contMDiffOn (hS.preimage continuous_snd)
      (show p ∈ Prod.snd ⁻¹' S from hsub (abs_lt.mp ht))
      BoundarylessManifold.isInteriorPoint (by simp) _ rfl
    rw [mfderiv_eq_fderiv]
    exact inj_of_jac hJ

/-- Independently prescribed regular collars at heights zero and one extend
to one relative cylinder splice. Both original exterior branches and both
central meridian parametrizations are preserved, and the map is literally
the identity throughout the middle band. The splice embeds a closed band
whose endpoints lie strictly in the exterior agreement regions (X, lines 652–656 and 864–883). -/
theorem exists_two_boundary_cylinder_splice_embedded
    {S₀ S₁ : Set ℝ} (hS₀ : IsOpen S₀) (hS₁ : IsOpen S₁)
    (hz₀ : (0 : ℝ) ∈ S₀) (hz₁ : (0 : ℝ) ∈ S₁)
    {L U : LiftPlane → LiftPlane} (hL : RegularLift S₀ L) (hU : RegularLift S₁ U)
    {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) :
    ∃ (D : Cylinder → Cylinder) (a₀ a₁ d₀ d₁ : ℝ),
      0 < a₀ ∧ 0 < a₁ ∧ 2 * a₀ < d₀ ∧ 2 * a₁ < d₁ ∧
      d₀ < min R₀ (1 / 4) ∧ d₁ < min R₁ (1 / 4) ∧
      Ioo (-d₀) d₀ ⊆ S₀ ∧ Ioo (-d₁) d₁ ⊆ S₁ ∧
      (∀ q : Cylinder, q.2 ∈ Ioo (-d₀) (1 + d₁) →
        IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ D q) ∧
      (∀ q : Cylinder, -d₀ < q.2 → q.2 ≤ -(2 * a₀) → D q = cylinderDescent L q) ∧
      (∀ q : Cylinder, 1 + 2 * a₁ ≤ q.2 → q.2 < 1 + d₁ → D q = upperBoundaryDescent U q) ∧
      (∀ q : Cylinder, 2 * a₀ ≤ q.2 → q.2 ≤ 1 - 2 * a₁ → D q = q) ∧
      (∀ w : Circle, D (w, 0) = (w, 0) ∧ D (w, 1) = (w, 1)) ∧
      ∃ r₀ r₁ : ℝ, 2 * a₀ < r₀ ∧ r₀ < d₀ ∧ 2 * a₁ < r₁ ∧ r₁ < d₁ ∧
        IsClosedEmbedding
          (fun q : ((Prod.snd : Cylinder → ℝ) ⁻¹' Icc (-r₀) (1 + r₁) : Set Cylinder) ↦ D q.val) ∧
        IsOpenEmbedding
          (fun q : (⟨(Prod.snd : Cylinder → ℝ) ⁻¹' Ioo (-r₀) (1 + r₁),
            isOpen_Ioo.preimage continuous_snd⟩ : Opens Cylinder) ↦ D q.val) := by
  obtain ⟨F₀, _, a₀, d₀, ha₀, hd₀, hdR₀, hs₀, hF₀, hm₀, hl₀, hi₀, hdeck₀, hDer₀⟩ :=
    exists_nontriangular_smoothing_with_angular hS₀ hz₀ hL (id_regularLift S₀)
      (lt_min hR₀ (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨F₁, _, a₁, d₁, ha₁, hd₁, hdR₁, hs₁, hF₁, hm₁, hi₁, hu₁, hdeck₁, hDer₁⟩ :=
    exists_nontriangular_smoothing_with_angular hS₁ hz₁ (id_regularLift S₁) hU
      (lt_min hR₁ (by norm_num : (0 : ℝ) < 1 / 4))
  have hloc₀ (q : Cylinder) (hq : |q.2| < d₀) :
      IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ (cylinderDescent F₀) q := by
    obtain ⟨p, rfl⟩ := cylinderProjection_surjective q
    exact cylinderDescent_local hS₀ hdeck₀ p (hs₀ (abs_lt.mp hq)) (hDer₀ p.1 p.2 hq).2.2
  have hloc₁ (q : Cylinder) (hq : |q.2| < d₁) :
      IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ (cylinderDescent F₁) q := by
    obtain ⟨p, rfl⟩ := cylinderProjection_surjective q
    exact cylinderDescent_local hS₁ hdeck₁ p (hs₁ (abs_lt.mp hq)) (hDer₁ p.1 p.2 hq).2.2
  have hlow (q : Cylinder) (hq : q.2 ≤ -(2 * a₀)) :
      cylinderDescent F₀ q = cylinderDescent L q :=
    congrArg cylinderProjection (hl₀ (chooseAngle q).1 q.2 hq)
  have hupp (q : Cylinder) (hq : 2 * a₁ ≤ q.2) :
      cylinderDescent F₁ q = cylinderDescent U q :=
    congrArg cylinderProjection (hu₁ (chooseAngle q).1 q.2 hq)
  let r₀ := (2 * a₀ + d₀) / 2
  let r₁ := (2 * a₁ + d₁) / 2
  have ha₀r : 2 * a₀ < r₀ := by dsimp [r₀]; linarith
  have ha₁r : 2 * a₁ < r₁ := by dsimp [r₁]; linarith
  have hr₀d : r₀ < d₀ := by dsimp [r₀]; linarith
  have hr₁d : r₁ < d₁ := by dsimp [r₁]; linarith
  have hr₀ : 0 < r₀ := by linarith
  have hr₁ : 0 < r₁ := by linarith
  have hsep : r₀ < 1 - r₁ := by
    have h₀ := hdR₀.trans_le (min_le_right R₀ (1 / 4))
    have h₁ := hdR₁.trans_le (min_le_right R₁ (1 / 4))
    linarith
  let D (q : Cylinder) :=
    if q.2 < r₀ then cylinderDescent F₀ q
    else if 1 - r₁ < q.2 then upperBoundaryDescent F₁ q else q
  have hD₀ (q : Cylinder) (hq : q.2 < r₀) : D q = cylinderDescent F₀ q := ite_eq_left hq
  have hD₁ (q : Cylinder) (hq : 1 - r₁ < q.2) : D q = upperBoundaryDescent F₁ q := by
    dsimp only [D]
    rw [ite_eq_right (not_lt_of_ge (hsep.trans hq).le), ite_eq_left hq]
  have hmid (q : Cylinder) (h₀ : 2 * a₀ ≤ q.2) (h₁ : q.2 ≤ 1 - 2 * a₁) : D q = q := by
    by_cases hq₀ : q.2 < r₀
    · have he := congrArg cylinderProjection (hi₀ (chooseAngle q).1 q.2 h₀)
      exact (hD₀ q hq₀).trans (he.trans (cylinderDescent_id q))
    by_cases hq₁ : 1 - r₁ < q.2
    · have he := congrArg cylinderProjection
        (hi₁ (chooseAngle (q.1, q.2 - 1)).1 (q.2 - 1) (show q.2 - 1 ≤ -(2 * a₁) by linarith))
      exact (hD₁ q hq₁).trans ((upperBoundaryDescent_eq_of_eq he).trans
        (upperBoundaryDescent_id q))
    simp [D, hq₀, hq₁]
  refine ⟨D, a₀, a₁, d₀, d₁, ha₀, ha₁, hd₀, hd₁, hdR₀, hdR₁, hs₀, hs₁,
    ?_, ?_, ?_, hmid, ?_, ?_⟩
  · intro q hq
    by_cases hq₀ : q.2 < r₀
    · have hq' := abs_lt.mpr ⟨hq.1, hq₀.trans hr₀d⟩
      have hn : ∀ᶠ z : Cylinder in 𝓝 q, z.2 < r₀ :=
        continuous_snd.continuousAt.eventually (gt_mem_nhds hq₀)
      exact (hloc₀ q hq').congr_of_eventuallyEq (hn.mono fun z hz ↦ hD₀ z hz)
    by_cases hq₁ : 1 - r₁ < q.2
    · have hq' : |q.2 - 1| < d₁ := abs_lt.mpr ⟨by linarith, by linarith [hq.2]⟩
      have hn : ∀ᶠ z : Cylinder in 𝓝 q, 1 - r₁ < z.2 :=
        continuous_snd.continuousAt.eventually (lt_mem_nhds hq₁)
      exact (upperBoundaryDescent_local (hloc₁ (q.1, q.2 - 1) hq')).congr_of_eventuallyEq
        (hn.mono fun z hz ↦ hD₁ z hz)
    have hqM₀ : 2 * a₀ < q.2 := ha₀r.trans_le (le_of_not_gt hq₀)
    have hqM₁ : q.2 < 1 - 2 * a₁ := by linarith [le_of_not_gt hq₁]
    have hn₀ : ∀ᶠ z : Cylinder in 𝓝 q, 2 * a₀ < z.2 :=
      continuous_snd.continuousAt.eventually (lt_mem_nhds hqM₀)
    have hn₁ : ∀ᶠ z : Cylinder in 𝓝 q, z.2 < 1 - 2 * a₁ :=
      continuous_snd.continuousAt.eventually (gt_mem_nhds hqM₁)
    apply ((Diffeomorph.refl CylinderModel Cylinder ∞).isLocalDiffeomorph q).congr_of_eventuallyEq
    filter_upwards [hn₀, hn₁] with z hz₀ hz₁
    exact hmid z hz₀.le hz₁.le
  · intro q hq₀ hq₁
    exact (hD₀ q (by linarith)).trans (hlow q hq₁)
  · intro q hq₀ hq₁
    have he := hupp (q.1, q.2 - 1) (show 2 * a₁ ≤ q.2 - 1 by linarith)
    exact (hD₁ q (by linarith)).trans (upperBoundaryDescent_eq_of_eq he)
  · intro w
    constructor
    · rw [hD₀ (w, 0) hr₀,
        cylinderDescent_center ha₀ hd₀ hs₀ hdeck₀ hm₀ (w, 0) (by simpa using ha₀.le), mul_zero]
    · have he : cylinderDescent F₁ (w, 0) = (w, 0) := by
        simpa only [mul_zero] using
          cylinderDescent_center ha₁ hd₁ hs₁ hdeck₁ hm₁ (w, 0) (by simpa using ha₁.le)
      rw [hD₁ (w, 1) (by simpa using hr₁)]
      simp [upperBoundaryDescent, he]
  · let G (p : LiftPlane) :=
      if p.2 < r₀ then F₀ p
      else if 1 - r₁ < p.2 then upperBoundaryLift F₁ p else p
    let V := Ioo (-d₀) (1 + d₁)
    have hGmid (p : LiftPlane) (h₀ : 2 * a₀ ≤ p.2) (h₁ : p.2 ≤ 1 - 2 * a₁) : G p = p := by
      by_cases hp : p.2 < r₀
      · exact (ite_eq_left hp).trans (hi₀ p.1 p.2 h₀)
      by_cases hu : 1 - r₁ < p.2
      · dsimp only [G, upperBoundaryLift]
        rw [ite_eq_right hp, ite_eq_left hu]
        have hI : F₁ (p.1, p.2 - 1) = (p.1, p.2 - 1) :=
          hi₁ p.1 (p.2 - 1) (by linarith)
        rw [upperBoundaryLift_input, hI]
        exact Prod.ext (add_zero _) (sub_add_cancel _ _)
      · simp [G, hp, hu]
    have hGder (p : LiftPlane) (hp : p.2 ∈ V) :
        ContDiffAt ℝ ∞ G p ∧ 0 < angularPartial G p ∧ 0 < jacobian (fderiv ℝ G p) := by
      by_cases hp₀ : p.2 < r₀
      · have ht := abs_lt.mpr ⟨hp.1, hp₀.trans hr₀d⟩
        have hn : ∀ᶠ z : LiftPlane in 𝓝 p, z.2 < r₀ :=
          continuous_snd.continuousAt.eventually (gt_mem_nhds hp₀)
        have he : G =ᶠ[𝓝 p] F₀ := hn.mono fun _ hz ↦ ite_eq_left hz
        have hs := hF₀.contDiffAt
          ((hS₀.preimage continuous_snd).mem_nhds (hs₀ (abs_lt.mp ht)))
        rw [show angularPartial G p = angularPartial F₀ p from congrArg
          (fun M : LiftPlane →L[ℝ] LiftPlane ↦ (M (1, 0)).1) (he.fderiv_eq (𝕜 := ℝ)),
          he.fderiv_eq (𝕜 := ℝ)]
        exact ⟨hs.congr_of_eventuallyEq he, (hDer₀ p.1 p.2 ht).1, (hDer₀ p.1 p.2 ht).2.1⟩
      by_cases hp₁ : 1 - r₁ < p.2
      · have ht : |p.2 - 1| < d₁ := abs_lt.mpr ⟨by linarith, by linarith [hp.2]⟩
        have hn : ∀ᶠ z : LiftPlane in 𝓝 p, 1 - r₁ < z.2 :=
          continuous_snd.continuousAt.eventually (lt_mem_nhds hp₁)
        have he : G =ᶠ[𝓝 p] upperBoundaryLift F₁ := hn.mono fun z hz ↦ by
          simp only [G, ite_eq_right (not_lt_of_ge (hsep.trans hz).le), ite_eq_left hz]
        have hs : ContDiffAt ℝ ∞ F₁ (p.1, p.2 - 1) := hF₁.contDiffAt
          ((hS₁.preimage continuous_snd).mem_nhds (hs₁ (abs_lt.mp ht)))
        refine ⟨(upperBoundaryLift_smoothAt hs).congr_of_eventuallyEq he, ?_, ?_⟩
        · unfold angularPartial
          rw [he.fderiv_eq (𝕜 := ℝ), upperBoundaryLift_fderiv]
          exact (hDer₁ p.1 (p.2 - 1) ht).1
        · rw [he.fderiv_eq (𝕜 := ℝ), upperBoundaryLift_fderiv]
          exact (hDer₁ p.1 (p.2 - 1) ht).2.1
      have hn₀ : ∀ᶠ z : LiftPlane in 𝓝 p, 2 * a₀ < z.2 :=
        continuous_snd.continuousAt.eventually (lt_mem_nhds (ha₀r.trans_le (le_of_not_gt hp₀)))
      have hn₁ : ∀ᶠ z : LiftPlane in 𝓝 p, z.2 < 1 - 2 * a₁ :=
        continuous_snd.continuousAt.eventually
          (gt_mem_nhds (show p.2 < 1 - 2 * a₁ by linarith [le_of_not_gt hp₁]))
      have he : G =ᶠ[𝓝 p] id := by
        filter_upwards [hn₀, hn₁] with z h₀ h₁
        exact hGmid z h₀.le h₁.le
      refine ⟨contDiffAt_id.congr_of_eventuallyEq he, ?_, ?_⟩
      · simp [angularPartial, he.fderiv_eq (𝕜 := ℝ), fderiv_id]
      · simp [jacobian, he.fderiv_eq (𝕜 := ℝ), fderiv_id,
          show ((1, 0) : LiftPlane).1 = 1 from rfl]
    have hGdeck (x t : ℝ) (ht : t ∈ V) : G (x + 1, t) = G (x, t) + (1, 0) := by
      by_cases h₀ : t < r₀
      · exact (ite_eq_left h₀).trans ((hdeck₀ x t (hs₀ ⟨ht.1, h₀.trans hr₀d⟩)).trans
          (congrArg (· + (1, 0)) (ite_eq_left h₀).symm))
      by_cases h₁ : 1 - r₁ < t
      · have h : F₁ (x + 1, t - 1) = F₁ (x, t - 1) + (1, 0) :=
          hdeck₁ x (t - 1) (hs₁ ⟨by linarith, by linarith [ht.2]⟩)
        simp only [G, ite_eq_right h₀, ite_eq_left h₁, upperBoundaryLift]
        change F₁ (x + 1 + 0, t + -1) + (0, 1) =
          F₁ (x + 0, t + -1) + (0, 1) + (1, 0)
        rw [add_zero, add_zero, ← sub_eq_add_neg, h]
        abel
      · simp [G, h₀, h₁]
    have hGD (p : LiftPlane) (hp : p.2 ∈ V) :
        cylinderProjection (G p) = D (cylinderProjection p) := by
      by_cases h₀ : p.2 < r₀
      · rw [hD₀ _ h₀, cylinderDescent_projection hdeck₀ p (hs₀ ⟨hp.1, h₀.trans hr₀d⟩)]
        exact congrArg cylinderProjection (ite_eq_left h₀)
      by_cases h₁ : 1 - r₁ < p.2
      · rw [hD₁ _ h₁]
        simp only [G, ite_eq_right h₀, ite_eq_left h₁]
        exact upperBoundaryLift_projection hdeck₁ p (hs₁ ⟨by linarith, by linarith [hp.2]⟩)
      · simp [G,D,cylinderProjection,h₀,h₁]
    have hEq : EqOn (cylinderDescent G) D (Prod.snd ⁻¹' V) :=
      cylinderDescent_eqOn (fun p hp ↦ (hGD p hp).symm)
    have hK : Icc (-r₀) (1 + r₁) ⊆ V := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hEmb := periodic_cylinderDescent_embedding (S := V) (T := G)
      isOpen_Ioo (fun p hp ↦ (hGder p hp).1.contDiffWithinAt) hGdeck
      (show -r₀ < 1 + r₁ by linarith) hK
      (fun p hp ↦ (hGder p (hK hp)).2.1) (fun p hp ↦ (hGder p (hK hp)).2.2)
    refine ⟨r₀, r₁, ha₀r, hr₀d, ha₁r, hr₁d, ?_, ?_⟩
    · convert hEmb.2.1 using 1
      exact funext fun q ↦ (hEq (hK q.property)).symm
    · convert hEmb.2.2 using 1
      exact funext fun q ↦ (hEq (hK (Ioo_subset_Icc_self q.property))).symm


/-- Independently prescribed regular collars at heights zero and one extend
to one relative cylinder splice. Both original exterior branches and both
central meridian parametrizations are preserved, and the map is literally
the identity throughout the middle band (X, lines 652–656 and 864–883). -/
theorem exists_two_boundary_cylinder_splice
    {S₀ S₁ : Set ℝ} (hS₀ : IsOpen S₀) (hS₁ : IsOpen S₁)
    (hz₀ : (0 : ℝ) ∈ S₀) (hz₁ : (0 : ℝ) ∈ S₁)
    {L U : LiftPlane → LiftPlane} (hL : RegularLift S₀ L) (hU : RegularLift S₁ U)
    {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) :
    ∃ (D : Cylinder → Cylinder) (a₀ a₁ d₀ d₁ : ℝ),
      0 < a₀ ∧ 0 < a₁ ∧ 2 * a₀ < d₀ ∧ 2 * a₁ < d₁ ∧
      d₀ < min R₀ (1 / 4) ∧ d₁ < min R₁ (1 / 4) ∧
      Ioo (-d₀) d₀ ⊆ S₀ ∧ Ioo (-d₁) d₁ ⊆ S₁ ∧
      (∀ q : Cylinder, q.2 ∈ Ioo (-d₀) (1 + d₁) →
        IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ D q) ∧
      (∀ q : Cylinder, -d₀ < q.2 → q.2 ≤ -(2 * a₀) → D q = cylinderDescent L q) ∧
      (∀ q : Cylinder, 1 + 2 * a₁ ≤ q.2 → q.2 < 1 + d₁ → D q = upperBoundaryDescent U q) ∧
      (∀ q : Cylinder, 2 * a₀ ≤ q.2 → q.2 ≤ 1 - 2 * a₁ → D q = q) ∧
      ∀ w : Circle, D (w, 0) = (w, 0) ∧ D (w, 1) = (w, 1) := by
  obtain ⟨D,a₀,a₁,d₀,d₁,ha₀,ha₁,hd₀,hd₁,hR₀',hR₁',hs₀,hs₁,hloc,hleft,hright,hmid,hcenter,_⟩ :=
    exists_two_boundary_cylinder_splice_embedded hS₀ hS₁ hz₀ hz₁ hL hU hR₀ hR₁
  exact ⟨D,a₀,a₁,d₀,d₁,ha₀,ha₁,hd₀,hd₁,hR₀',hR₁',hs₀,hs₁,hloc,hleft,hright,hmid,hcenter⟩

end ExoticS4.KnotBar.SignedDepth
