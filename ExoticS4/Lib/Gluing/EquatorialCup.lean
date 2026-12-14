module

public import ExoticS4.Lib.Gluing.ArcMovieFunctoriality
public import ExoticS4.Lib.Lasagna.Ball
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The equatorial cup with product framing

The undotted cup for the one-arc self-closure is the coordinate plane in
the conical four-ball. Its framing is smooth through the disk centre and
agrees with the normalized framing of `equatorialUnknot` on the whole
conical end (F l.1217–1219, 1294–1302).
-/

@[expose] public noncomputable section

namespace ExoticS4.Filling

open Filter Metric Set TauCeti.Manifold.Orientation
open scoped Manifold ContDiff Topology

/-- A positive smooth squared radius agreeing with the usual squared radius
on the conical end of the cup (F l.1294–1302). -/
def cupRadiusSq (x : E4) : ℝ :=
  1 + (‖x‖ ^ 2 - 1) * Real.smoothTransition (‖x‖ ^ 2 - 1)

private theorem cupRadiusSq_pos (x : E4) : 0 < cupRadiusSq x := by
  unfold cupRadiusSq
  by_cases h : ‖x‖ ^ 2 - 1 ≤ 0
  · simp [Real.smoothTransition.zero_of_nonpos h]
  · exact add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (le_of_not_ge h) (Real.smoothTransition.nonneg _))

private theorem contDiff_cupRadiusSq : ContDiff ℝ ∞ cupRadiusSq := by
  have hn : ContDiff ℝ ∞ (fun x : E4 => ‖x‖ ^ 2 - 1) :=
    (contDiff_norm_sq ℝ).sub contDiff_const
  exact contDiff_const.add (hn.mul (Real.smoothTransition.contDiff.comp hn))

/-- The smooth positive normalization of the normal coordinates
(F l.1294–1302). -/
def cupNormalScale (x : E4) : ℝ := (Real.sqrt (cupRadiusSq x))⁻¹

private theorem cupNormalScale_ne_zero (x : E4) : cupNormalScale x ≠ 0 :=
  inv_ne_zero (Real.sqrt_pos.2 (cupRadiusSq_pos x)).ne'

private theorem contDiff_cupNormalScale : ContDiff ℝ ∞ cupNormalScale :=
  (contDiff_cupRadiusSq.sqrt fun x => (cupRadiusSq_pos x).ne').inv
    (fun x => (Real.sqrt_pos.2 (cupRadiusSq_pos x)).ne')

private theorem cupNormalScale_eq {x : E4} (hx : 2 ≤ ‖x‖) :
    cupNormalScale x = ‖x‖⁻¹ := by
  have h : 1 ≤ ‖x‖ ^ 2 - 1 := by nlinarith
  simp [cupNormalScale, cupRadiusSq, Real.smoothTransition.one_of_one_le h]

private theorem fderiv_scaledNormalProj {s : E4 → ℝ} {x : E4}
    (hs : DifferentiableAt ℝ s x) (hx : equatorialNormalProj x = 0) :
    fderiv ℝ (s • (equatorialNormalProj : E4 → E2)) x =
      s x • (equatorialNormalProj : E4 →L[ℝ] E2) := by
  simpa only [hx, ContinuousLinearMap.smulRight_zero, add_zero] using
    (hs.hasFDerivAt.smul equatorialNormalProj.hasFDerivAt).fderiv

private theorem scaledNormalProj_surjective {s : ℝ} (hs : s ≠ 0) :
    Function.Surjective (fun y : E4 => s • equatorialNormalProj y) := by
  intro v
  obtain ⟨y, hy⟩ := equatorialNormalProj_surjective (s⁻¹ • v)
  exact ⟨y, by simp [hy, smul_smul, hs]⟩

/-- The actual cup surface with the radial framing of the one-arc rounded
boundary. The final two normal coordinates are kept in their specified
order (F l.1217–1219, 1294–1302). -/
def equatorialCupSurface : SurfaceData E4 :=
  ⟨equatorialNormalProj ⁻¹' {0}, fun x => cupNormalScale x • equatorialNormalProj x⟩

/-- Along the plane the normal derivative is the coordinate projection
times a positive scalar, so the product orientation extends across the cup
(F l.1217–1219, 1294–1302). -/
theorem fderiv_equatorialCupSurface {x : E4} (hx : x ∈ equatorialCupSurface.carrier) :
    fderiv ℝ equatorialCupSurface.f x =
      cupNormalScale x • (equatorialNormalProj : E4 →L[ℝ] E2) := by
  exact fderiv_scaledNormalProj (contDiff_cupNormalScale.differentiable (by simp) x) hx

/-- The plane has the framing of the equatorial unknot outside radius two,
including the whole normal defining germ (F l.1294–1302). -/
theorem equatorialCupSurface_end {x : E4} (hx : 2 ≤ ‖x‖) :
    equatorialCupSurface.f x = equatorialUnknot.f x ∧
      (x ∈ equatorialCupSurface.carrier ↔ x ∈ equatorialUnknot.cone) := by
  have hx₀ : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx)
  simp [equatorialCupSurface, cupNormalScale_eq hx, equatorialUnknot_cone, hx₀]

/-- A nullary ordinary lasagna filling of the equatorial unknot with no
input labels. It is the undotted disk with the specified conical end
(F l.1217–1219, 1294–1302). -/
def equatorialCup (H : FramedLink → Type) : BallFilling H equatorialUnknot where
  n := 0
  chart := Fin.elim0
  link := Fin.elim0
  label i := i.elim0
  surface := equatorialCupSurface
  isBallChart i := i.elim0
  disjoint := Subsingleton.pairwise
  isFramedSurface := {
    isClosed := isClosed_singleton.preimage equatorialNormalProj.continuous
    disjoint := by simp
    f_eq_zero := fun x hx => smul_eq_zero.mpr (Or.inr hx)
    smooth := by
      exact Eventually.of_forall fun _ =>
        (contDiff_cupNormalScale.smul equatorialNormalProj.contDiff).contMDiff.contMDiffAt
    zeros := by
      exact Eventually.of_forall fun x h =>
        Or.inl ((smul_eq_zero.mp h).resolve_left (cupNormalScale_ne_zero x))
    submersion := fun x hx => by
      rw [mfderiv_eq_fderiv, fderiv_equatorialCupSurface hx]
      change Function.Surjective (fun y : E4 => cupNormalScale x • equatorialNormalProj y)
      exact scaledNormalProj_surjective (cupNormalScale_ne_zero x) }
  collar i := i.elim0
  end_eq := by
    filter_upwards [(isCompact_closedBall (0 : E4) 2).compl_mem_cocompact] with x hx
    exact equatorialCupSurface_end (le_of_lt (by simpa using hx))

/-- The dot is placed at an interior point of the equatorial cup, away
from the centre of the outer ball (F l.1217–1219). -/
def equatorialCupMark : E4 := EuclideanSpace.single 0 1

private theorem norm_equatorialCupMark : ‖equatorialCupMark‖ = 1 := by
  simp [equatorialCupMark]

private theorem proj_equatorialCupMark : equatorialNormalProj equatorialCupMark = 0 := by
  rw [equatorialNormalProj_eq_zero_iff]
  simp [equatorialCupMark, EuclideanSpace.single]

/-- The oriented coordinate translation placing the local unknot ball at
the dot mark (F l.1217–1219, 1294–1302). -/
def equatorialCupMarkChart : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4 where
  toEquiv := Equiv.addLeft equatorialCupMark
  contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff

private theorem isBallChart_equatorialCupMarkChart :
    IsBallChart stdOrientation equatorialCupMarkChart := by
  refine ⟨univ, isOpen_univ, subset_univ _, equatorialCupMarkChart.injective.injOn, fun x _ =>
    ⟨equatorialCupMarkChart.isLocalDiffeomorph x, ?_⟩⟩
  let e := ContinuousLinearEquiv.refl ℝ E4
  have he : (e : E4 →L[ℝ] E4) = mfderiv (𝓡 4) (𝓡 4) equatorialCupMarkChart x := by
    rw [mfderiv_eq_fderiv]
    apply ContinuousLinearMap.ext
    intro v
    change v = fderiv ℝ (fun y : E4 => equatorialCupMark + id y) x v
    rw [((hasFDerivAt_id x).const_add equatorialCupMark).fderiv]
    rfl
  apply (isOrientationPreservingAt_iff_of_coe_eq _ _ _ _ e he).2
  change _root_.Orientation.map _ (LinearEquiv.refl ℝ E4) _ = _
  rw [_root_.Orientation.map_refl]
  exact orientationAt_eq_orientationAt stdOrientation x (equatorialCupMarkChart x)

/-- Smooth interpolation between the two radial normalizations at the
marked input and the output (F l.1217–1219, 1294–1302). -/
def markedCupNormalScale (x : E4) : ℝ :=
  let y := x - equatorialCupMark
  let t := Real.smoothTransition (4 - ‖y‖ ^ 2)
  t * (4 * cupNormalScale ((4 : ℝ) • y)) + (1 - t) * cupNormalScale x

private theorem contDiff_markedCupNormalScale : ContDiff ℝ ∞ markedCupNormalScale := by
  have hy : ContDiff ℝ ∞ (fun x : E4 => x - equatorialCupMark) := contDiff_id.sub contDiff_const
  have ht : ContDiff ℝ ∞ (fun x : E4 =>
      Real.smoothTransition (4 - ‖x - equatorialCupMark‖ ^ 2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).comp hy))
  have hu : ContDiff ℝ ∞ (fun x : E4 => (4 : ℝ) • (x - equatorialCupMark)) :=
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : E4 => (4 : ℝ))).smul hy)
  have hv : ContDiff ℝ ∞ (fun x : E4 => 4 * cupNormalScale ((4 : ℝ) • (x - equatorialCupMark))) :=
    contDiff_const.mul (contDiff_cupNormalScale.comp hu)
  have hw : ContDiff ℝ ∞ (fun x : E4 =>
      1 - Real.smoothTransition (4 - ‖x - equatorialCupMark‖ ^ 2)) :=
    contDiff_const.sub ht
  exact (ht.mul hv).add (hw.mul contDiff_cupNormalScale)

private theorem cupNormalScale_pos (x : E4) : 0 < cupNormalScale x :=
  inv_pos.mpr (Real.sqrt_pos.2 (cupRadiusSq_pos x))

private theorem markedCupNormalScale_ne_zero (x : E4) : markedCupNormalScale x ≠ 0 := by
  dsimp [markedCupNormalScale]
  generalize he : Real.smoothTransition (4 - ‖x - equatorialCupMark‖ ^ 2) = t
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    subst t
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  by_cases h : t = 0
  · simpa [h] using cupNormalScale_ne_zero x
  · exact (add_pos_of_pos_of_nonneg
      (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) (mul_pos (by norm_num) (cupNormalScale_pos _)))
      (mul_nonneg (sub_nonneg.mpr ht.2) (cupNormalScale_pos _).le)).ne'

private theorem markedCupNormalScale_collar {y : E4} (h₀ : 1 / 2 < ‖y‖) (h₁ : ‖y‖ < 3 / 2) :
    markedCupNormalScale (equatorialCupMarkChart y) = ‖y‖⁻¹ := by
  change markedCupNormalScale (equatorialCupMark + y) = _
  have ht : 1 ≤ 4 - ‖y‖ ^ 2 := by nlinarith
  have hy : 2 ≤ ‖(4 : ℝ) • y‖ := by rw [norm_smul]; norm_num; linarith
  simp only [markedCupNormalScale, add_sub_cancel_left, Real.smoothTransition.one_of_one_le ht,
    one_mul, sub_self, zero_mul, add_zero, cupNormalScale_eq hy, norm_smul, Real.norm_ofNat]
  rw [mul_inv_rev, ← mul_assoc]
  ring

/-- The punctured equatorial plane with the local radial normal coordinates
at the dot mark (F l.1217–1219, 1294–1302). -/
def markedEquatorialCupSurface : SurfaceData E4 :=
  ⟨equatorialCupSurface.carrier \ ball equatorialCupMark 1,
    fun x => markedCupNormalScale x • equatorialNormalProj x⟩

private theorem markedCup_framed :
    IsFramedSurface markedEquatorialCupSurface (ball equatorialCupMark 1) where
  isClosed := (isClosed_singleton.preimage equatorialNormalProj.continuous).sdiff isOpen_ball
  disjoint := Set.disjoint_left.mpr fun _ hx hh => hx.2 hh
  f_eq_zero _ hx := smul_eq_zero.mpr (Or.inr hx.1)
  smooth := by
    exact Eventually.of_forall fun _ =>
      (contDiff_markedCupNormalScale.smul equatorialNormalProj.contDiff).contMDiff.contMDiffAt
  zeros := by
    exact Eventually.of_forall fun x h => (em (x ∈ ball equatorialCupMark 1)).elim Or.inr
      (fun hh => .inl ⟨(smul_eq_zero.mp h).resolve_left (markedCupNormalScale_ne_zero x), hh⟩)
  submersion x hx := by
    rw [mfderiv_eq_fderiv]
    change Function.Surjective
      (fderiv ℝ (markedCupNormalScale • (equatorialNormalProj : E4 → E2)) x)
    rw [fderiv_scaledNormalProj (contDiff_markedCupNormalScale.differentiable (by simp) x) hx.1]
    exact scaledNormalProj_surjective (markedCupNormalScale_ne_zero x)

/-- The equatorial cup with a single local unknot label at its prescribed
mark. A dot can be supplied in the input unknot state space. The output
and input carry their independently normalized product framings
(F l.1217–1219, 1294–1302). -/
def markedEquatorialCup {H : FramedLink → Type} (label : H equatorialUnknot) :
    BallFilling H equatorialUnknot where
  n := 1
  chart _ := equatorialCupMarkChart
  link _ := equatorialUnknot
  label _ := label
  surface := markedEquatorialCupSurface
  isBallChart _ := by exact isBallChart_equatorialCupMarkChart
  disjoint := Subsingleton.pairwise
  isFramedSurface := by
    have hh : equatorialCupMarkChart '' ball (0 : E4) 1 = ball equatorialCupMark 1 := by
      ext y
      obtain ⟨z, rfl⟩ := equatorialCupMarkChart.surjective y
      change equatorialCupMarkChart z ∈ equatorialCupMarkChart '' ball (0 : E4) 1 ↔
        equatorialCupMarkChart z ∈ ball equatorialCupMark 1
      rw [(show Function.Injective (equatorialCupMarkChart : E4 → E4) from
        equatorialCupMarkChart.injective).mem_set_image]
      change z ∈ ball (0 : E4) 1 ↔ equatorialCupMark + z ∈ ball equatorialCupMark 1
      simp [mem_ball, dist_eq_norm, add_sub_cancel_left]
    simp only [iUnion_const, hh]
    exact markedCup_framed
  collar _ := by
    have hh : sphere (0 : E4) 1 ⊆ {y | 1 / 2 < ‖y‖ ∧ ‖y‖ < 3 / 2} := by
      intro y hy
      change 1 / 2 < ‖y‖ ∧ ‖y‖ < 3 / 2
      rw [mem_sphere_zero_iff_norm.mp hy]
      norm_num
    have hopen : IsOpen {y : E4 | 1 / 2 < ‖y‖ ∧ ‖y‖ < 3 / 2} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    filter_upwards [hopen.mem_nhdsSet.mpr hh] with y hy
    have h₀ : y ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hy.1)
    have hp : equatorialNormalProj (equatorialCupMarkChart y) = equatorialNormalProj y := by
      change equatorialNormalProj (equatorialCupMark + y) = _
      rw [map_add, proj_equatorialCupMark, zero_add]
    refine ⟨?_, fun h => ?_⟩
    · change markedCupNormalScale (equatorialCupMarkChart y) •
        equatorialNormalProj (equatorialCupMarkChart y) = _
      rw [markedCupNormalScale_collar hy.1 hy.2, hp]
      rfl
    · change ((equatorialCupMarkChart y) ∈ equatorialCupSurface.carrier ∧
        equatorialCupMark + y ∉ ball equatorialCupMark 1) ↔ y ∈ equatorialUnknot.cone
      simp [equatorialCupSurface, hp, mem_ball, dist_eq_norm, add_sub_cancel_left,
        equatorialUnknot_cone, h₀, h.not_gt]
  end_eq := by
    filter_upwards [(isCompact_closedBall (0 : E4) 4).compl_mem_cocompact] with x hx
    have hx₄ : 4 < ‖x‖ := by simpa using hx
    have hΔ : 3 < ‖x - equatorialCupMark‖ := by
      have ht := norm_add_le (x - equatorialCupMark) equatorialCupMark
      rw [sub_add_cancel, norm_equatorialCupMark] at ht
      linarith
    have hr : markedCupNormalScale x = cupNormalScale x := by
      simp [markedCupNormalScale, Real.smoothTransition.zero_of_nonpos
        (show 4 - ‖x - equatorialCupMark‖ ^ 2 ≤ 0 by nlinarith)]
    have hb : x ∉ ball equatorialCupMark 1 := by
      simp [mem_ball, dist_eq_norm, show 1 ≤ ‖x - equatorialCupMark‖ by linarith]
    have h := equatorialCupSurface_end (show 2 ≤ ‖x‖ by linarith)
    refine ⟨?_, ?_⟩
    · change markedCupNormalScale x • equatorialNormalProj x = equatorialUnknot.f x
      rw [hr]
      exact h.1
    · change (x ∈ equatorialCupSurface.carrier ∧ x ∉ ball equatorialCupMark 1) ↔
        x ∈ equatorialUnknot.cone
      exact (and_iff_left hb).trans h.2

end ExoticS4.Filling
