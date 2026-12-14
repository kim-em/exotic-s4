module

public import ExoticS4.Lib.Gluing.ArcMovieFunctoriality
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

open Filter Metric Set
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
  have hproj : equatorialNormalProj x = 0 := hx
  have hd := (contDiff_cupNormalScale.differentiable (by simp) x).hasFDerivAt.smul
    equatorialNormalProj.hasFDerivAt
  change fderiv ℝ (cupNormalScale • (equatorialNormalProj : E4 → E2)) x = _
  simpa only [hproj, ContinuousLinearMap.smulRight_zero, add_zero] using hd.fderiv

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
      intro v
      obtain ⟨y, hy⟩ := equatorialNormalProj_surjective ((cupNormalScale x)⁻¹ • v)
      exact ⟨y, by simp [hy, smul_smul, cupNormalScale_ne_zero x]⟩ }
  collar i := i.elim0
  end_eq := by
    filter_upwards [(isCompact_closedBall (0 : E4) 2).compl_mem_cocompact] with x hx
    exact equatorialCupSurface_end (le_of_lt (by simpa using hx))

end ExoticS4.Filling
