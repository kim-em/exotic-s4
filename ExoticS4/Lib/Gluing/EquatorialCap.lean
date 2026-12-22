module

public import ExoticS4.Lib.Gluing.EquatorialCup
public import ExoticS4.Lib.Lasagna.Ball

/-!
# An ordinary cap for the equatorial unknot

A smooth surface with a flat lower disk is punctured at the origin. The
input sphere has the exact ordered equatorial framing, and the cap closes
to the empty link. Thus the one-circle tests can be posed using ordinary
lasagna evaluation (F l.1217–1227, 1299–1302).
-/

@[expose] public noncomputable section

namespace ExoticS4.Filling

open Filter Metric Set
open scoped Manifold ContDiff Topology

local notation "p₄" => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4))

/-- Squared distance in the equatorial plane (F l.1217–1227). -/
def capRadialSq (x : E4) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- The spherical cap equation uses a flattened radial profile at the input
sphere (F l.1217–1227, 1299–1302). -/
def capProfile (r : ℝ) : ℝ := r * Real.smoothTransition (r - 4)

/-- The cap equation in the first three ambient coordinates. On the inner
collar it reduces to `x 2 * (8 - x 2)` (F l.1217–1227, 1299–1302). -/
def capEquation (x : E4) : ℝ := x 2 * (8 - x 2) - capProfile (capRadialSq x)

/-- The positive scalar dividing the first normal coordinate. It removes
the extra factor on the input collar (F l.1299–1302). -/
def capDenominator (t : ℝ) : ℝ := 1 + (7 - t) * Real.smoothTransition (3 - t)

/-- The common radial normalization, made zero on the empty conical end
(F l.1299–1302). -/
def capNormalScale (x : E4) : ℝ := Real.smoothTransition (100 - ‖x‖ ^ 2) * ‖x‖⁻¹

private theorem capDenominator_pos (t : ℝ) : 0 < capDenominator t := by
  unfold capDenominator
  by_cases ht : t ≤ 3
  · exact add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))
  · simp [Real.smoothTransition.zero_of_nonpos (show 3 - t ≤ 0 by linarith)]

private theorem contDiff_capDenominator : ContDiff ℝ ∞ capDenominator := by
  unfold capDenominator
  exact contDiff_const.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))

private theorem contDiffAt_capNormalScale {x : E4} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ capNormalScale x :=
  ((Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_norm_sq ℝ))).contDiffAt).mul
      ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.2 hx))

private theorem contDiff_capProfile : ContDiff ℝ ∞ capProfile :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

private theorem contDiff_capEquation : ContDiff ℝ ∞ capEquation :=
  ((p₄ 2).contDiff.mul (contDiff_const.sub (p₄ 2).contDiff)).sub
    (contDiff_capProfile.comp (((p₄ 0).contDiff.pow 2).add ((p₄ 1).contDiff.pow 2)))

private theorem hasFDerivAt_capEquation (x : E4) :
    HasFDerivAt capEquation
      ((8 - 2 * x 2) • p₄ 2 -
        deriv capProfile (capRadialSq x) • ((2 * x 0) • p₄ 0 + (2 * x 1) • p₄ 1)) x := by
  have hr := (((p₄ 0).hasFDerivAt (x := x)).pow 2).add
    (((p₄ 1).hasFDerivAt (x := x)).pow 2)
  have ht : HasDerivAt (fun t : ℝ => t * (8 - t)) (8 - 2 * x 2) (x 2) := by
    convert (hasDerivAt_id (x 2)).mul ((hasDerivAt_const (x 2) (8 : ℝ)).sub
      (hasDerivAt_id (x 2))) using 1 <;> first | rfl | (simp [id]; ring)
  exact (ht.comp_hasFDerivAt x (p₄ 2).hasFDerivAt).sub
    ((contDiff_capProfile.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
      (by simpa using hr))

private theorem capEquation_bounds {x : E4} (h : capEquation x = 0) :
    capRadialSq x ≤ 16 ∧ 0 ≤ x 2 ∧ x 2 ≤ 8 := by
  have hr : 0 ≤ capRadialSq x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hp : 0 ≤ capProfile (capRadialSq x) := mul_nonneg hr (Real.smoothTransition.nonneg _)
  have he : x 2 * (8 - x 2) = capProfile (capRadialSq x) := sub_eq_zero.mp h
  refine ⟨?_, by nlinarith, by nlinarith⟩
  by_contra! hc
  rw [capProfile, Real.smoothTransition.one_of_one_le (by linarith), mul_one] at he
  nlinarith [sq_nonneg (x 2 - 4)]

private theorem cap_norm_sq_le {x : E4} (h : capEquation x = 0) (h₃ : x 3 = 0) :
    ‖x‖ ^ 2 ≤ 80 := by
  obtain ⟨hr, ht, ht'⟩ := capEquation_bounds h
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, h₃]
  change x 0 ^ 2 + x 1 ^ 2 ≤ 16 at hr
  nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]

/-- The cap with its unit input ball removed. Its framing agrees with the
equatorial framing near that input (F l.1217–1227, 1299–1302). -/
def equatorialCapSurface : SurfaceData E4 where
  carrier := {x | capEquation x = 0 ∧ x 3 = 0 ∧ 1 ≤ ‖x‖}
  f x := capNormalScale x • WithLp.toLp 2 ![capEquation x / capDenominator (x 2), x 3]

private theorem contDiffAt_capNormal {x : E4} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ equatorialCapSurface.f x := by
  refine (contDiffAt_capNormalScale hx).smul (contDiffAt_euclidean.2 fun i => ?_)
  fin_cases i
  · exact contDiff_capEquation.contDiffAt.div
      ((contDiff_capDenominator.comp (p₄ 2).contDiff).contDiffAt)
      (capDenominator_pos _).ne'
  · exact (p₄ 3).contDiff.contDiffAt


private theorem capNormalScale_eq {x : E4} (h : ‖x‖ ^ 2 ≤ 99) :
    capNormalScale x = ‖x‖⁻¹ := by
  simp [capNormalScale, Real.smoothTransition.one_of_one_le (show 1 ≤ 100 - ‖x‖ ^ 2 by linarith)]

private theorem capProfile_deriv_of_eq_height {x : E4} (h : capEquation x = 0)
    (ht : x 2 = 4) : deriv capProfile (capRadialSq x) = 1 ∧ capRadialSq x = 16 := by
  have he : capProfile (capRadialSq x) = 16 := by
    have h' := sub_eq_zero.mp h
    norm_num [ht] at h'
    exact h'.symm
  have hr : 0 ≤ capRadialSq x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb : 16 ≤ capRadialSq x := he ▸
    mul_le_of_le_one_right hr (Real.smoothTransition.le_one _)
  have heq : capProfile =ᶠ[𝓝 (capRadialSq x)] id := by
    filter_upwards [Ioi_mem_nhds (show 5 < capRadialSq x by linarith)] with r hr
    have h₅ : 5 < r := hr
    simp [capProfile, Real.smoothTransition.one_of_one_le (show 1 ≤ r - 4 by linarith)]
  exact ⟨(heq.deriv_eq).trans (deriv_id _), heq.eq_of_nhds.symm.trans he⟩

private theorem capNormal_derivative_coordinates {x : E4}
    (hx : x ∈ equatorialCapSurface.carrier) (L : E4 →L[ℝ] ℝ)
    (hL : HasFDerivAt capEquation L x) :
    (∀ v, (fderiv ℝ equatorialCapSurface.f x v) 0 =
      capNormalScale x * L v / capDenominator (x 2)) ∧
    (∀ v, (fderiv ℝ equatorialCapSurface.f x v) 1 = capNormalScale x * v 3) := by
  obtain ⟨hF, h₃, hn⟩ := hx
  have hn₀ : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hn)
  let s := capNormalScale x
  let d := capDenominator (x 2)
  have hd : d ≠ 0 := (capDenominator_pos _).ne'
  have hscale := ((contDiffAt_capNormalScale hn₀).differentiableAt (by simp)).hasFDerivAt
  have hdDiff : DifferentiableAt ℝ (fun q : E4 => capDenominator (q 2)) x :=
    (contDiff_capDenominator.comp (p₄ 2).contDiff).contDiffAt.differentiableAt (by simp)
  have hdenInv := (hdDiff.inv hd).hasFDerivAt
  have key := fun i => (hasStrictFDerivAt_euclidean.1
    ((contDiffAt_capNormal hn₀).hasStrictFDerivAt_fderiv (by simp)) i).hasFDerivAt
  have e₀ (v : E4) : (fderiv ℝ equatorialCapSurface.f x v) 0 = s * L v / d := by
    have hraw := hL.mul hdenInv
    have hscaled := hscale.mul hraw
    have hkey := key 0
    rw [show (fun y : E4 => (equatorialCapSurface.f y) 0) =
      capNormalScale * (capEquation * fun y => (capDenominator (y 2))⁻¹) by
        funext y
        simp [equatorialCapSurface, div_eq_mul_inv]] at hkey
    have h := DFunLike.congr_fun (hkey.unique hscaled) v
    simpa [hF, s, d, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have e₁ (v : E4) : (fderiv ℝ equatorialCapSurface.f x v) 1 = s * v 3 := by
    have h := DFunLike.congr_fun ((key 1).unique (hscale.mul (p₄ 3).hasFDerivAt)) v
    simpa [h₃, s] using h
  exact ⟨e₀, e₁⟩

private theorem capNormal_submersion {x : E4} (hx : x ∈ equatorialCapSurface.carrier) :
    Function.Surjective (fderiv ℝ equatorialCapSurface.f x) := by
  have hF := hx.1
  have h₃ := hx.2.1
  have hn := hx.2.2
  have hn₀ : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hn)
  let L := (8 - 2 * x 2) • p₄ 2 -
    deriv capProfile (capRadialSq x) • ((2 * x 0) • p₄ 0 + (2 * x 1) • p₄ 1)
  have hL : HasFDerivAt capEquation L x := hasFDerivAt_capEquation x
  let s := capNormalScale x
  let d := capDenominator (x 2)
  have hs : s ≠ 0 := by
    change capNormalScale x ≠ 0
    rw [capNormalScale_eq ((cap_norm_sq_le hF h₃).trans (by norm_num))]
    exact inv_ne_zero (norm_ne_zero_iff.mpr hn₀)
  have hd : d ≠ 0 := (capDenominator_pos _).ne'
  obtain ⟨e₀, e₁⟩ := capNormal_derivative_coordinates hx L hL
  intro w
  let u := w 0 * d / s
  let v₃ := w 1 / s
  have hv : ∃ v : E4, L v = u ∧ v 3 = v₃ := by
    by_cases ht : x 2 = 4
    · obtain ⟨hp, hr⟩ := capProfile_deriv_of_eq_height hF ht
      refine ⟨WithLp.toLp 2 ![-(u / 32) * x 0, -(u / 32) * x 1, 0, v₃], ?_, rfl⟩
      change x 0 ^ 2 + x 1 ^ 2 = 16 at hr
      simp [L, hp, EuclideanSpace.proj]
      linear_combination (u / 16) * hr
    · have ht' : 8 - 2 * x 2 ≠ 0 := by
        intro he
        exact ht (by linarith)
      refine ⟨WithLp.toLp 2 ![0, 0, u / (8 - 2 * x 2), v₃], ?_, rfl⟩
      simp [L, EuclideanSpace.proj, mul_div_cancel₀ _ ht']
  obtain ⟨v, hv, hv₃⟩ := hv
  refine ⟨v, ?_⟩
  ext i
  fin_cases i
  · change (fderiv ℝ equatorialCapSurface.f x v) 0 = w 0
    rw [e₀]
    change s * L v / d = w 0
    rw [hv]
    dsimp [u]
    field_simp
  · change (fderiv ℝ equatorialCapSurface.f x v) 1 = w 1
    rw [e₁, hv₃]
    exact mul_div_cancel₀ _ hs

/-- At the upper sheet the first transverse coordinate reverses and the
second keeps its direction. Relative to the ordered coordinate normals the
two derivative factors are `-8 / ‖x‖` and `1 / ‖x‖`, so their product
is negative (F l.1219–1227, 1299–1302). -/
theorem equatorialCapSurface_top_normal {x : E4} (hx : x ∈ equatorialCapSurface.carrier)
    (ht : x 2 = 8) (v : E4) (h₀ : v 0 = 0) (h₁ : v 1 = 0) :
    fderiv ℝ equatorialCapSurface.f x v = ‖x‖⁻¹ • WithLp.toLp 2 ![-8 * v 2, v 3] := by
  obtain ⟨e₀, e₁⟩ := capNormal_derivative_coordinates hx _ (hasFDerivAt_capEquation x)
  have hs := capNormalScale_eq ((cap_norm_sq_le hx.1 hx.2.1).trans (by norm_num))
  have hd : capDenominator (x 2) = 1 := by
    simp [ht, capDenominator, Real.smoothTransition.zero_of_nonpos
      (show (3 : ℝ) - 8 ≤ 0 by norm_num)]
  ext i
  fin_cases i
  · change (fderiv ℝ equatorialCapSurface.f x v) 0 = ‖x‖⁻¹ * (-8 * v 2)
    rw [e₀, hs, hd]
    simp [EuclideanSpace.proj, ht, h₀, h₁]
    ring
  · change (fderiv ℝ equatorialCapSurface.f x v) 1 = ‖x‖⁻¹ * v 3
    rw [e₁, hs]

private theorem cap_framed : IsFramedSurface equatorialCapSurface (ball (0 : E4) 1) where
  isClosed :=
    (isClosed_eq contDiff_capEquation.continuous continuous_const).inter
      ((isClosed_eq (p₄ 3).continuous continuous_const).inter
        (isClosed_le continuous_const continuous_norm))
  disjoint := Set.disjoint_left.mpr fun _ hx hb => hx.2.2.not_gt (mem_ball_zero_iff.mp hb)
  f_eq_zero x hx := by
    have hz : (!₂[0, 0] : E2) = 0 := by
      ext i
      fin_cases i <;> rfl
    simp [equatorialCapSurface, hx.1, hx.2.1, hz]
  smooth := by
    have hs : equatorialCapSurface.carrier ⊆ {x : E4 | 0 < ‖x‖} :=
      fun x hx => one_pos.trans_le hx.2.2
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhdsSet.mpr hs] with x hx
    exact (contDiffAt_capNormal (norm_pos_iff.mp hx)).contMDiffAt
  zeros := by
    have hs : equatorialCapSurface.carrier ⊆ {x : E4 | 0 < ‖x‖ ∧ ‖x‖ ^ 2 < 99} :=
      fun x hx => ⟨one_pos.trans_le hx.2.2, (cap_norm_sq_le hx.1 hx.2.1).trans_lt (by norm_num)⟩
    have hopen : IsOpen {x : E4 | 0 < ‖x‖ ∧ ‖x‖ ^ 2 < 99} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt (continuous_norm.pow 2) continuous_const)
    filter_upwards [hopen.mem_nhdsSet.mpr hs] with x hx hz
    have hs₀ : capNormalScale x ≠ 0 := by
      rw [capNormalScale_eq hx.2.le]
      exact inv_ne_zero hx.1.ne'
    have hv := (smul_eq_zero.mp hz).resolve_left hs₀
    have h₀ : capEquation x / capDenominator (x 2) = 0 := congrArg (fun v : E2 => v 0) hv
    have hF : capEquation x = 0 := (div_eq_zero_iff.mp h₀).resolve_right (capDenominator_pos _).ne'
    exact (le_or_gt 1 ‖x‖).elim
      (fun hn => .inl ⟨hF, congrArg (fun v : E2 => v 1) hv, hn⟩)
      (fun hn => .inr (mem_ball_zero_iff.mpr hn))
  submersion x hx := by
    rw [mfderiv_eq_fderiv]
    exact capNormal_submersion hx

private theorem cap_collar_point {x : E4} (hx₀ : 0 < ‖x‖) (hx₂ : ‖x‖ < 2) :
    equatorialCapSurface.f x = equatorialUnknot.f x ∧
      (1 ≤ ‖x‖ → (x ∈ equatorialCapSurface.carrier ↔ x ∈ equatorialUnknot.cone)) := by
  have h₂ : x 2 < 2 := ((le_abs_self _).trans (PiLp.norm_apply_le x 2)).trans_lt hx₂
  have hr : capRadialSq x ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    unfold capRadialSq
    nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  have hp : capProfile (capRadialSq x) = 0 := by
    have hr' : capRadialSq x - 4 ≤ 0 := by nlinarith
    simp [capProfile, Real.smoothTransition.zero_of_nonpos hr']
  have hd : capDenominator (x 2) = 8 - x 2 := by
    unfold capDenominator
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    ring
  have he : capEquation x = x 2 * (8 - x 2) := by simp [capEquation, hp]
  have hne : 8 - x 2 ≠ 0 := by linarith
  refine ⟨?_, fun hn => ?_⟩
  · simp [equatorialCapSurface, capNormalScale_eq (show ‖x‖ ^ 2 ≤ 99 by nlinarith),
      he, hd, hne]
  · simp [equatorialCapSurface, he, hne, equatorialUnknot_cone, norm_pos_iff.mp hx₀, hn]

/-- The upper and lower cap sheets are graphs over a planar disk.
The two parametrizations run over the same disk before puncturing
(F l.1217–1227, 1299–1302). -/
def equatorialCapGraph (upper : Bool) (v : ℝ × ℝ) : E4 :=
  WithLp.toLp 2 ![v.1, v.2,
    4 + (if upper then 1 else -1) * Real.sqrt (16 - capProfile (v.1 ^ 2 + v.2 ^ 2)), 0]

private theorem capProfile_le (r : ℝ) (hr : 0 ≤ r) : capProfile r ≤ r :=
  mul_le_of_le_one_right hr (Real.smoothTransition.le_one _)

private theorem norm_sq_capGraph (upper : Bool) (v : ℝ × ℝ) :
    ‖equatorialCapGraph upper v‖ ^ 2 =
      v.1 ^ 2 + v.2 ^ 2 + (equatorialCapGraph upper v 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp [equatorialCapGraph]

private theorem equation_capGraph (upper : Bool) (v : ℝ × ℝ) (hv : v.1 ^ 2 + v.2 ^ 2 ≤ 16) :
    capEquation (equatorialCapGraph upper v) = 0 := by
  have hp := capProfile_le (v.1 ^ 2 + v.2 ^ 2) (by positivity)
  have hsq := Real.sq_sqrt (sub_nonneg.mpr (hp.trans hv))
  cases upper <;> simp [equatorialCapGraph, capEquation, capRadialSq] <;> nlinarith

/-- The punctured cap consists of the whole upper disk and the lower annulus.
The lower sheet has its radius-one disk removed at the incoming link
(F l.1217–1227, 1299–1302). -/
theorem equatorialCapSurface_eq_graphs :
    equatorialCapSurface.carrier =
      equatorialCapGraph true '' {v | v.1 ^ 2 + v.2 ^ 2 ≤ 16} ∪
        equatorialCapGraph false '' {v | 1 ≤ v.1 ^ 2 + v.2 ^ 2 ∧ v.1 ^ 2 + v.2 ^ 2 ≤ 16} := by
  ext x
  constructor
  · rintro ⟨hF, h₃, hn⟩
    have he : 16 - capProfile (capRadialSq x) = (x 2 - 4) ^ 2 := by
      have h := sub_eq_zero.mp hF
      nlinarith
    unfold capRadialSq at he
    have hr := (capEquation_bounds hF).1
    rcases le_total 4 (x 2) with hu | hl
    · refine .inl ⟨(x 0, x 1), hr, ?_⟩
      have hs := abs_of_nonneg (sub_nonneg.mpr hu)
      ext i
      fin_cases i <;> simp [equatorialCapGraph, he, Real.sqrt_sq_eq_abs, hs, h₃]
    · have hs := abs_of_nonpos (sub_nonpos.mpr hl)
      have hr' : 1 ≤ capRadialSq x := by
        by_contra! hlt
        have hf : capProfile (capRadialSq x) = 0 := by
          simp [capProfile, Real.smoothTransition.zero_of_nonpos
            (show capRadialSq x - 4 ≤ 0 by linarith)]
        have h₂ : x 2 = 0 := (mul_eq_zero.mp
          (by simpa only [capEquation, hf, sub_zero] using hF)).resolve_right (by linarith)
        have hn' : 1 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, h₂, h₃] at hn'
        unfold capRadialSq at hlt
        nlinarith
      refine .inr ⟨(x 0, x 1), ⟨hr', hr⟩, ?_⟩
      ext i
      fin_cases i <;> simp [equatorialCapGraph, he, Real.sqrt_sq_eq_abs, hs, h₃]
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · refine ⟨equation_capGraph true v hv, rfl, ?_⟩
      have ht : 4 ≤ equatorialCapGraph true v 2 := by simp [equatorialCapGraph]
      have hn := PiLp.norm_apply_le (equatorialCapGraph true v) (2 : Fin 4)
      exact le_trans (by norm_num) (ht.trans ((le_abs_self _).trans hn))
    · refine ⟨equation_capGraph false v hv.2, rfl, ?_⟩
      have hn := norm_sq_capGraph false v
      have := hv.1
      nlinarith [norm_nonneg (equatorialCapGraph false v), sq_nonneg (equatorialCapGraph false v 2)]

/-- The one-input ordinary cap has the very same incoming link and normal
coordinates as the equatorial cup. The argument is the prescribed local
label at that input (F l.1217–1227, 1299–1302). -/
def equatorialCap {H : FramedLink → Type} (label : H equatorialUnknot) :
    BallFilling H FramedLink.empty where
  n := 1
  chart _ := id
  link _ := equatorialUnknot
  label _ := label
  surface := equatorialCapSurface
  isBallChart _ := by
    have hs : (fun y : E4 => (1 : ℝ) • y) = id := funext (one_smul ℝ)
    exact hs ▸ isBallChart_smul 1 one_pos
  disjoint := Subsingleton.pairwise
  isFramedSurface := by
    change IsFramedSurface _ (⋃ _ : Fin 1, id '' ball (0 : E4) 1)
    simpa only [Set.image_id, iUnion_const] using cap_framed
  collar _ := by
    have h : sphere (0 : E4) 1 ⊆ {x | 0 < ‖x‖ ∧ ‖x‖ < 2} := by
      intro x hx
      change 0 < ‖x‖ ∧ ‖x‖ < 2
      rw [mem_sphere_zero_iff_norm.mp hx]
      norm_num
    have hopen : IsOpen {x : E4 | 0 < ‖x‖ ∧ ‖x‖ < 2} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    filter_upwards [hopen.mem_nhdsSet.mpr h] with y hy
    exact cap_collar_point hy.1 hy.2
  end_eq := by
    filter_upwards [(isCompact_closedBall (0 : E4) 10).compl_mem_cocompact] with x hx
    have hn : 10 < ‖x‖ := by simpa using hx
    have h₀ : capNormalScale x = 0 := by
      simp [capNormalScale,
        Real.smoothTransition.zero_of_nonpos (show 100 - ‖x‖ ^ 2 ≤ 0 by nlinarith)]
    refine ⟨by simp [FramedLink.toSurfaceData, FramedLink.empty, equatorialCapSurface, h₀], ?_⟩
    exact iff_of_false (fun h => by nlinarith [cap_norm_sq_le h.1 h.2.1])
      (by simp [FramedLink.toSurfaceData, FramedLink.empty])

end ExoticS4.Filling
