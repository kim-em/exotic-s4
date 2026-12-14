module

public import ExoticS4.Lib.Movie.FoamZipOrderedBinding
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation

/-!
# Separating the saddle from the pocket in the reflected zip

For the reflected zip of BHPW l.1578–1581, a height displacement
supported inside the thickened disk fixes the binding and the red
facet pointwise. On the inner blue saddle it separates the two
critical heights.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FoamZipModel

open ExoticS4.Gl2.Blanchet FoamSaddleModel Set
open scoped ContDiff Manifold NNReal Topology

/-- The ambient bump is supported away from the chronological and radial
product collars (BHPW l.597–620, 1578–1581). -/
def unzipBump : ContDiffBump ((0 : DiskPlane), (1 / 2 : ℝ)) where
  rIn := 1 / 16
  rOut := 1 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The displacement tilts the saddle height and fixes the entire
diagonal plane (BHPW l.1578–1581). -/
def unzipDisplacement (z : DiskPlane × ℝ) : DiskPlane × ℝ :=
  (0, (z.1 0 - z.1 1) * unzipBump z)

private theorem contDiff_unzipDisplacement : ContDiff ℝ ∞ unzipDisplacement :=
  contDiff_const.prodMk ((
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst)).mul
        unzipBump.contDiff)

private theorem hasCompactSupport_unzipDisplacement : HasCompactSupport unzipDisplacement := by
  apply HasCompactSupport.mono' unzipBump.hasCompactSupport
  exact fun z hz => subset_tsupport _ (fun h => hz (by simp [unzipDisplacement, h]))

/-- A small multiple of the displacement gives a smooth ambient
diffeomorphism. The formula for the inverse comes from the smooth
Lipschitz perturbation construction (BHPW l.1578–1581). -/
theorem exists_unzipTilt :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ε : ℝ, |ε| < δ →
        ∃ e : (DiskPlane × ℝ) ≃ₘ^∞⟮𝓘(ℝ, DiskPlane × ℝ),
          𝓘(ℝ, DiskPlane × ℝ)⟯ (DiskPlane × ℝ),
          ∀ z, e z = z + ε • unzipDisplacement z := by
  obtain ⟨K, hK⟩ := contDiff_unzipDisplacement.lipschitzWith_of_hasCompactSupport
    hasCompactSupport_unzipDisplacement (by simp)
  refine ⟨(K + 1 : ℝ)⁻¹, by positivity, ?_⟩
  intro ε hε
  have hsmall : ‖ε‖₊ * K < 1 := by
    exact_mod_cast (show |ε| * (K : ℝ) < 1 from
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg ε)).trans_lt
        ((lt_div_iff₀ (show (0 : ℝ) < K + 1 by positivity)).mp (by
          simpa only [one_div] using hε)))
  exact ⟨((lipschitzWith_smul ε).comp hK).idAddDiffeomorph hsmall
    (contDiff_const.smul contDiff_unzipDisplacement) (by simp), fun z =>
      congrFun (LipschitzWith.coe_idAddDiffeomorph _ _ _ _) z⟩

/-- The displacement is jointly smooth in its parameter and the
ambient point (BHPW l.1578–1581). -/
theorem contDiff_unzipTilt :
    ContDiff ℝ ∞ (fun q : ℝ × (DiskPlane × ℝ) => q.2 + q.1 • unzipDisplacement q.2) :=
  contDiff_snd.add (contDiff_fst.smul (contDiff_unzipDisplacement.comp contDiff_snd))

/-- The tilt is the identity on the entire diagonal plane, so it
fixes both the red disk and the binding throughout the motion
(BHPW l.1578–1581). -/
theorem unzipTilt_eq_self_of_diagonal (ε : ℝ) {z : DiskPlane × ℝ}
    (hz : z.1 0 = z.1 1) : z + ε • unzipDisplacement z = z := by
  simp [unzipDisplacement, hz]

/-- The tilt is the identity outside its prescribed middle ball,
including whole neighbourhoods of all corners (BHPW l.597–620). -/
theorem unzipTilt_eq_self_of_le_dist (ε : ℝ) {z : DiskPlane × ℝ}
    (hz : 1 / 8 ≤ dist z (0, 1 / 2)) : z + ε • unzipDisplacement z = z := by
  simp [unzipDisplacement, unzipBump.zero_of_le_dist hz]

/-- Every parameter fixes the complete reflected red facet, including
its marked edge (BHPW l.1578–1581). -/
theorem unzipTilt_fix_red (ε : ℝ) :
    EqOn (fun z => z + ε • unzipDisplacement z) id unzipRed := by
  rintro _ ⟨z, hz, rfl⟩
  exact unzipTilt_eq_self_of_diagonal ε hz.1.1

/-- Every parameter fixes the complete reflected binding pointwise
(BHPW l.1578–1581). -/
theorem unzipTilt_fix_binding (ε : ℝ) :
    EqOn (fun z => z + ε • unzipDisplacement z) id (DiskPlacement.reflect '' binding) := by
  rintro _ ⟨z, hz, rfl⟩
  exact unzipTilt_eq_self_of_diagonal ε hz.2

/-- The deformed blue surface still attaches to the entire reflected
red facet along precisely the original binding (BHPW l.478–487 and
l.1578–1581). -/
theorem unzipTilt_blue_inter_red {ε : ℝ}
    (h : Function.Injective (fun z => z + ε • unzipDisplacement z)) :
    ((fun z => z + ε • unzipDisplacement z) '' (DiskPlacement.reflect '' saddle)) ∩ unzipRed =
      DiskPlacement.reflect '' binding := by
  calc
    _ = (fun z => z + ε • unzipDisplacement z) ''
        ((DiskPlacement.reflect '' saddle) ∩ unzipRed) := by
          rw [image_inter h, (unzipTilt_fix_red ε).image_eq_self]
    _ = _ := by
      rw [unzipRed, ← image_inter DiskPlacement.reflect_involutive.injective,
        inter_comm saddle red, red_inter_saddle, (unzipTilt_fix_binding ε).image_eq_self]

/-- The inner blue saddle is a graph after chronological reflection
(BHPW l.1555–1563, 1578–1581). -/
def reflectedSaddlePoint (p : DiskPlane) : DiskPlane × ℝ :=
  (p, 1 / 2 - p 0 * p 1 / 4)

private theorem abs_coordinate_product_le {p : DiskPlane} {r : ℝ} (hp : ‖p‖ ≤ r) :
    |p 0 * p 1| ≤ r ^ 2 :=
  calc
    |p 0 * p 1| = |p 0| * |p 1| := abs_mul _ _
    _ ≤ r * r := mul_le_mul
      ((PiLp.norm_apply_le p 0).trans hp) ((PiLp.norm_apply_le p 1).trans hp)
      (abs_nonneg _) ((norm_nonneg _).trans hp)
    _ = r ^ 2 := (sq r).symm

/-- The polynomial graph parametrizes actual points of the reflected
blue saddle on the inner disk (BHPW l.1578–1581). -/
theorem reflectedSaddlePoint_mem {p : DiskPlane} (hp : ‖p‖ ≤ 1 / 8) :
    reflectedSaddlePoint p ∈ DiskPlacement.reflect '' saddle := by
  refine ⟨(p, 1 / 2 + p 0 * p 1 / 4), ?_, ?_⟩
  · have hxy := abs_le.mp (abs_coordinate_product_le hp)
    have ht : 1 / 2 + p 0 * p 1 / 4 ∈ Icc (3 / 8 : ℝ) (5 / 8) :=
      ⟨by linarith [hxy.1], by linarith [hxy.2]⟩
    exact ⟨(equation_middle (by nlinarith [norm_nonneg p]) ht).mpr rfl,
      by simpa only [DiskPlacement.cylinder, mem_prod, webDisk, Metric.mem_closedBall,
        dist_zero_right, mem_Icc] using
        (show ‖p‖ ≤ 1 ∧ 0 ≤ 1 / 2 + p 0 * p 1 / 4 ∧ 1 / 2 + p 0 * p 1 / 4 ≤ 1 from
          ⟨by linarith, by linarith [ht.1], by linarith [ht.2]⟩)⟩
  · exact Prod.ext rfl (by dsimp [DiskPlacement.reflect, DiskPlacement.changeHeight,
      reflectedSaddlePoint]; ring)

/-- On the smaller ball the new blue height is in exact saddle normal
form and its constant term is below the binding maximum (BHPW
l.1578–1581). -/
theorem unzipTilt_saddle_height (ε : ℝ) {p : DiskPlane} (hp : ‖p‖ ≤ 1 / 16) :
    (reflectedSaddlePoint p + ε • unzipDisplacement (reflectedSaddlePoint p)).2 =
      1 / 2 - 4 * ε ^ 2 - (p 0 + 4 * ε) * (p 1 - 4 * ε) / 4 := by
  have h : unzipBump (reflectedSaddlePoint p) = 1 := by
    apply unzipBump.one_of_mem_closedBall
    simp only [Metric.mem_closedBall, dist_eq_norm, reflectedSaddlePoint, Prod.mk_sub_mk,
      Prod.norm_def, sub_zero, max_le_iff, Real.norm_eq_abs, unzipBump]
    exact ⟨hp, by
      have hxy := abs_le.mp (abs_coordinate_product_le hp)
      exact abs_le.mpr ⟨by linarith [hxy.2], by linarith [hxy.1]⟩⟩
  change 1 / 2 - p 0 * p 1 / 4 + ε * ((p 0 - p 1) * unzipBump (reflectedSaddlePoint p)) = _
  rw [h]
  ring

/-- On the branch containing the pocket, the diagonal coordinate and
chronological height recover the transverse coordinate by the
positive square root. The saddle lies at the end of this branch
(BHPW l.1578–1581). -/
theorem unzipTilt_pocket_transverse (ε : ℝ) {p : DiskPlane} (hp : ‖p‖ ≤ 1 / 16)
    (hbranch : 0 < (p 0 - p 1) / 2 + 4 * ε) :
    let t := (reflectedSaddlePoint p + ε • unzipDisplacement (reflectedSaddlePoint p)).2
    (p 0 - p 1) / 2 =
      Real.sqrt (16 * ε ^ 2 + ((p 0 + p 1) / 2) ^ 2 + 4 * (t - 1 / 2)) - 4 * ε := by
  have hsq : ((p 0 - p 1) / 2 + 4 * ε) ^ 2 =
      16 * ε ^ 2 + ((p 0 + p 1) / 2) ^ 2 + 4 *
        ((reflectedSaddlePoint p + ε • unzipDisplacement (reflectedSaddlePoint p)).2 - 1 / 2) := by
    rw [unzipTilt_saddle_height ε hp]
    ring
  dsimp only
  rw [← hsq, Real.sqrt_sq hbranch.le]
  ring

/-- The reflected binding keeps its unique maximum at height one
half (BHPW l.1578–1581). -/
theorem reflectedBindingPoint_height (u : ℝ) :
    (DiskPlacement.reflect (bindingPoint u)).2 = 1 / 2 - u ^ 2 / 2 := by
  dsimp [DiskPlacement.reflect, DiskPlacement.changeHeight, bindingPoint, redPoint]
  ring

/-- A small nonzero tilt moves the critical point of the inner blue
saddle off the binding and strictly below its maximum. The saddle
point is on the negative blue facet for positive tilt and on the
positive blue facet for negative tilt (BHPW Figure 1, l.478–487 and
l.1578–1581). -/
theorem unzipTilt_saddle_precedes_binding {ε : ℝ} (hε : ε ≠ 0) (hsmall : |ε| < 1 / 128) :
    let p : DiskPlane := !₂[-4 * ε, 4 * ε]
    reflectedSaddlePoint p ∈ DiskPlacement.reflect '' saddle ∧
      (p 0 < p 1 ↔ 0 < ε) ∧
      (reflectedSaddlePoint p + ε • unzipDisplacement (reflectedSaddlePoint p)).2 =
        1 / 2 - 4 * ε ^ 2 ∧
      1 / 2 - 4 * ε ^ 2 < (DiskPlacement.reflect (bindingPoint 0)).2 := by
  let p : DiskPlane := !₂[-4 * ε, 4 * ε]
  have hp : ‖p‖ ≤ 1 / 16 := by
    rw [← sq_le_sq₀ (norm_nonneg p) (by norm_num : (0 : ℝ) ≤ 1 / 16), norm_sq_coordinates]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    have he := abs_lt.mp hsmall
    nlinarith [mul_nonneg (sub_nonneg.mpr he.1.le) (sub_nonneg.mpr he.2.le)]
  refine ⟨reflectedSaddlePoint_mem (hp.trans (by norm_num)), ?_, ?_, ?_⟩
  · change -4 * ε < 4 * ε ↔ _
    constructor <;> intro h <;> linarith
  · rw [unzipTilt_saddle_height ε hp]
    change _ - (-4 * ε + 4 * ε) * (4 * ε - 4 * ε) / 4 = _
    ring
  · rw [reflectedBindingPoint_height]
    nlinarith [sq_pos_of_ne_zero hε]

/-- Both actual reflected binding endpoints in the middle section
are on the small diagonal of the saddle model. The formula includes
every point of the binding at that height (BHPW l.1578–1581). -/
theorem unzipMiddle_binding_iff {ε : ℝ} (hε : |ε| ≤ 1 / 128) (p : DiskPlane) :
    (p, 1 / 2 - 2 * ε ^ 2) ∈ DiskPlacement.reflect '' binding ↔
      p 0 = p 1 ∧ (p 0) ^ 2 = 8 * ε ^ 2 := by
  have hs : ε ^ 2 ≤ (1 / 128 : ℝ) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg ε) (by norm_num)).mpr hε
  have ht : 1 / 2 + 2 * ε ^ 2 ∈ Icc (3 / 8 : ℝ) (5 / 8) :=
    ⟨by nlinarith, by nlinarith only [hs]⟩
  constructor
  · rintro ⟨⟨q, t⟩, hz, he⟩
    have hq : q = p := congrArg Prod.fst he
    have hheight : t = 1 / 2 + 2 * ε ^ 2 := by
      have h := congrArg Prod.snd he
      change 1 - t = 1 / 2 - 2 * ε ^ 2 at h
      linarith
    subst q t
    have hxy : p 0 = p 1 := hz.2
    have hEq : equation (p, 1 / 2 + 2 * ε ^ 2) = 0 := hz.1.1
    have hle : (p 0) ^ 2 ≤ 8 * ε ^ 2 := by
      rw [equation, timeCoefficient_middle ht] at hEq
      change p 0 * p 1 - (4 * (1 / 2 + 2 * ε ^ 2) - 2) * cutoff (‖p‖ ^ 2) = 0 at hEq
      rw [← hxy] at hEq
      nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr (cutoff_le_one (‖p‖ ^ 2)))]
    have hp : ‖p‖ ^ 2 ≤ 1 / 4 := by
      rw [norm_sq_coordinates, ← hxy]
      nlinarith only [hs, hle]
    exact ⟨hxy, by have h := (equation_middle hp ht).mp hEq; rw [← hxy] at h; nlinarith⟩
  · rintro ⟨hxy, hsq⟩
    refine ⟨(p, 1 / 2 + 2 * ε ^ 2), ⟨?_, hxy⟩, ?_⟩
    · have hp : ‖p‖ ^ 2 ≤ 1 / 4 := by
        rw [norm_sq_coordinates, ← hxy]
        nlinarith only [hs, hsq]
      exact ⟨(equation_middle hp ht).mpr (by rw [← hxy]; nlinarith only [hsq]),
        by simpa only [DiskPlacement.cylinder, mem_prod, webDisk, Metric.mem_closedBall,
          dist_zero_right, mem_Icc] using
          (show ‖p‖ ≤ 1 ∧ 0 ≤ 1 / 2 + 2 * ε ^ 2 ∧ 1 / 2 + 2 * ε ^ 2 ≤ 1 from
            ⟨by nlinarith [norm_nonneg p], by linarith [ht.1], by linarith [ht.2]⟩)⟩
    · exact Prod.ext rfl (by dsimp [DiskPlacement.reflect, DiskPlacement.changeHeight]; ring)

/-- The actual reflected binding at the intermediate height lies on
the branch whose translated first coordinate is positive (BHPW
l.1578–1581). -/
theorem unzipMiddle_binding_on_branch {ε : ℝ} (hε : 0 < ε) (hsmall : |ε| ≤ 1 / 128)
    {p : DiskPlane} (h : (p, 1 / 2 - 2 * ε ^ 2) ∈ DiskPlacement.reflect '' binding) :
    0 < p 0 + 4 * ε ∧ p 1 - 4 * ε < 0 := by
  obtain ⟨hxy, hsq⟩ := (unzipMiddle_binding_iff hsmall p).mp h
  have habs : |p 0| < 4 * ε := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity), sq_abs, hsq]
    nlinarith only [sq_pos_of_pos hε]
  exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩

end ExoticS4.Movie.FoamZipModel
