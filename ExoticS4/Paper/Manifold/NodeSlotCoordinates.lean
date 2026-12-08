/-
Angular changes of coordinates on the B and C node annuli.
-/
module

public import ExoticS4.Paper.Manifold.SeamSix
public import ExoticS4.Paper.Manifold.BundleLoops

/-!
# Node chart transitions

Across each twist annulus use the argument of the base coordinate to absorb
the slit transition. Over `B` the weights are `(1,2)` and over `C` they are
`(1,1)`. The same radius profile as the bundle gluing is used (X l.505–511,
537–539).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar

private theorem twist_comp_add (c : ℂ) (a b : ℝ) (f : ℂ) :
    twist c a twistProfile (twist c b twistProfile f) = twist c (a + b) twistProfile f := by
  nth_rw 1 [twist]
  rw [normSq_twist_sub, twist_sub, mul_assoc, ← Complex.exp_add]
  nth_rw 1 [twist]
  push_cast
  ring_nf

/-- Frame change on a node annulus, with the bundle's twist profile. -/
@[expose] noncomputable def nodeFrame (c : ℂ) (angle : ℂ → ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (twist c (angle p.2) twistProfile p.1, p.2)

/-- The principal argument is smooth in the slit plane. -/
theorem contDiffOn_nodeArg : ContDiffOn ℝ ∞ Complex.arg Complex.slitPlane :=
  fun z hz ↦ by
    have h : ContDiffWithinAt ℝ ∞ (Complex.imCLM ∘ Complex.log) Complex.slitPlane z :=
      (Complex.imCLM.contDiff.contDiffAt.comp z
        ((Complex.contDiffAt_log hz).restrict_scalars ℝ)).contDiffWithinAt
    have he : Complex.imCLM ∘ Complex.log = Complex.arg :=
      funext (fun x ↦ by simp only [Function.comp_apply, Complex.imCLM_apply, Complex.log_im])
    exact he ▸ h

/-- The opposite cut angle agrees above the real axis and adds one turn below. -/
@[expose] noncomputable def oppositeNodeArg (w : ℂ) : ℝ := Complex.arg (-w) + Real.pi

/-- The two lifts coincide in the upper overlap. -/
theorem oppositeNodeArg_upper {w : ℂ} (hw : 0 < w.im) : oppositeNodeArg w = Complex.arg w := by
  rw [oppositeNodeArg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw, sub_add_cancel]

/-- The opposite lift is one turn above the principal lift in the lower overlap. -/
theorem oppositeNodeArg_lower {w : ℂ} (hw : w.im < 0) :
    oppositeNodeArg w = Complex.arg w + 2 * Real.pi := by
  rw [oppositeNodeArg, Complex.arg_neg_eq_arg_add_pi_of_im_neg hw]
  ring

/-- The opposite argument is smooth in its own slit. -/
theorem contDiffOn_oppositeNodeArg : ContDiffOn ℝ ∞ oppositeNodeArg halfTurnSlitB :=
  (contDiffOn_nodeArg.comp contDiff_neg.contDiffOn fun _ hw ↦ hw).add contDiff_const.contDiffOn

/-- The B-node chart absorbs the actual half-twist on the overlap (X l.509). -/
theorem nodeFrameB_agree {f w : ℂ} (hw : w ∈ baseEndAnnulus 0) (him : w.im ≠ 0) :
    nodeFrame 0 (fun z ↦ Complex.arg z / 2) (f, w) =
      nodeFrame 0 (fun z ↦ oppositeNodeArg z / 2) (pw (-1) w f, w) := by
  rcases lt_or_gt_of_ne him with h | h
  · simp only [nodeFrame, pw_of_lowerLeft (-1) h (baseEndAnnulus_zero_re hw), halfTwist,
      neg_one_mul, oppositeNodeArg_lower h, twist_comp_add]
    congr 2
    ring
  · rw [pw_of_im_pos (-1) h]
    simp only [nodeFrame, oppositeNodeArg_upper h]

/-- The C-node chart absorbs the actual full twist on the overlap (X l.509). -/
theorem nodeFrameC_agree {f w : ℂ} (hw : w ∈ baseEndAnnulus 1) (him : w.im ≠ 0) :
    nodeFrame 2 (fun z ↦ oppositeNodeArg (z - 1)) (f, w) =
      nodeFrame 2 (fun z ↦ Complex.arg (z - 1)) (pw (-1) w f, w) := by
  rcases lt_or_gt_of_ne him with h | h
  · have hi : (w - 1).im < 0 := by simpa using h
    simp only [nodeFrame, oppositeNodeArg_lower hi, pw_of_lowerRight (-1) h
      (baseEndAnnulus_one_re hw), neg_neg, fullTwist, one_mul, twist_comp_add]
  · have hi : 0 < (w - 1).im := by simpa using h
    rw [pw_of_im_pos (-1) h]
    simp only [nodeFrame, oppositeNodeArg_upper hi]

/-- The frame change preserves the radius about the centre of its annulus. -/
theorem nodeFrame_radius (c : ℂ) (angle : ℂ → ℝ) (p : ℂ × ℂ) :
    ‖(nodeFrame c angle p).1 - c‖ = ‖p.1 - c‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [nodeFrame, ← Complex.normSq_eq_norm_sq, normSq_twist_sub]

/-- On the stationary side the node chart is literally the stationary chart. -/
theorem nodeFrame_outer {c : ℂ} (angle : ℂ → ℝ) {p : ℂ × ℂ} (h : 2 ≤ ‖p.1 - c‖) :
    nodeFrame c angle p = p :=
  Prod.ext (twist_of_ge c _ twistProfile_lt (by
    rw [Complex.normSq_eq_norm_sq]
    exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)).2 h)) rfl

/-- On the rotating side the node frame is the rigid angular formula. -/
theorem nodeFrame_inner {c : ℂ} (angle : ℂ → ℝ) {p : ℂ × ℂ} (h : ‖p.1 - c‖ ≤ 3 / 2) :
    nodeFrame c angle p = (c + (p.1 - c) * Complex.exp (angle p.2 * Complex.I), p.2) :=
  Prod.ext (twist_of_le c _ twistProfile_lt (by
    rw [Complex.normSq_eq_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)).2 h)) rfl

/-- An annulus spanning both the inner rigid and outer stationary regions. -/
@[expose] def nodeAnnulus (c : ℂ) : TopologicalSpace.Opens ℂ :=
  ⟨{f | 5 / 4 < ‖f - c‖ ∧ ‖f - c‖ < 9 / 4},
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)⟩

private theorem contDiff_normSq_complex : ContDiff ℝ ∞ (fun z : ℂ ↦ Complex.normSq z) := by
  rw [show (fun z : ℂ ↦ Complex.normSq z) = fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 from
    funext (fun z ↦ by simp [Complex.normSq_apply, sq])]
  exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

/-- A smoothly varying twist is smooth over its slit and throughout the twist annulus. -/
theorem contDiffOn_nodeFrame (c : ℂ) (V : Set ℂ) (angle : ℂ → ℝ)
    (h : ContDiffOn ℝ ∞ angle V) : ContDiffOn ℝ ∞ (nodeFrame c angle) (Prod.snd ⁻¹' V) := by
  have hθ : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ angle p.2) (Prod.snd ⁻¹' V) :=
    h.comp contDiff_snd.contDiffOn (fun _ hp ↦ hp)
  have hf : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ p.1 - c) := contDiff_fst.sub contDiff_const
  have hr : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ twistProfile (Complex.normSq (p.1 - c))) :=
    (contDiff_profile _ _).comp (contDiff_normSq_complex.comp hf)
  have ht : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ angle p.2 * twistProfile
      (Complex.normSq (p.1 - c))) (Prod.snd ⁻¹' V) := hθ.mul hr.contDiffOn
  have hex : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦
      Complex.exp (↑(angle p.2 * twistProfile (Complex.normSq (p.1 - c))) * Complex.I))
      (Prod.snd ⁻¹' V) :=
    Complex.contDiff_exp.comp_contDiffOn
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn ht).mul contDiff_const.contDiffOn)
  exact (contDiff_const.contDiffOn.add (hf.contDiffOn.mul hex)).prodMk contDiff_snd.contDiffOn

/-- The node coordinate change over a smooth angular branch, with its exact inverse. -/
noncomputable def nodeFrameChart (c : ℂ) (V : TopologicalSpace.Opens ℂ) (angle : ℂ → ℝ)
    (h : ContDiffOn ℝ ∞ angle V) : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := nodeFrame c angle
  invFun := nodeFrame c (fun v ↦ -angle v)
  source := (nodeAnnulus c : Set ℂ) ×ˢ (V : Set ℂ)
  target := (nodeAnnulus c : Set ℂ) ×ˢ (V : Set ℂ)
  map_source' p hp := by
    change (5 / 4 < ‖(nodeFrame c angle p).1 - c‖ ∧ ‖(nodeFrame c angle p).1 - c‖ < 9 / 4) ∧ _
    rw [nodeFrame_radius]
    exact hp
  map_target' p hp := by
    change (5 / 4 < ‖(nodeFrame c (fun v ↦ -angle v) p).1 - c‖ ∧
      ‖(nodeFrame c (fun v ↦ -angle v) p).1 - c‖ < 9 / 4) ∧ _
    rw [nodeFrame_radius]
    exact hp
  left_inv' p _ := Prod.ext (twist_neg_twist c _ _ _) rfl
  right_inv' p _ := Prod.ext (twist_twist_neg c _ _ _) rfl
  open_source := (nodeAnnulus c).isOpen.prod V.isOpen
  open_target := (nodeAnnulus c).isOpen.prod V.isOpen
  continuousOn_toFun := (contDiffOn_nodeFrame c V angle h).continuousOn.mono fun _ hp ↦ hp.2
  continuousOn_invFun := (contDiffOn_nodeFrame c V _ h.neg).continuousOn.mono fun _ hp ↦ hp.2

/-- Both maps of a node coordinate change are smooth. -/
theorem nodeFrameChart_smooth (c : ℂ) (V : TopologicalSpace.Opens ℂ) (angle : ℂ → ℝ)
    (h : ContDiffOn ℝ ∞ angle V) :
    ContDiffOn ℝ ∞ (nodeFrameChart c V angle h) (nodeFrameChart c V angle h).source ∧
    ContDiffOn ℝ ∞ (nodeFrameChart c V angle h).symm (nodeFrameChart c V angle h).target :=
  ⟨(contDiffOn_nodeFrame c V angle h).mono fun _ hp ↦ hp.2,
    (contDiffOn_nodeFrame c V _ h.neg).mono fun _ hp ↦ hp.2⟩

/-- Exact target of the angular chart. -/
theorem nodeFrameChart_target (c : ℂ) (V : TopologicalSpace.Opens ℂ) (angle : ℂ → ℝ)
    (h : ContDiffOn ℝ ∞ angle V) : (nodeFrameChart c V angle h).target =
    (nodeAnnulus c : Set ℂ) ×ˢ (V : Set ℂ) := by rw [nodeFrameChart]

/-- Exact source of the angular chart. -/
theorem nodeFrameChart_source (c : ℂ) (V : TopologicalSpace.Opens ℂ) (angle : ℂ → ℝ)
    (h : ContDiffOn ℝ ∞ angle V) : (nodeFrameChart c V angle h).source =
    (nodeAnnulus c : Set ℂ) ×ˢ (V : Set ℂ) := by rw [nodeFrameChart]

/-- Formula of the chart on its source. -/
theorem nodeFrameChart_apply (c : ℂ) (V : TopologicalSpace.Opens ℂ) (angle : ℂ → ℝ)
    (h : ContDiffOn ℝ ∞ angle V) (p : ℂ × ℂ) :
    nodeFrameChart c V angle h p = nodeFrame c angle p := by
  rw [nodeFrameChart]
  rfl

/-- Formula of its inverse on the target. -/
theorem nodeFrameChart_symm_apply (c : ℂ) (V : TopologicalSpace.Opens ℂ) (angle : ℂ → ℝ)
    (h : ContDiffOn ℝ ∞ angle V) (p : ℂ × ℂ) :
    (nodeFrameChart c V angle h).symm p = nodeFrame c (fun z ↦ -angle z) p := by
  rw [nodeFrameChart]
  rfl

/-- Angular winding of a positive outer leg of a rotating node. On the B side
use `turns = 2`, and on the C side use `turns = 1` (X l.537–539). -/
@[expose] noncomputable def nodeOuterCoordinate (c b : ℂ) (turns : ℕ) (p : ℂ × ℂ) : ℂ :=
  (p.2 - b) / (p.1 - c) ^ turns

/-- Coordinate formula for the outer-leg projection of a torus slope. In
`(fiber angle, base angle)` coordinates it has degree `a - turns*d`. -/
theorem nodeOuterCoordinate_slope (c b : ℂ) (turns : ℕ) (a d : ℤ) (u : Circle)
    (p : ℂ × ℂ) :
    nodeOuterCoordinate c b turns
      (c + (u : ℂ) ^ d * (p.1 - c), b + (u : ℂ) ^ a * (p.2 - b)) =
      (u : ℂ) ^ (a - (turns : ℤ) * d) * nodeOuterCoordinate c b turns p := by
  have hpow : ((u : ℂ) ^ d) ^ turns = (u : ℂ) ^ ((turns : ℤ) * d) := by
    rw [mul_comm (turns : ℤ) d, zpow_mul, zpow_natCast]
  simp only [nodeOuterCoordinate, add_sub_cancel_left, mul_pow, hpow,
    zpow_sub₀ u.coe_ne_zero, div_eq_mul_inv, mul_inv]
  ac_rfl

private theorem sqrt_node_angle {w : ℂ} (hw : w ≠ 0) :
    Complex.sqrt w = (Real.sqrt ‖w‖ : ℂ) * Complex.exp ((Complex.arg w / 2 : ℝ) * Complex.I) := by
  have h := Complex.re_add_im (Complex.log w)
  rw [Complex.log_re, Complex.log_im] at h
  rw [sqrt_eq_exp hw, ← h, show ((Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I) / 2 =
    (↑(Real.log ‖w‖ / 2) : ℂ) + (↑(Complex.arg w / 2) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Real.exp_half, Real.exp_log (norm_pos_iff.mpr hw)]

/-- On the inner B annulus the principal node angle reads the actual half-turn
coordinate after the positive radial rescaling (X l.509, 537–539). -/
theorem nodeFrameB_innerA {p : ℂ × ℂ} (hw : p.2 ≠ 0) (hf : ‖p.1‖ ≤ 3 / 2) :
    (Real.sqrt ‖p.2‖ : ℂ) * (nodeFrame 0 (fun w ↦ Complex.arg w / 2) p).1 =
      p.1 * Complex.sqrt p.2 := by
  rw [nodeFrame_inner _ (by simpa only [sub_zero] using hf), sqrt_node_angle hw]
  simp only [sub_zero, zero_add]
  ac_rfl

/-- On the other B slit the same formula uses the opposite-slit root. -/
theorem nodeFrameB_innerB {p : ℂ × ℂ} (hw : p.2 ≠ 0) (hf : ‖p.1‖ ≤ 3 / 2) :
    (Real.sqrt ‖p.2‖ : ℂ) * (nodeFrame 0 (fun w ↦ oppositeNodeArg w / 2) p).1 =
      p.1 * halfTurnRootB p.2 := by
  rw [nodeFrame_inner _ (by simpa only [sub_zero] using hf), halfTurnRootB,
    sqrt_node_angle (neg_ne_zero.mpr hw)]
  simp only [oppositeNodeArg, sub_zero, zero_add, norm_neg]
  rw [show (↑((Complex.arg (-p.2) + Real.pi) / 2) : ℂ) * Complex.I =
      (↑(Complex.arg (-p.2) / 2) : ℂ) * Complex.I + (Real.pi / 2 : ℂ) * Complex.I
      by push_cast; ring, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  ac_rfl

private theorem principal_angle_exp {w : ℂ} (hw : w ≠ 0) :
    Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w / (‖w‖ : ℂ) := by
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'), mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I w

private theorem opposite_angle_exp {w : ℂ} (hw : w ≠ 0) :
    Complex.exp ((oppositeNodeArg w : ℂ) * Complex.I) = w / (‖w‖ : ℂ) := by
  rw [oppositeNodeArg, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
    principal_angle_exp (neg_ne_zero.mpr hw)]
  simp [neg_div]

/-- In the inner C annulus both slit frames rotate the fibre by the unit
direction of the base displacement (X l.505–509, 537–539). -/
theorem nodeFrameC_inner_coordinates {p : ℂ × ℂ} (hw : p.2 ≠ 1) (hf : ‖p.1 - 2‖ ≤ 3 / 2) :
    let q := (2 + (p.1 - 2) * ((p.2 - 1) / (‖p.2 - 1‖ : ℂ)), p.2)
    nodeFrame 2 (fun w ↦ Complex.arg (w - 1)) p = q ∧
      nodeFrame 2 (fun w ↦ oppositeNodeArg (w - 1)) p = q := by
  simp only [nodeFrame_inner _ hf, principal_angle_exp (sub_ne_zero.mpr hw),
    opposite_angle_exp (sub_ne_zero.mpr hw), and_self]

/-- On the inner C annulus the rotating-disk outer coordinate is the node
projection divided by the positive base radius (X l.509, 537–539). -/
theorem nodeFrameC_inner {p : ℂ × ℂ} (hw : p.2 ≠ 1) (hf : ‖p.1 - 2‖ ≤ 3 / 2) :
    nodeOuterCoordinate 2 1 1 (nodeFrame 2 (fun w ↦ Complex.arg (w - 1)) p) =
      (‖p.2 - 1‖ : ℂ) / (p.1 - 2) ∧
    nodeOuterCoordinate 2 1 1 (nodeFrame 2 (fun w ↦ oppositeNodeArg (w - 1)) p) =
      (‖p.2 - 1‖ : ℂ) / (p.1 - 2) := by
  have hn := sub_ne_zero.mpr hw
  have h : (p.2 - 1) / ((p.1 - 2) * ((p.2 - 1) / (‖p.2 - 1‖ : ℂ))) =
      (‖p.2 - 1‖ : ℂ) / (p.1 - 2) := by
    calc
      _ = ((p.2 - 1) * (p.2 - 1)⁻¹) * ((‖p.2 - 1‖ : ℂ) * (p.1 - 2)⁻¹) := by
        simp only [div_eq_mul_inv, mul_inv, inv_inv]
        ac_rfl
      _ = _ := by rw [mul_inv_cancel₀ hn, one_mul, div_eq_mul_inv]
  constructor
  · rw [nodeFrame_inner _ hf]
    simpa only [nodeOuterCoordinate, principal_angle_exp hn, add_sub_cancel_left, pow_one] using h
  · rw [nodeFrame_inner _ hf]
    simpa only [nodeOuterCoordinate, opposite_angle_exp hn, add_sub_cancel_left, pow_one] using h

end ExoticS4.KnotBar
