module

public import ExoticS4.Lib.Movie.PoleSweepCuts
public import ExoticS4.Lib.Movie.PhysicalReadingSeams
public import ExoticS4.Lib.Movie.TubeClock
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Euclidean.Inversion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Relative placement of a meridional core

In the oriented inversion chart, an exterior outside a source ball stays
inside a fixed smaller ball in the reading. A short straight meridional
core stays outside that smaller ball throughout the turn. At any coincident
planar projection it passes strictly in front on the first half and strictly
behind on the reversed second half. See F l.590–598 and MWW Lemma 4.11.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.PolePlacement

open Set EuclideanGeometry TauCeti
open scoped ContDiff Manifold Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The circular pole path in the normal plane of the straight strand. -/
def meridianPole (r t : ℝ) : E3 :=
  WithLp.toLp 2 ![0, r * Real.cos (2 * Real.pi * t), r * Real.sin (2 * Real.pi * t)]

/-- The fixed reversing change of axes after Euclidean inversion. -/
def sweepAxes (z : E3) : E3 := WithLp.toLp 2 ![-z 1, z 0, -z 2]

private def sweepAxesLinear : E3 →ₗ[ℝ] E3 where
  toFun := sweepAxes
  map_add' x y := by
    ext i
    fin_cases i <;> simp [sweepAxes, add_comm]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [sweepAxes]

private theorem det_sweepAxesLinear : LinearMap.det sweepAxesLinear = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  norm_num [b, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, sweepAxesLinear, sweepAxes]

private theorem norm_sweepAxes (z : E3) : ‖sweepAxes z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [sweepAxes, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_comm]

/-- The pole path has constant radius in the transverse disk (MWW Lemma 4.11). -/
theorem norm_meridianPole {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖meridianPole r t‖ = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr]
  simp [meridianPole, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mul_pow,
    ← mul_add, Real.cos_sq_add_sin_sq]

/-- F l.590–598 and MWW Lemma 4.11. The chosen oriented inversion acts
on exterior points by the same coordinate change as on the straight arc. -/
def meridianRead (r t : ℝ) (x : E3) : E3 :=
  sweepAxes (inversion (0 : E3) 1 (x - meridianPole r t))

/-- The punctured reading preserves ambient orientation: both the
inversion and the fixed axis change have negative determinants
(MWW Definition 4.10 and Lemma 4.11). -/
theorem det_fderiv_meridianRead_pos {r t : ℝ} {x : E3} (hx : x ≠ meridianPole r t) :
    0 < LinearMap.det (fderiv ℝ (meridianRead r t) x : E3 →ₗ[ℝ] E3) := by
  let A := sweepAxesLinear.toContinuousLinearMap
  have hd := (hasFDerivAt_inversion (R := (1 : ℝ)) (sub_ne_zero.mpr hx)).comp x
    ((hasFDerivAt_id x).sub_const (meridianPole r t))
  have hFull : fderiv ℝ (meridianRead r t) x =
      A.comp (fderiv ℝ (inversion (0 : E3) 1) (x - meridianPole r t)) := by
    exact (A.hasFDerivAt.comp x hd).fderiv.trans (by
      rw [(hasFDerivAt_inversion (R := (1 : ℝ)) (sub_ne_zero.mpr hx)).fderiv]
      simp)
  rw [hFull, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  change 0 < LinearMap.det sweepAxesLinear *
    LinearMap.det (fderiv ℝ (inversion (0 : E3) 1) (x - meridianPole r t) : E3 →ₗ[ℝ] E3)
  rw [det_sweepAxesLinear, neg_one_mul, neg_pos]
  exact det_fderiv_inversion_neg one_ne_zero (sub_ne_zero.mpr hx)

/-- Undo the oriented inversion and put the pole translation back.
The formula recovers the source points and their ordered normal values. -/
def meridianUnread (r t : ℝ) (y : E3) : E3 :=
  inversion (0 : E3) 1 (WithLp.toLp 2 ![y 1, -y 0, -y 2]) + meridianPole r t

@[simp] theorem meridianUnread_read (r t : ℝ) (x : E3) :
    meridianUnread r t (meridianRead r t x) = x := by
  have hAxes (z : E3) :
      WithLp.toLp 2 ![sweepAxes z 1, -sweepAxes z 0, -sweepAxes z 2] = z := by
    ext j
    fin_cases j <;> simp [sweepAxes]
  rw [meridianUnread, meridianRead, hAxes, inversion_inversion _ one_ne_zero, sub_add_cancel]

@[simp] theorem meridianRead_unread (r t : ℝ) (y : E3) :
    meridianRead r t (meridianUnread r t y) = y := by
  rw [meridianRead, meridianUnread, add_sub_cancel_right, inversion_inversion _ one_ne_zero]
  ext j
  fin_cases j <;> simp [sweepAxes]

private theorem contDiff_meridianPole (r : ℝ) : ContDiff ℝ ∞ (meridianPole r) := by
  rw [contDiff_euclidean]
  have h : ContDiff ℝ ∞ (fun t : ℝ => 2 * Real.pi * t) := contDiff_const.mul contDiff_id
  intro j
  fin_cases j
  · exact contDiff_const
  · exact contDiff_const.mul h.cos
  · exact contDiff_const.mul h.sin

private theorem contDiff_sweepAxes : ContDiff ℝ ∞ sweepAxes := by
  rw [contDiff_euclidean]
  have h := contDiff_euclidean.mp (contDiff_id : ContDiff ℝ ∞ (id : E3 → E3))
  intro j
  fin_cases j
  · exact (h 1).neg
  · exact h 0
  · exact (h 2).neg

/-- Joint smoothness in height and space everywhere off the pole graph
(MWW Definition 4.10). -/
theorem contDiffAt_meridianRead {r : ℝ} {p : ℝ × E3}
    (hp : p.2 ≠ meridianPole r p.1) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E3 => meridianRead r z.1 z.2) p := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × E3 => z.2 - meridianPole r z.1) :=
    contDiff_snd.sub ((contDiff_meridianPole r).comp contDiff_fst)
  exact contDiff_sweepAxes.contDiffAt.comp p
    (contDiffAt_const.inversion contDiffAt_const h.contDiffAt (sub_ne_zero.mpr hp))

private theorem meridianUnread_zero (r t : ℝ) :
    meridianUnread r t 0 = meridianPole r t := by
  rw [meridianUnread, show (WithLp.toLp 2 ![(0 : E3) 1, -(0 : E3) 0, -(0 : E3) 2] : E3) =
    0 from by ext j; fin_cases j <;> simp, inversion_self, zero_add]

/-- Only the removed pole has padded coordinate zero in the finite chart. -/
theorem meridianRead_ne_zero {r t : ℝ} {x : E3} (hx : x ≠ meridianPole r t) :
    meridianRead r t x ≠ 0 := fun h =>
  hx ((meridianUnread_read r t x).symm.trans (h ▸ meridianUnread_zero r t))

/-- The inverse is jointly smooth off the omitted point. -/
theorem contDiffAt_meridianUnread_joint {r : ℝ} {p : ℝ × E3} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E3 => meridianUnread r z.1 z.2) p := by
  let axes : E3 → E3 := fun z => WithLp.toLp 2 ![z 1, -z 0, -z 2]
  have haxes : ContDiff ℝ ∞ axes := by
    rw [contDiff_euclidean]
    have h := contDiff_euclidean.mp (contDiff_id : ContDiff ℝ ∞ (id : E3 → E3))
    intro j
    fin_cases j
    · exact h 1
    · exact (h 0).neg
    · exact (h 2).neg
  have hne : axes p.2 ≠ 0 := fun h =>
    hp (by
      have hinv : sweepAxes (axes p.2) = p.2 := by
        ext j
        fin_cases j <;> simp [sweepAxes, axes]
      rw [← hinv, h]
      ext j
      fin_cases j <;> simp [sweepAxes])
  exact (contDiffAt_const.inversion contDiffAt_const
    (haxes.comp contDiff_snd).contDiffAt hne).add
      ((contDiff_meridianPole r).comp contDiff_fst).contDiffAt

/-- The inverse is smooth off the omitted point at each height. -/
theorem contDiffAt_meridianUnread (r t : ℝ) {y : E3} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (meridianUnread r t) y :=
  (contDiffAt_meridianUnread_joint (r := r) (p := (t, y)) hy).comp y
    (contDiff_const.prodMk contDiff_id).contDiffAt

/-- The domain in the straightened source chart at one height. -/
def meridianDomain (r t : ℝ) : TopologicalSpace.Opens E3 :=
  ⟨{meridianPole r t}ᶜ, isOpen_compl_singleton⟩

/-- The target chart with the point corresponding to the source infinity omitted. -/
def meridianTarget : TopologicalSpace.Opens E3 :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The oriented inversion chart on the actual punctured spatial slice
(MWW Definition 4.10). -/
def meridianDiffeomorph (r t : ℝ) :
    meridianDomain r t ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ meridianTarget where
  toFun x := ⟨meridianRead r t x, meridianRead_ne_zero x.property⟩
  invFun y := ⟨meridianUnread r t y, fun h =>
    y.property (by rw [← meridianRead_unread r t (y : E3), h]; simp [meridianRead, sweepAxes])⟩
  left_inv x := Subtype.ext (meridianUnread_read r t x)
  right_inv y := Subtype.ext (meridianRead_unread r t y)
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff meridianTarget _).mp fun x => by
      change ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞
        (fun z : meridianDomain r t => meridianRead r t z.val) x
      exact (contDiffAt_meridianRead (p := (t, x.val)) x.property).contMDiffAt.comp
        (f := fun z : meridianDomain r t => (t, z.val))
        (g := fun z : ℝ × E3 => meridianRead r z.1 z.2) x
        (contMDiffAt_const.prodMk_space contMDiff_subtypeVal.contMDiffAt)
  contMDiff_invFun :=
    (ContMDiff.subtypeVal_comp_iff (meridianDomain r t) _).mp fun y =>
      (contDiffAt_meridianUnread r t y.property).contMDiffAt.comp y
        contMDiff_subtypeVal.contMDiffAt

/-- The open continuation and the ordered normal equation are derived
from the same actual trace (F l.590–598, MWW Definition 4.10). -/
def meridianTrace (source : SurfaceData E3) (r : ℝ) : SurfaceData (SlabSpace E3) where
  carrier := {z | z.2 ≠ 0 ∧ meridianUnread r z.1 z.2 ∈ source.carrier}
  f z := source.f (meridianUnread r z.1 z.2)

/-- In the punctured chart the actual carrier and the full defining map
read the source data, including normal values at off-carrier points. -/
theorem meridianTrace_at_read (source : SurfaceData E3) {r t : ℝ} {x : E3}
    (hx : x ≠ meridianPole r t) :
    ((t, meridianRead r t x) ∈ (meridianTrace source r).carrier ↔ x ∈ source.carrier) ∧
      (meridianTrace source r).f (t, meridianRead r t x) = source.f x := by
  simp [meridianTrace, meridianRead_ne_zero hx]

/-- Oriented inversion in the translated source has reciprocal radius (MWW Lemma 4.11). -/
theorem norm_meridianRead (r t : ℝ) (x : E3) :
    ‖meridianRead r t x‖ = 1 / ‖x - meridianPole r t‖ := by
  simpa only [meridianRead, norm_sweepAxes, dist_zero_right, one_pow] using
    dist_inversion_center (0 : E3) (x - meridianPole r t) 1

/-- The straight core uses the same inversion and the same cut coordinates
as the meridian arc (MWW (3.1) and Lemma 4.11). -/
theorem meridianRead_straight (r u t : ℝ) :
    meridianRead r t (WithLp.toLp 2 ![u, 0, 0]) =
      WithLp.toLp 2 ![(meridianArc r u t).1, (meridianArc r u t).2.1,
        (meridianArc r u t).2.2] := by
  have hd : ‖(WithLp.toLp 2 ![u, 0, 0] : E3) - meridianPole r t‖ ^ 2 = u ^ 2 + r ^ 2 := by
    simp [meridianPole, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mul_pow]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  simp only [meridianRead, inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add,
    add_zero, one_div_pow, hd]
  ext j
  fin_cases j <;> simp [sweepAxes, meridianArc, meridianPole, div_eq_mul_inv, mul_comm]

/-- At every height, any exterior point outside the source radius ρ lies
strictly inside the reading ball of radius 2/ρ (MWW Lemma 4.11).
The exterior can have any shape or linking. -/
theorem meridianRead_exterior_norm_lt {r ρ : ℝ} (hr : 0 < r) (hsmall : r < ρ / 4)
    (t : ℝ) {x : E3} (hx : ρ ≤ ‖x‖) :
    ‖meridianRead r t x‖ < 2 / ρ := by
  have hρ : 0 < ρ := by linarith
  have hdist : ρ / 2 < ‖x - meridianPole r t‖ := by
    linarith [norm_sub_norm_le x (meridianPole r t), norm_meridianPole hr.le t]
  rw [norm_meridianRead, show 2 / ρ = 1 / (ρ / 2) by ring]
  exact one_div_lt_one_div_of_lt (by positivity) hdist

/-- A core of source half-length at most ρ/4 stays strictly outside the
same reading ball throughout both transfers (MWW Lemma 4.11). -/
theorem lt_meridianRead_core_norm {r ρ u : ℝ} (hr : 0 < r) (hsmall : r < ρ / 4)
    (hu : |u| ≤ ρ / 4) (t : ℝ) :
    2 / ρ < ‖meridianRead r t (WithLp.toLp 2 ![u, 0, 0])‖ := by
  have hnorm : ‖(WithLp.toLp 2 ![u, 0, 0] : E3)‖ = |u| := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
  have hdist : ‖(WithLp.toLp 2 ![u, 0, 0] : E3) - meridianPole r t‖ < ρ / 2 := by
    linarith [norm_sub_le (WithLp.toLp 2 ![u, 0, 0] : E3) (meridianPole r t),
      norm_meridianPole hr.le t]
  have hne : (WithLp.toLp 2 ![u, 0, 0] : E3) ≠ meridianPole r t := by
    intro h
    have hc := congrArg (fun z : E3 => z 1) h
    have hs := congrArg (fun z : E3 => z 2) h
    simp [meridianPole, hr.ne'] at hc hs
    simpa [hc, hs] using Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [norm_meridianRead, show 2 / ρ = 1 / (ρ / 2) by ring]
  exact one_div_lt_one_div_of_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hdist

/-- At the same planar point, the larger spatial radius has greater absolute depth
(MWW (3.1)). -/
theorem depth_sq_lt_of_norm_lt {x y : E3} (h : ‖x‖ < ‖y‖)
    (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x 2 ^ 2 < y 2 ^ 2 := by
  have hs := (sq_lt_sq₀ (norm_nonneg x) (norm_nonneg y)).mpr h
  simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h₀, h₁] using hs

/-- At every coincident planar projection with a point inside the reading
ball, the first half is in front and the second is behind (MWW (3.1)).
In particular the exterior may already have been made stationary. -/
theorem meridianCore_crossing_depth {r ρ u t : ℝ} (hr : 0 < r) (hsmall : r < ρ / 4)
    (hu : |u| ≤ ρ / 4) {exterior : E3} (hx : ‖exterior‖ < 2 / ρ) :
    let arc := meridianRead r t (WithLp.toLp 2 ![u, 0, 0])
    exterior 0 = arc 0 → exterior 1 = arc 1 →
      (t ∈ Ioo 0 (1 / 2) → exterior 2 < arc 2) ∧
      (t ∈ Ioo (1 / 2) 1 → arc 2 < exterior 2) := by
  dsimp only
  intro h₀ h₁
  have hs := depth_sq_lt_of_norm_lt (hx.trans (lt_meridianRead_core_norm hr hsmall hu t)) h₀ h₁
  rw [meridianRead_straight] at hs ⊢
  change (exterior 2) ^ 2 < (meridianArc r u t).2.2 ^ 2 at hs
  change (_ → exterior 2 < (meridianArc r u t).2.2) ∧
    (_ → (meridianArc r u t).2.2 < exterior 2)
  exact ⟨fun ht => (abs_lt.mp ((sq_lt_sq.mp hs).trans_eq
    (abs_of_pos (meridianArc_front hr ht)))).2,
    fun ht => by
      have hz := (abs_lt.mp ((sq_lt_sq.mp hs).trans_eq
        (abs_of_neg (meridianArc_behind hr ht)))).1
      simpa only [neg_neg] using hz⟩

/-- The outer cuts return both the exterior and the complete defining map,
pointwise in the common coordinates (MWW Definition 4.10). -/
theorem meridianTrace_return (source : SurfaceData E3) (r : ℝ) (x : E3) :
    ((1, x) ∈ (meridianTrace source r).carrier ↔ (0, x) ∈ (meridianTrace source r).carrier) ∧
      (meridianTrace source r).f (1, x) = (meridianTrace source r).f (0, x) := by
  have h : meridianPole r 1 = meridianPole r 0 := by
    simp [meridianPole, Real.cos_two_pi, Real.sin_two_pi]
  simp [meridianTrace, meridianUnread, h]

/-- At the three cuts there is no shared projection of the short straight
arc with the exterior. The two end cuts lie on the right and the middle
cut lies on the left, with zero depth at each (MWW (3.1)). -/
theorem meridianRead_cut_separation {r ρ u t : ℝ} (hr : 0 < r) (hsmall : r < ρ / 4)
    (hu : |u| ≤ ρ / 4) {x : E3} (hx : ρ ≤ ‖x‖)
    (ht : t = 0 ∨ t = 1 / 2 ∨ t = 1) :
    let exterior := meridianRead r t x
    let arc := meridianRead r t (WithLp.toLp 2 ![u, 0, 0])
    (exterior 0, exterior 1) ≠ (arc 0, arc 1) := by
  dsimp only
  intro h
  have hs := depth_sq_lt_of_norm_lt
    ((meridianRead_exterior_norm_lt hr hsmall t hx).trans
      (lt_meridianRead_core_norm hr hsmall hu t)) (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hz : (meridianArc r u t).2.2 = 0 := by
    obtain ⟨h₀, h₁, h₂⟩ := meridianArc_cuts r u
    rcases ht with rfl | rfl | rfl
    · rw [h₀]
    · rw [h₁]
    · rw [h₂, h₀]
  rw [meridianRead_straight] at hs
  change (meridianRead r t x 2) ^ 2 < (meridianArc r u t).2.2 ^ 2 at hs
  exact (sq_nonneg _).not_gt (by simpa only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hs)

set_option maxHeartbeats 500000 in
-- The spatial extension elaborates both open-submanifold restrictions.
/-- F l.584–598, MWW Lemma 4.11. Straighten the exterior's motion by a
compact spatial coordinate change supported inside the separating sphere.
Every exterior point follows its actual inversion track on an open
neighbourhood of the closed band, so a compact exterior collar can be
straightened including all of its normal values. -/
theorem exists_meridianExteriorTransport {r ρ : ℝ} (hr : 0 < r) (hsmall : r < ρ / 4)
    {K : Set E3} (hK : IsCompact K) (hfar : ∀ x ∈ K, ρ ≤ ‖x‖) :
    ∃ (P : SpatialTransport E3 0 (Metric.ball 0 (2 / ρ))ᶜ) (W : Set ℝ),
      IsOpen W ∧ Icc 0 1 ⊆ W ∧
      ∀ t ∈ W, ∀ x ∈ K, P.motion t (meridianRead r 0 x) = meridianRead r t x := by
  obtain ⟨κ, hκwindow, _, hκnear⟩ := SlabClock.exists_near_band_with_range
    (l := -1) (a := 0) (b := 1) (r := 2) (by norm_num) zero_le_one (by norm_num)
  obtain ⟨W, hW, hBand, hκW⟩ := eventually_nhdsSet_iff_exists.mp hκnear
  let U : TopologicalSpace.Opens E3 := ⟨{x | r < ‖x‖}, isOpen_lt continuous_const continuous_norm⟩
  let G : ℝ × U → E3 := fun z => meridianRead r (κ.clock z.1) z.2
  have hone (t : ℝ) (x : U) : (x : E3) ≠ meridianPole r t :=
    fun h => (show r < ‖(x : E3)‖ from x.property).ne
      ((congrArg norm h).trans (norm_meridianPole hr.le t)).symm
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞ G := fun z =>
    (contDiffAt_meridianRead (p := (κ.clock z.1, (z.2 : E3)))
      (hone _ z.2)).contMDiffAt.comp
      (f := fun w : ℝ × U => (κ.clock w.1, (w.2 : E3)))
      (g := fun w : ℝ × E3 => meridianRead r w.1 w.2) z
      (((κ.smooth.contMDiff.comp contMDiff_fst).prodMk_space
        (contMDiff_subtypeVal.comp contMDiff_snd)).contMDiffAt)
  have hs (t : ℝ) : Manifold.IsSmoothEmbedding 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞
      (fun x : U => G (t, x)) := by
    let D := meridianDiffeomorph r (κ.clock t)
    have hSub : Manifold.IsSmoothEmbedding 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞
        (Subtype.val : U → E3) :=
      (Manifold.IsSmoothEmbedding.id (I := 𝓘(ℝ, E3)) (M := E3)).comp_subtypeVal U
    exact (isSmoothEmbedding_subtypeVal_comp_iff (U := meridianTarget)).mpr
      (D.isSmoothEmbedding_comp (by simp) (hSub.codRestrict _ (hone _)))
  let A : Set U := Subtype.val ⁻¹' K
  have hfarU (x : E3) (hx : x ∈ K) : x ∈ U := by
    change r < ‖x‖
    linarith [hfar x hx]
  have hA : IsCompact A := Topology.IsEmbedding.subtypeVal.isCompact_preimage' hK
    (fun x hx => ⟨⟨x, hfarU x hx⟩, rfl⟩)
  have hOut (s : ℝ) (h : s ∉ Icc (-1 : ℝ) 2) : κ.clock s = 0 :=
    κ.outside s fun hs => h (hκwindow hs)
  have hAvoid (t : ℝ) (x : U) (hx : x ∈ A) : G (t, x) ∉ (Metric.ball 0 (2 / ρ))ᶜ :=
    fun h => h (by
      simpa only [G, Metric.mem_ball, dist_zero_right] using
        meridianRead_exterior_norm_lt hr hsmall (κ.clock t) (hfar (x : E3) hx))
  obtain ⟨P, hP⟩ := exists_exactSpatialTransport hG hs hA
    (c := -2) (d := 3)
    (fun t ht x _ => by
      simp only [G, hOut t (fun h => by linarith [h.1]), hOut (-2) (by norm_num [mem_Icc])])
    (fun t ht x _ => by
      simp only [G, hOut t (fun h => by linarith [h.2]), hOut 3 (by norm_num [mem_Icc])])
    (by norm_num) Metric.isOpen_ball.isClosed_compl hAvoid 0
  refine ⟨P, W, hW, hBand, fun t ht x hx => ?_⟩
  simpa only [G, hκW t ht, κ.on_band 0 ⟨le_rfl, zero_le_one⟩] using
    hP t ⟨x, hfarU x hx⟩ hx

/-- Pull the whole punctured trace back by the exterior transport.
The inverse coordinate change is used on both the carrier and its normal map. -/
def meridianPlacedTrace {ρ : ℝ} (P : SpatialTransport E3 0 (Metric.ball 0 (2 / ρ))ᶜ)
    (source : SurfaceData E3) (r : ℝ) : SurfaceData (SlabSpace E3) where
  carrier := {z | (z.1, P.motion z.1 z.2) ∈ (meridianTrace source r).carrier}
  f z := (meridianTrace source r).f (z.1, P.motion z.1 z.2)

/-- F l.584–598. The stationary exterior is the actual source as read at the
lower cut, including values at all points of a compact collar. The same
ambient placement leaves every point of the short meridional core fixed. -/
theorem exists_meridianPlacedTrace {r ρ : ℝ} (hr : 0 < r) (hsmall : r < ρ / 4)
    (source : SurfaceData E3) {K : Set E3} (hK : IsCompact K) (hfar : ∀ x ∈ K, ρ ≤ ‖x‖) :
    ∃ (P : SpatialTransport E3 0 (Metric.ball 0 (2 / ρ))ᶜ) (W : Set ℝ),
      IsOpen W ∧ Icc 0 1 ⊆ W ∧
      AgreeOn (meridianPlacedTrace P source r)
        ⟨univ ×ˢ {x | (0, x) ∈ (meridianTrace source r).carrier},
          fun z => (meridianTrace source r).f (0, z.2)⟩
        (W ×ˢ (meridianRead r 0 '' K)) ∧
      ∀ t u, |u| ≤ ρ / 4 → (P.motion t).symm (meridianRead r t (WithLp.toLp 2 ![u, 0, 0])) =
        meridianRead r t (WithLp.toLp 2 ![u, 0, 0]) := by
  obtain ⟨P, W, hW, hband, hP⟩ := exists_meridianExteriorTransport hr hsmall hK hfar
  refine ⟨P, W, hW, hband, ?_, ?_⟩
  · rintro ⟨t, y⟩ ⟨ht, x, hx, rfl⟩
    have hne (s : ℝ) : x ≠ meridianPole r s := fun h => by
      have hxρ := hfar x hx
      rw [h, norm_meridianPole hr.le] at hxρ
      linarith
    have h₀ := meridianTrace_at_read source (hne 0)
    have ht' := meridianTrace_at_read source (hne t)
    change ((t, P.motion t (meridianRead r 0 x)) ∈ (meridianTrace source r).carrier ↔
        t ∈ univ ∧ (0, meridianRead r 0 x) ∈ (meridianTrace source r).carrier) ∧
      (meridianTrace source r).f (t, P.motion t (meridianRead r 0 x)) =
        (meridianTrace source r).f (0, meridianRead r 0 x)
    rw [hP t ht x hx, ht'.1, h₀.1, ht'.2, h₀.2]
    simp
  · intro t u hu
    have hfix := P.fixed t _ (fun h => (lt_meridianRead_core_norm hr hsmall hu t).not_gt
      (by simpa only [Metric.mem_ball, dist_zero_right] using h))
    exact (congrArg (P.motion t).symm hfix).symm.trans
      ((P.motion t).symm_apply_apply _)

/-- F l.596–598 and 698–713. The two placed halves share the full
continuation near the midpoint. Use the actual punctured trace after the
same exterior normalization to construct the physical seam. -/
theorem meridianPlacedTrace_pastes {ρ : ℝ}
    (P : SpatialTransport E3 0 (Metric.ball 0 (2 / ρ))ᶜ) (source : SurfaceData E3)
    {r a m b : ℝ} {L R : SurfaceData (SlabSpace E3)} (ham : a < m) (hmb : m < b)
    (hL : (traceOn L (Ioo a b)).SameGerm
      (traceOn (meridianPlacedTrace P source r) (Ioo a b)))
    (hR : (traceOn R (Ioo a b)).SameGerm
      (traceOn (meridianPlacedTrace P source r) (Ioo a b))) :
    SurfaceData.Pastes (traceOn (joinTrace L R m) (Icc a b))
      (traceOn L (Icc a m)) (traceOn R (Icc m b)) :=
  (PaddedMovieSeam.ofCommonPaddedGerm ham hmb hL hR).pastes ham.le hmb.le

end ExoticS4.Movie.PolePlacement
