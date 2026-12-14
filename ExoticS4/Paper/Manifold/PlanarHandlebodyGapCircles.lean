import ExoticS4.Paper.Manifold.PlanarHandlebodyCapSmooth
import TauCeti.Topology.Circle.Degree

/-! # Circular cuffs with endpoints in the real gaps

For X 1489–1496, circles with real diameter endpoints in the gaps avoid
all holes. They lift to the actual smooth cap graphs. Endpoint separation
within the gaps is needed for simultaneous disjointness.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

attribute [local instance] finrank_real_complex_fact' isManifold_boundary

/-- A fixed real point in the gap after the first `i` holes (X 1493–1496). -/
def gapAbscissa (i : ℕ) : ℝ := 3 * (i : ℝ) + 3 / 2

/-- The full Euclidean circle with diameter endpoints `a,b`
(X 1493–1496), before lifting to a cap. -/
def realDiameterCircle (a b : ℝ) (u : Circle) : ℂ :=
  (((a + b) / 2 : ℝ) : ℂ) + ((b - a) / 2) • (u : ℂ)

/-- The radius is retained exactly (X 1493–1496). -/
theorem realDiameterCircle_radius (a b : ℝ) (u : Circle) :
    ‖realDiameterCircle a b u - (((a + b) / 2 : ℝ) : ℂ)‖ = |(b - a) / 2| := by
  simp only [realDiameterCircle, add_sub_cancel_left, norm_smul, Circle.norm_coe,
    mul_one, Real.norm_eq_abs]

/-- Distinct circle parameters remain distinct when the endpoints differ
(X 1493–1496). -/
theorem realDiameterCircle_injective {a b : ℝ} (h : a ≠ b) :
    Injective (realDiameterCircle a b) := by
  exact fun _ _ e => Subtype.ext (smul_right_injective ℂ
    (div_ne_zero (sub_ne_zero.mpr h.symm) (by norm_num)) (add_left_cancel e))

/-- The entire circular parameter is smooth (X 1493–1496). -/
theorem realDiameterCircle_smooth (a b : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (realDiameterCircle a b) := by
  exact contMDiff_const.add
    ((show ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun _ : Circle => (b - a) / 2) from
      contMDiff_const).smul (contMDiff_coe_sphere (E := ℂ) (n := 1)))

/-- The two real endpoint parameters are unchanged (X 1493–1496). -/
theorem realDiameterCircle_one (a b : ℝ) : realDiameterCircle a b 1 = (b : ℂ) := by
  apply Complex.ext <;> simp [realDiameterCircle, Complex.real_smul]; ring

/-- The circle equation in real coordinates (X 1493–1496). -/
theorem realDiameterCircle_equation (a b : ℝ) (u : Circle) :
    (realDiameterCircle a b u).im ^ 2 =
      ((realDiameterCircle a b u).re - a) * (b - (realDiameterCircle a b u).re) := by
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, ← sq] using Circle.normSq_coe u
  simp only [realDiameterCircle, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.smul_re, Complex.smul_im, zero_add, smul_eq_mul]
  linear_combination ((b - a) / 2) ^ 2 * hu

/-- Every real coordinate lies between the diameter endpoints
(X 1493–1496). -/
theorem realDiameterCircle_re_mem {a b : ℝ} (hab : a ≤ b) (u : Circle) :
    (realDiameterCircle a b u).re ∈ Icc a b := by
  have h := abs_le.mp ((Complex.abs_re_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))
  simp only [realDiameterCircle, Complex.add_re, Complex.ofReal_re, Complex.smul_re,
    smul_eq_mul, mem_Icc]
  constructor <;> nlinarith
    [mul_nonneg (sub_nonneg.mpr hab) (by linarith : 0 ≤ (u : ℂ).re + 1),
      mul_nonneg (sub_nonneg.mpr hab) (by linarith : 0 ≤ 1 - (u : ℂ).re)]

/-- Squared distance to a real centre is affine along a diameter circle
(X 1493–1496). -/
theorem realDiameterCircle_sq_distance (a b c : ℝ) (u : Circle) :
    ‖realDiameterCircle a b u - (c : ℂ)‖ ^ 2 =
      (a + b - 2 * c) * (realDiameterCircle a b u).re + c ^ 2 - a * b := by
  have he := realDiameterCircle_equation a b u
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  nlinarith [he]

/-- A lower bound at both diameter endpoints is a lower bound on the
entire circle (X 1493–1496). -/
theorem realDiameterCircle_sq_lower {a b c l : ℝ} (hab : a ≤ b)
    (ha : l ≤ (a - c) ^ 2) (hb : l ≤ (b - c) ^ 2) (u : Circle) :
    l ≤ ‖realDiameterCircle a b u - (c : ℂ)‖ ^ 2 := by
  have hx := realDiameterCircle_re_mem hab u
  by_cases hs : 0 ≤ a + b - 2 * c
  · nlinarith [realDiameterCircle_sq_distance a b c u,
      mul_nonneg (sub_nonneg.mpr hx.1) hs]
  · nlinarith [realDiameterCircle_sq_distance a b c u,
      mul_nonneg (sub_nonneg.mpr hx.2) (neg_nonneg.mpr (le_of_lt (lt_of_not_ge hs)))]

/-- The outer disk bound for a positive real diameter (X 1493–1496). -/
theorem realDiameterCircle_norm_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (u : Circle) :
    ‖realDiameterCircle a b u‖ ≤ b := by
  have hn := norm_add_le ((((a + b) / 2 : ℝ) : ℂ)) (((b - a) / 2) • (u : ℂ))
  simp only [norm_smul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ (a + b) / 2),
    abs_of_nonneg (by linarith : 0 ≤ (b - a) / 2)] at hn
  change ‖realDiameterCircle a b u‖ ≤ _ at hn
  linarith

/-- A point moved by at most one quarter inside a gap stays a definite
distance from every hole centre (X 1493–1496). -/
theorem gapAbscissa_hole_distance (i k : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 / 4 : ℝ) (1 / 4)) :
    5 / 4 ≤ |gapAbscissa i + s - (3 * (k : ℝ) + 3)| := by
  rcases le_or_gt i k with h | h
  · exact le_trans (by
      dsimp [gapAbscissa]
      linarith [hs.2, show (i : ℝ) ≤ k from Nat.cast_le.mpr h]) (neg_le_abs _)
  · exact le_trans (by
      dsimp [gapAbscissa]
      linarith [hs.1, show (k : ℝ) + 1 ≤ i from by exact_mod_cast h]) (le_abs_self _)

/-- Shifted gap endpoints remain on the positive real axis (X 1493–1496). -/
theorem gapAbscissa_shift_pos (i : ℕ) {s : ℝ} (hs : (-1 / 4) ≤ s) :
    0 < gapAbscissa i + s := by
  dsimp [gapAbscissa]; linarith [Nat.cast_nonneg (α := ℝ) i]

/-- Every shifted endpoint stays inside the outer circle (X 1493–1496). -/
theorem gapAbscissa_shift_lt_outer {g : ℕ} (i : Fin (g + 1)) {s : ℝ} (hs : s ≤ 1 / 4) :
    gapAbscissa i.val + s < outerRadius g := by
  dsimp [gapAbscissa, outerRadius]; linarith [show (i.val : ℝ) ≤ g from Nat.cast_le.mpr (by omega)]

/-- Small shifts preserve the strict order of distinct gaps (X 1493–1496). -/
theorem gapAbscissa_shifts_lt {i j : ℕ} (hij : i < j) {s t : ℝ}
    (hs : s ≤ 1 / 4) (ht : (-1 / 4) ≤ t) : gapAbscissa i + s < gapAbscissa j + t := by
  dsimp [gapAbscissa]; linarith [show (i : ℝ) + 1 ≤ j from by exact_mod_cast hij]

/-- Squared endpoint clearance from every unit hole (X 1493–1496). -/
theorem gapAbscissa_hole_sq_distance (i k : ℕ) {s : ℝ}
    (hs : s ∈ Icc (-1 / 4 : ℝ) (1 / 4)) :
    (5 / 4 : ℝ) ^ 2 ≤ (gapAbscissa i + s - (3 * (k : ℝ) + 3)) ^ 2 := by
  nlinarith [gapAbscissa_hole_distance i k hs,
    sq_abs (gapAbscissa i + s - (3 * (k : ℝ) + 3))]

/-- Complete circles with shifted gap endpoints avoid every hole
(X 1493–1496), with clearance at least one quarter. -/
theorem gapDiameterCircle_hole_distance {g : ℕ} {i j : Fin (g + 1)} (hij : i < j)
    {s t : ℝ} (hs : s ∈ Icc (-1 / 4 : ℝ) (1 / 4))
    (ht : t ∈ Icc (-1 / 4 : ℝ) (1 / 4)) (k : Fin g) (u : Circle) :
    5 / 4 ≤ ‖realDiameterCircle (gapAbscissa i.val + s)
      (gapAbscissa j.val + t) u - holeCenter k‖ := by
  exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 5 / 4) (norm_nonneg _)).mp
    (realDiameterCircle_sq_lower (gapAbscissa_shifts_lt hij hs.2 ht.1).le
      (gapAbscissa_hole_sq_distance i.val k.val hs)
      (gapAbscissa_hole_sq_distance j.val k.val ht) u)

/-- The full circle remains strictly inside the outer circle
(X 1493–1496). -/
theorem gapDiameterCircle_outer {g : ℕ} {i j : Fin (g + 1)} (hij : i < j)
    {s t : ℝ} (hs : s ∈ Icc (-1 / 4 : ℝ) (1 / 4))
    (ht : t ∈ Icc (-1 / 4 : ℝ) (1 / 4)) (u : Circle) :
    ‖realDiameterCircle (gapAbscissa i.val + s) (gapAbscissa j.val + t) u‖ < outerRadius g := by
  exact (realDiameterCircle_norm_le (gapAbscissa_shift_pos i.val hs.1).le
    (gapAbscissa_shifts_lt hij hs.2 ht.1).le u).trans_lt
      (gapAbscissa_shift_lt_outer j ht.2)

/-- Every complete shifted gap circle belongs to the actual closed
planar region (X 1493–1496). -/
theorem gapDiameterCircle_mem_region {g : ℕ} {i j : Fin (g + 1)} (hij : i < j)
    {s t : ℝ} (hs : s ∈ Icc (-1 / 4 : ℝ) (1 / 4))
    (ht : t ∈ Icc (-1 / 4 : ℝ) (1 / 4)) (u : Circle) :
    realDiameterCircle (gapAbscissa i.val + s) (gapAbscissa j.val + t) u ∈ Region g := by
  exact ⟨(gapDiameterCircle_outer hij hs ht u).le,
    fun k => (by norm_num : (1 : ℝ) ≤ 5 / 4).trans
      (gapDiameterCircle_hole_distance hij hs ht k u)⟩

/-- The defining function is strictly positive on the entire circle,
including both real crossings (X 1493–1496). -/
theorem gapDiameterCircle_planar_pos {g : ℕ} {i j : Fin (g + 1)} (hij : i < j)
    {s t : ℝ} (hs : s ∈ Icc (-1 / 4 : ℝ) (1 / 4))
    (ht : t ∈ Icc (-1 / 4 : ℝ) (1 / 4)) (u : Circle) :
    0 < planar g (realDiameterCircle (gapAbscissa i.val + s) (gapAbscissa j.val + t) u) := by
  refine lt_of_le_of_ne ((planar_nonneg g _).mpr (gapDiameterCircle_mem_region hij hs ht u)) ?_
  exact fun h => ((planar_zero_iff g _).mp h.symm).elim
    (gapDiameterCircle_outer hij hs ht u).ne
    (fun ⟨k, hk⟩ => by linarith [gapDiameterCircle_hole_distance hij hs ht k u])

/-- Allowed endpoint changes inside a real gap (X 1493–1496). -/
abbrev GapShift := Icc (-1 / 4 : ℝ) (1 / 4)

/-- A complete circle in the actual planar interior (X 1493–1496). -/
def gapCircleInterior {g : ℕ} {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) (u : Circle) : planarInterior g :=
  ⟨realDiameterCircle (gapAbscissa i.val + s.val) (gapAbscissa j.val + t.val) u,
    gapDiameterCircle_planar_pos hij s.property t.property u⟩

/-- Both real crossings of the circle lie in smooth cap coordinates
(X 1493–1496). -/
theorem gapCircleInterior_smooth {g : ℕ} {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (gapCircleInterior hij s t) := by
  exact (TauCeti.ContMDiff.subtypeVal_comp_iff (planarInterior g) _).mp
    (realDiameterCircle_smooth _ _)

/-- The full cuff on the actual top or bottom cap (X 1493–1496).
No wall segment or helix occurs. -/
def gapCircle {g : ℕ} (top : Bool) {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) (u : Circle) : Boundary g :=
  capInteriorGraph g top (gapCircleInterior hij s t u)

/-- The entire gap cuff is smooth, including its real crossings
(X 1493–1496). -/
theorem gapCircle_smooth {g : ℕ} (top : Bool) {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) : ContMDiff (𝓡 1) (𝓡 2) ∞ (gapCircle top hij s t) := by
  exact (capInteriorGraph_smooth g top).comp (gapCircleInterior_smooth hij s t)

/-- Each full gap cuff is injective (X 1493–1496). -/
theorem gapCircle_injective {g : ℕ} (top : Bool) {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) : Injective (gapCircle top hij s t) := by
  exact fun u v h => realDiameterCircle_injective
    (gapAbscissa_shifts_lt hij s.property.2 t.property.1).ne
    (congrArg Subtype.val ((capInteriorGraph_injective g top) h))

/-- Every entire gap cuff is closed embedded on the actual boundary
(X 1493–1496). -/
theorem gapCircle_isClosedEmbedding {g : ℕ} (top : Bool) {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) : IsClosedEmbedding (gapCircle top hij s t) := by
  exact (gapCircle_smooth top hij s t).continuous.isClosedEmbedding
    (gapCircle_injective top hij s t)

/-- The other real endpoint is the left diameter endpoint (X 1493–1496). -/
theorem realDiameterCircle_neg_one (a b : ℝ) : realDiameterCircle a b (-1) = (a : ℂ) := by
  apply Complex.ext <;> simp [realDiameterCircle, Complex.real_smul]; ring

/-- A unit circle has just two real points (X 1493–1496). -/
theorem circle_im_zero_iff (u : Circle) : (u : ℂ).im = 0 ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro hz
    have hr : (u : ℂ).re ^ 2 = 1 := by
      simpa only [Complex.normSq_apply, hz, mul_zero, add_zero, pow_two] using Circle.normSq_coe u
    rcases (sq_eq_one_iff).mp hr with h | h
    · exact Or.inl (Subtype.ext (Complex.ext (by simpa using h) (by simpa using hz)))
    · exact Or.inr (Subtype.ext (Complex.ext (by simpa using h) (by simpa using hz)))
  · rintro (rfl | rfl) <;> simp

/-- A complete nondegenerate diameter circle meets the real plane at
exactly its two diameter endpoints (X 1493–1496). -/
theorem realDiameterCircle_im_zero_iff {a b : ℝ} (hab : a ≠ b) (u : Circle) :
    (realDiameterCircle a b u).im = 0 ↔ u = 1 ∨ u = -1 := by
  simpa only [realDiameterCircle, Complex.add_im, Complex.ofReal_im, zero_add,
    Complex.smul_im, smul_eq_mul, mul_eq_zero, div_eq_zero_iff,
    sub_ne_zero.mpr hab.symm, or_self, OfNat.ofNat_ne_zero, or_false, false_or]
    using circle_im_zero_iff u

/-- The full cuff meets the real plane exactly twice, also at its actual
cap heights (X 1493–1496). -/
theorem gapCircle_real_crossings {g : ℕ} (top : Bool) {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) (u : Circle) :
    (gapCircle top hij s t u).val.val.1.im = 0 ↔ u = 1 ∨ u = -1 := by
  exact realDiameterCircle_im_zero_iff
    (gapAbscissa_shifts_lt hij s.property.2 t.property.1).ne u

/-- The complete circle as a continuous map into the planar region
(X 1493–1496). -/
def gapCircleRegion {g : ℕ} {i j : Fin (g + 1)} (hij : i < j) (s t : GapShift) :
    C(Circle, Region g) :=
  ⟨fun u => interiorToRegion g (gapCircleInterior hij s t u),
    ((continuous_subtypeVal.comp (gapCircleInterior_smooth hij s t).continuous).subtype_mk _)⟩

/-- The whole top or bottom cuff included in the solid (X 1493–1496). -/
def gapCircleSolid {g : ℕ} (top : Bool) {i j : Fin (g + 1)} (hij : i < j) (s t : GapShift) :
    C(Circle, Solid g) := (capInSolid g top).comp (gapCircleRegion hij s t)

/-- These solid maps retain the actual smooth boundary circles
(X 1493–1496). -/
theorem gapCircleSolid_eq {g : ℕ} (top : Bool) {i j : Fin (g + 1)} (hij : i < j)
    (s t : GapShift) (u : Circle) : gapCircleSolid top hij s t u = (gapCircle top hij s t u).val :=
  rfl

/-- The entire top and bottom circles are freely homotopic in the
actual solid, with their vertical moving-basepoint path retained
(X 1493–1496). -/
def gapCircleCapHomotopy {g : ℕ} {i j : Fin (g + 1)} (hij : i < j) (s t : GapShift) :
    (gapCircleSolid false hij s t).Homotopy (gapCircleSolid true hij s t) :=
  (capDeformation g).compContinuousMap (gapCircleRegion hij s t)

/-- Complete based traversals on the two caps agree after the explicit
vertical endpoint path, rather than merely in homology (X 1493–1496). -/
theorem gapCircleCapHomotopy_loop {g : ℕ} {i j : Fin (g + 1)} (hij : i < j) (s t : GapShift) :
    ((Circle.expLoop.map (gapCircleSolid false hij s t).continuous).trans
      ((gapCircleCapHomotopy hij s t).evalAt 1)).Homotopic
    (((gapCircleCapHomotopy hij s t).evalAt 1).trans
      (Circle.expLoop.map (gapCircleSolid true hij s t).continuous)) := by
  exact Path.Homotopic.map_trans_evalAt (gapCircleCapHomotopy hij s t) Circle.expLoop

end ExoticS4.KnotBar.PlanarHandlebody
