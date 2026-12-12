/-
Geometric multi-input split link and normalized multi-input split ball filling
(MWW l.1045–1076; F l.1294–1302).
-/
module

public import ExoticS4.Lib.Gluing.SmallDiskMovies
public import ExoticS4.Lib.Movie.LinkCharts
public import ExoticS4.Lib.Movie.SmallDisplacement
public import TauCeti.Analysis.Quaternion.MulMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Geometric `n`-input split link and normalized split ball

For every `n : ℕ` and every `n`-tuple `links : Fin n → FramedLink`, this module constructs:

1. **Conformal cap compression in `S³`** (`compressLink`): using a missed pole of `L`
   (`Movie.exists_link_pole`), a quaternionic rotation (`rotPath p (-c) 1`) moving that
   pole to `-c`, and a Möbius dilation along the axis `c ∈ S³` (`mobiusBoost`), any framed
   link `L` is carried by an explicit smooth orientation-preserving diffeomorphism of `S³`
   (isotopic to the identity via `capCompressSphereDiffeotopy` and realized by a spherical
   cobordism `compressLinkCobordism`) into an arbitrarily small open spherical cap
   `ball c ε ∩ sphere 0 1`.
2. **Geometric split union of `n` framed links** (`ClosedDiskMovies.splitInputs`): for `n = 0`
   this is `FramedLink.empty`, for `n = 1` it is `links 0`, and for `n ≥ 2` it is the disjoint
   union of the `n` cap-compressed links placed in pairwise disjoint equatorial open cones
   around `equatorCenter n i ∈ S³`.
3. **Normalized `n`-input split ball filling** (`ClosedDiskMovies.splitInner`): for `n = 0`
   and `n = 1` this agrees definitionally with `nullaryInner` and `oneInputInner`. For `n ≥ 2`,
   each radial filling `Filling.radial (links i)` is pushed forward by the composition of a
   radial cap-compression diffeomorphism (`radialCompressDiffeo`) and a radially cut off
   translation into the `i`-th equatorial cone (`sectorShiftDiffeo`), producing `n` pairwise
   disjoint input balls inside `ball 0 1` and a framed surface agreeing with the cone over
   `splitInputs links` for `7 / 8 ≤ ‖x‖` (MWW l.1045–1076; F l.1294–1302).
-/

@[expose] public noncomputable section

namespace ExoticS4.ClosedDiskMovies

open Set Metric Filter Function Topology TauCeti
open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion NNReal unitInterval

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

local notation "Sphere" => sphere (0 : E4) 1

/-! ### Open cones and equatorial cap configuration -/

/-- The open circular cone around direction `c` with cosine threshold `α`. -/
def openCone (c : E4) (α : ℝ) : Set E4 :=
  {y : E4 | α * ‖y‖ < ⟪y, c⟫}

theorem isOpen_openCone (c : E4) (α : ℝ) : IsOpen (openCone c α) :=
  isOpen_lt (continuous_const.mul continuous_norm)
    (continuous_id.inner continuous_const)

theorem zero_notMem_openCone (c : E4) (α : ℝ) : (0 : E4) ∉ openCone c α := by
  simp [openCone]

theorem smul_mem_openCone {c : E4} {α t : ℝ} (ht : 0 < t) {y : E4} :
    t • y ∈ openCone c α ↔ y ∈ openCone c α := by
  simp only [openCone, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg ht.le, inner_smul_left,
    RCLike.conj_to_real]
  rw [show α * (t * ‖y‖) = t * (α * ‖y‖) by ring]
  exact mul_lt_mul_iff_right₀ ht

/-- Adding a nonnegative multiple of the axis `c` keeps a point inside `openCone c α`. -/
theorem add_smul_mem_openCone {c : E4} (hc : ‖c‖ = 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {y : E4} (hy : y ∈ openCone c α) {s : ℝ} (hs : 0 ≤ s) :
    y + s • c ∈ openCone c α := by
  have hcc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
  have hnorm : ‖y + s • c‖ ≤ ‖y‖ + s := by
    calc ‖y + s • c‖ ≤ ‖y‖ + ‖s • c‖ := norm_add_le y (s • c)
      _ = ‖y‖ + s := by rw [norm_smul, Real.norm_of_nonneg hs, hc, mul_one]
  change α * ‖y + s • c‖ < ⟪y + s • c, c⟫
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hcc, mul_one]
  have h1 : α * ‖y + s • c‖ ≤ α * (‖y‖ + s) := mul_le_mul_of_nonneg_left hnorm hα0
  have h2 : α * s ≤ s := by nlinarith
  linarith [show α * ‖y‖ < ⟪y, c⟫ from hy]

/-- A sufficiently small perturbation of a positive multiple of `c` lies in `openCone c α`. -/
theorem add_smul_mem_openCone_of_norm_lt {c : E4} (hc : ‖c‖ = 1) {α ρ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) {x : E4}
    (hx : ‖x‖ < (1 - α) / (1 + α) * ρ) :
    x + ρ • c ∈ openCone c α := by
  have hcc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
  have hcs : -‖x‖ ≤ ⟪x, c⟫ := by
    have := abs_real_inner_le_norm x c
    rw [hc, mul_one] at this
    exact (abs_le.mp this).1
  have hnorm : ‖x + ρ • c‖ ≤ ‖x‖ + ρ := by
    calc ‖x + ρ • c‖ ≤ ‖x‖ + ‖ρ • c‖ := norm_add_le x (ρ • c)
      _ = ‖x‖ + ρ := by rw [norm_smul, Real.norm_of_nonneg hρ.le, hc, mul_one]
  have h1a : 0 < 1 + α := by linarith
  have hmul : (1 + α) * ‖x‖ < (1 - α) * ρ := by
    rw [div_mul_eq_mul_div] at hx
    have := (lt_div_iff₀ h1a).mp hx
    linarith
  change α * ‖x + ρ • c‖ < ⟪x + ρ • c, c⟫
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hcc, mul_one]
  nlinarith

/-- On the unit sphere, membership in `openCone c (1 - ε^2 / 2)` is exact distance `< ε` to `c`. -/
theorem mem_openCone_iff_dist_lt_on_sphere {c u : E4} (hc : ‖c‖ = 1) (hu : ‖u‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    u ∈ openCone c (1 - ε ^ 2 / 2) ↔ dist u c < ε := by
  rw [dist_eq_norm]
  have hsq : ‖u - c‖ ^ 2 = 2 * (1 - ⟪u, c⟫) := by
    rw [norm_sub_sq_real, hu, hc]
    ring
  change (1 - ε ^ 2 / 2) * ‖u‖ < ⟪u, c⟫ ↔ ‖u - c‖ < ε
  rw [hu, mul_one]
  constructor
  · intro h
    have hlt : ‖u - c‖ ^ 2 < ε ^ 2 := by linarith
    nlinarith [norm_nonneg (u - c)]
  · intro h
    have hlt : ‖u - c‖ ^ 2 < ε ^ 2 := by nlinarith [norm_nonneg (u - c)]
    linarith

/-- Equally spaced points on the equatorial circle in the `(0, 1)`-plane of `S³`. -/
def equatorCenter (n : ℕ) (i : Fin n) : Sphere :=
  ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * (i : ℝ) / n),
      Real.sin (2 * Real.pi * (i : ℝ) / n), 0, 0], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * (i : ℝ) / n),
        Real.sin (2 * Real.pi * (i : ℝ) / n), 0, 0] : E4)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_four, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (2 * Real.pi * (i : ℝ) / n),
      Real.sin (2 * Real.pi * (i : ℝ) / n), 0, 0] : E4)]⟩

/-- Cap radius for `n` disjoint equatorial spherical caps. -/
def equatorRadius (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.sin (Real.pi / n)

/-- Cosine threshold corresponding to `equatorRadius n`. -/
def equatorAlpha (n : ℕ) : ℝ :=
  1 - (equatorRadius n) ^ 2 / 2

theorem equatorRadius_pos {n : ℕ} (hn : 2 ≤ n) : 0 < equatorRadius n := by
  unfold equatorRadius
  have hn' : (0 : ℝ) < n := by positivity
  have hlt : Real.pi / n < Real.pi := by
    rw [div_lt_iff₀ hn']
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    nlinarith [Real.pi_pos]
  exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn') hlt)

theorem equatorRadius_le_half (n : ℕ) : equatorRadius n ≤ 1 / 2 := by
  unfold equatorRadius
  nlinarith [Real.sin_le_one (Real.pi / n)]

theorem equatorAlpha_pos (n : ℕ) : 0 < equatorAlpha n := by
  unfold equatorAlpha
  have h1 : |equatorRadius n| ≤ 1 / 2 := by
    unfold equatorRadius
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith [Real.abs_sin_le_one (Real.pi / n)]
  have h2 : (equatorRadius n) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have hb := abs_le.mp h1
    nlinarith
  linarith

theorem equatorAlpha_lt_one {n : ℕ} (hn : 2 ≤ n) : equatorAlpha n < 1 := by
  unfold equatorAlpha
  have := equatorRadius_pos hn
  nlinarith

theorem equatorCenter_dist_ge {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    2 * Real.sin (Real.pi / n) ≤ dist (equatorCenter n i : E4) (equatorCenter n j : E4) := by
  rw [dist_eq_norm]
  set θi : ℝ := 2 * Real.pi * (i : ℝ) / n
  set θj : ℝ := 2 * Real.pi * (j : ℝ) / n
  have hsq : ‖(equatorCenter n i : E4) - (equatorCenter n j : E4)‖ ^ 2 =
      2 - 2 * Real.cos (θi - θj) := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
    have hinner : ⟪(equatorCenter n i : E4), (equatorCenter n j : E4)⟫ =
        Real.cos (θi - θj) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [equatorCenter, dotProduct, Fin.sum_univ_four, θi, θj, Real.cos_sub, mul_comm]
    rw [hinner]
    ring
  have hsin : 2 - 2 * Real.cos (θi - θj) = 4 * Real.sin ((θi - θj) / 2) ^ 2 := by
    have := Real.cos_two_mul ((θi - θj) / 2)
    have h2 : 2 * ((θi - θj) / 2) = θi - θj := by ring
    rw [h2] at this
    nlinarith [Real.sin_sq_add_cos_sq ((θi - θj) / 2)]
  have hdiff : Real.pi / n ≤ |(θi - θj) / 2| ∧ |(θi - θj) / 2| ≤ Real.pi - Real.pi / n := by
    have hn' : (0 : ℝ) < n := by positivity
    have hval : (θi - θj) / 2 = Real.pi * ((i : ℝ) - (j : ℝ)) / n := by
      simp only [θi, θj]; ring
    rw [hval, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn']
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hnat : 1 + (i : ℕ) ≤ (j : ℕ) := by omega
        have hreal : (1 : ℝ) + (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hnat
        rw [abs_of_neg (by linarith)]
        linarith
      · have hnat : 1 + (j : ℕ) ≤ (i : ℕ) := by omega
        have hreal : (1 : ℝ) + (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hnat
        rw [abs_of_pos (by linarith)]
        linarith
    have h2 : |(i : ℝ) - (j : ℝ)| ≤ (n : ℝ) - 1 := by
      have hi_nat : (i : ℕ) + 1 ≤ n := i.isLt
      have hi_real : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi_nat
      have hj_nat : (j : ℕ) + 1 ≤ n := j.isLt
      have hj_real : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj_nat
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ), Nat.cast_nonneg (α := ℝ) (j : ℕ)]
    constructor
    · rw [div_le_div_iff_of_pos_right hn']
      nlinarith [Real.pi_pos]
    · have : Real.pi - Real.pi / n = Real.pi * ((n : ℝ) - 1) / n := by
        field_simp [hn'.ne']
      rw [this, div_le_div_iff_of_pos_right hn']
      nlinarith [Real.pi_pos]
  have hsin_ge : Real.sin (Real.pi / n) ≤ Real.sin |(θi - θj) / 2| := by
    have hpi_n_pos : 0 < Real.pi / n := div_pos Real.pi_pos (by positivity)
    rcases le_total |(θi - θj) / 2| (Real.pi / 2) with hle | hge
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hle hdiff.1
    · rw [← Real.sin_pi_sub |(θi - θj) / 2|]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith) (by linarith [hdiff.2])
  have hsin_abs : Real.sin |(θi - θj) / 2| = |Real.sin ((θi - θj) / 2)| := by
    rcases le_total 0 ((θi - θj) / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi h
        (by linarith [hdiff.2, abs_of_nonneg h, div_pos Real.pi_pos (by positivity : (0 : ℝ) < n)])
    · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos]
      have hpos : 0 ≤ -((θi - θj) / 2) := by linarith
      have hle : -((θi - θj) / 2) ≤ Real.pi := by
        linarith [hdiff.2, abs_of_nonpos h, div_pos Real.pi_pos (by positivity : (0 : ℝ) < n)]
      have := Real.sin_nonneg_of_nonneg_of_le_pi hpos hle
      rw [Real.sin_neg] at this
      linarith
  have hpos : 0 ≤ Real.sin (Real.pi / n) := by
    have := equatorRadius_pos hn
    unfold equatorRadius at this
    linarith
  have hsq_ge : (2 * Real.sin (Real.pi / n)) ^ 2 ≤
      ‖(equatorCenter n i : E4) - (equatorCenter n j : E4)‖ ^ 2 := by
    rw [hsq, hsin]
    have h1 : Real.sin (Real.pi / n) ^ 2 ≤ Real.sin ((θi - θj) / 2) ^ 2 := by
      have : Real.sin (Real.pi / n) ^ 2 ≤ |Real.sin ((θi - θj) / 2)| ^ 2 := by
        nlinarith [hsin_ge, hsin_abs, abs_nonneg (Real.sin ((θi - θj) / 2))]
      simpa only [sq_abs] using this
    linarith
  nlinarith [norm_nonneg ((equatorCenter n i : E4) - (equatorCenter n j : E4))]

/-- The `n` equatorial open cones are pairwise disjoint for `n ≥ 2`. -/
theorem pairwise_disjoint_equatorCone {n : ℕ} (hn : 2 ≤ n) :
    Pairwise (Disjoint on fun i : Fin n =>
      openCone (equatorCenter n i : E4) (equatorAlpha n)) := by
  intro i j hij
  rw [Function.onFun, disjoint_left]
  intro y hyi hyj
  have hy0 : y ≠ 0 := fun h => zero_notMem_openCone _ _ (h ▸ hyi)
  let u : E4 := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hy0
  have hui : u ∈ openCone (equatorCenter n i : E4) (equatorAlpha n) :=
    (smul_mem_openCone (inv_pos.mpr (norm_pos_iff.mpr hy0))).mpr hyi
  have huj : u ∈ openCone (equatorCenter n j : E4) (equatorAlpha n) :=
    (smul_mem_openCone (inv_pos.mpr (norm_pos_iff.mpr hy0))).mpr hyj
  have hdi : dist u (equatorCenter n i : E4) < equatorRadius n :=
    (mem_openCone_iff_dist_lt_on_sphere (norm_eq_of_mem_sphere _) hu (equatorRadius_pos hn)).mp hui
  have hdj : dist u (equatorCenter n j : E4) < equatorRadius n :=
    (mem_openCone_iff_dist_lt_on_sphere (norm_eq_of_mem_sphere _) hu (equatorRadius_pos hn)).mp huj
  have htri : dist (equatorCenter n i : E4) (equatorCenter n j : E4) < 2 * equatorRadius n := by
    calc dist (equatorCenter n i : E4) (equatorCenter n j : E4)
        ≤ dist (equatorCenter n i : E4) u + dist u (equatorCenter n j : E4) := dist_triangle _ _ _
      _ = dist u (equatorCenter n i : E4) + dist u (equatorCenter n j : E4) := by rw [dist_comm]
      _ < equatorRadius n + equatorRadius n := add_lt_add hdi hdj
      _ = 2 * equatorRadius n := by ring
  have hge := equatorCenter_dist_ge hn hij
  unfold equatorRadius at htri
  have hsin_pos : 0 < Real.sin (Real.pi / n) := by
    have := equatorRadius_pos hn
    unfold equatorRadius at this
    linarith
  linarith

/-! ### Möbius dilation along an axis in `S³` -/

/-- Denominator of the positively homogeneous Möbius boost along unit axis `c`. -/
def mobiusDenom (c : E4) (lam : ℝ) (y : E4) : ℝ :=
  (‖y‖ + ⟪y, c⟫) + lam ^ 2 * (‖y‖ - ⟪y, c⟫)

/-- Numerator of the positively homogeneous Möbius boost along unit axis `c`. -/
def mobiusNum (c : E4) (lam : ℝ) (y : E4) : E4 :=
  ((‖y‖ + ⟪y, c⟫) - lam ^ 2 * (‖y‖ - ⟪y, c⟫)) • c + (2 * lam) • (y - ⟪y, c⟫ • c)

/-- Positively homogeneous Möbius dilation along unit axis `c ∈ S³` with parameter `lam > 0`.
On `S³`, this is stereographic dilation by `lam` from `-c` toward `+c`. -/
def mobiusBoost (c : E4) (lam : ℝ) (y : E4) : E4 :=
  (‖y‖ / mobiusDenom c lam y) • mobiusNum c lam y

theorem mobiusBoost_zero (c : E4) (lam : ℝ) : mobiusBoost c lam 0 = 0 := by
  simp [mobiusBoost]

theorem mobiusDenom_pos {c : E4} (hc : ‖c‖ = 1) {lam : ℝ} (hlam : 0 < lam)
    {y : E4} (hy : y ≠ 0) : 0 < mobiusDenom c lam y := by
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hcs : |⟪y, c⟫| ≤ ‖y‖ := by simpa [hc] using abs_real_inner_le_norm y c
  have hplus : 0 ≤ ‖y‖ + ⟪y, c⟫ := by linarith [(abs_le.mp hcs).1]
  have hminus : 0 ≤ ‖y‖ - ⟪y, c⟫ := by linarith [(abs_le.mp hcs).2]
  unfold mobiusDenom
  by_cases hp : 0 < ‖y‖ + ⟪y, c⟫
  · positivity
  · have hm : 0 < ‖y‖ - ⟪y, c⟫ := by linarith
    positivity

theorem norm_mobiusNum {c : E4} (hc : ‖c‖ = 1) {lam : ℝ} (hlam : 0 < lam)
    {y : E4} (hy : y ≠ 0) : ‖mobiusNum c lam y‖ = mobiusDenom c lam y := by
  have hvc : ⟪c, y - ⟪y, c⟫ • c⟫ = 0 := by
    rw [real_inner_comm]
    simp [inner_sub_left, inner_smul_left, hc]
  have hv_sq : ‖y - ⟪y, c⟫ • c‖ ^ 2 = (‖y‖ + ⟪y, c⟫) * (‖y‖ - ⟪y, c⟫) := by
    have : ‖y - ⟪y, c⟫ • c‖ ^ 2 = ‖y‖ ^ 2 - ⟪y, c⟫ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, hc, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right]
      ring
    linarith
  have hsq : ‖mobiusNum c lam y‖ ^ 2 = (mobiusDenom c lam y) ^ 2 := by
    unfold mobiusNum mobiusDenom
    rw [norm_add_sq_real, norm_smul, norm_smul, hc, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      hvc, mul_zero, mul_zero, mul_zero, add_zero, hv_sq]
    ring
  have hpos := mobiusDenom_pos hc hlam hy
  nlinarith [norm_nonneg (mobiusNum c lam y)]

/-- `mobiusBoost` preserves the Euclidean norm of every vector. -/
theorem norm_mobiusBoost {c : E4} (hc : ‖c‖ = 1) {lam : ℝ} (hlam : 0 < lam) (y : E4) :
    ‖mobiusBoost c lam y‖ = ‖y‖ := by
  by_cases hy : y = 0
  · simp [hy, mobiusBoost_zero]
  · have hD := mobiusDenom_pos hc hlam hy
    rw [mobiusBoost, norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg y) hD.le),
      norm_mobiusNum hc hlam hy, div_mul_cancel₀ _ hD.ne']

theorem mobiusBoost_ne_zero {c : E4} (hc : ‖c‖ = 1) {lam : ℝ} (hlam : 0 < lam)
    {y : E4} (hy : y ≠ 0) : mobiusBoost c lam y ≠ 0 := by
  intro h
  have := norm_mobiusBoost hc hlam y
  rw [h, norm_zero] at this
  exact hy (norm_eq_zero.mp this.symm)

theorem inner_mobiusBoost {c : E4} (hc : ‖c‖ = 1) (lam : ℝ) (y : E4) :
    ⟪mobiusBoost c lam y, c⟫ =
      (‖y‖ / mobiusDenom c lam y) * ((‖y‖ + ⟪y, c⟫) - lam ^ 2 * (‖y‖ - ⟪y, c⟫)) := by
  have hcc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
  have hvc : ⟪y - ⟪y, c⟫ • c, c⟫ = 0 := by
    simp [inner_sub_left, inner_smul_left, hc]
  rw [mobiusBoost, mobiusNum, inner_smul_left, RCLike.conj_to_real, inner_add_left,
    inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
    hcc, hvc, mul_one, mul_zero, add_zero]

theorem mobiusBoost_one (c : E4) (y : E4) : mobiusBoost c 1 y = y := by
  by_cases hy : y = 0
  · simp [hy, mobiusBoost_zero]
  · have hr : (‖y‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hy
    have hD : mobiusDenom c 1 y = 2 * ‖y‖ := by unfold mobiusDenom; ring
    have hN : mobiusNum c 1 y = (2 : ℝ) • y := by
      unfold mobiusNum
      have h1 : (‖y‖ + ⟪y, c⟫) - 1 ^ 2 * (‖y‖ - ⟪y, c⟫) = 2 * ⟪y, c⟫ := by ring
      rw [h1, mul_one, smul_sub, ← mul_smul]
      abel
    rw [mobiusBoost, hD, hN, smul_smul]
    have : ‖y‖ / (2 * ‖y‖) * 2 = 1 := by field_simp [hr]
    rw [this, one_smul]

/-- Group law of the one-parameter family `mobiusBoost c`. -/
theorem mobiusBoost_comp {c : E4} (hc : ‖c‖ = 1) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (y : E4) :
    mobiusBoost c mu (mobiusBoost c lam y) = mobiusBoost c (lam * mu) y := by
  by_cases hy : y = 0
  · simp [hy, mobiusBoost_zero]
  · set r : ℝ := ‖y‖
    set s : ℝ := ⟪y, c⟫
    set D : ℝ := mobiusDenom c lam y
    set D2 : ℝ := mobiusDenom c (lam * mu) y
    have hr : 0 < r := norm_pos_iff.mpr hy
    have hD : 0 < D := mobiusDenom_pos hc hlam hy
    have hD2 : 0 < D2 := mobiusDenom_pos hc (mul_pos hlam hmu) hy
    set y1 : E4 := mobiusBoost c lam y
    have hr1 : ‖y1‖ = r := norm_mobiusBoost hc hlam y
    have hs1 : ⟪y1, c⟫ = (r / D) * ((r + s) - lam ^ 2 * (r - s)) := inner_mobiusBoost hc lam y
    have hplus : ‖y1‖ + ⟪y1, c⟫ = 2 * r * (r + s) / D := by
      rw [hr1, hs1]
      have : D = (r + s) + lam ^ 2 * (r - s) := rfl
      field_simp [hD.ne']; rw [this]; ring
    have hminus : ‖y1‖ - ⟪y1, c⟫ = 2 * r * lam ^ 2 * (r - s) / D := by
      rw [hr1, hs1]
      have : D = (r + s) + lam ^ 2 * (r - s) := rfl
      field_simp [hD.ne']; rw [this]; ring
    have hD1 : mobiusDenom c mu y1 = 2 * r / D * D2 := by
      unfold mobiusDenom
      rw [hplus, hminus]
      change _ = 2 * r / D * ((r + s) + (lam * mu) ^ 2 * (r - s))
      field_simp [hD.ne']
    have hv1 : y1 - ⟪y1, c⟫ • c = (2 * r * lam / D) • (y - s • c) := by
      rw [hs1]
      rw [show y1 = (r / D) • (((r + s) - lam ^ 2 * (r - s)) • c + (2 * lam) • (y - s • c))
        from rfl, smul_add, smul_smul, smul_smul, add_sub_cancel_left]
      congr 1; ring
    have hN1 : mobiusNum c mu y1 = (2 * r / D) • mobiusNum c (lam * mu) y := by
      unfold mobiusNum
      rw [hplus, hminus, hv1, smul_smul, smul_add, smul_smul, smul_smul]
      congr 1
      · congr 1; field_simp [hD.ne']; ring
      · congr 1; field_simp [hD.ne']
    rw [mobiusBoost, hr1, hD1, hN1, smul_smul]
    have hcoeff : r / (2 * r / D * D2) * (2 * r / D) = r / D2 := by
      field_simp [hr.ne', hD.ne', hD2.ne']
    rw [hcoeff]
    rfl

/-- `mobiusBoost` is positively homogeneous of degree 1. -/
theorem mobiusBoost_smul (c : E4) (lam : ℝ) {t : ℝ} (ht : 0 < t) (y : E4) :
    mobiusBoost c lam (t • y) = t • mobiusBoost c lam y := by
  have hD : mobiusDenom c lam (t • y) = t * mobiusDenom c lam y := by
    unfold mobiusDenom
    rw [norm_smul, Real.norm_of_nonneg ht.le, inner_smul_left, RCLike.conj_to_real]
    ring
  have hN : mobiusNum c lam (t • y) = t • mobiusNum c lam y := by
    unfold mobiusNum
    rw [norm_smul, Real.norm_of_nonneg ht.le, inner_smul_left, RCLike.conj_to_real,
      smul_add, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
    congr 1
    · congr 1; ring
    · rw [smul_sub, smul_smul]
      congr 1
      · congr 1; ring
      · congr 1; ring
  rw [mobiusBoost, norm_smul, Real.norm_of_nonneg ht.le, hD, hN, smul_smul, mobiusBoost, smul_smul]
  congr 1
  field_simp [ht.ne']

/-- Cap-compression estimate for `mobiusBoost`. -/
theorem mobiusBoost_mem_openCone {c : E4} (hc : ‖c‖ = 1) {lam δ α : ℝ}
    (hlam : 0 < lam) (hα1 : α < 1) (hbound : 4 * lam ^ 2 < δ * (1 - α))
    {y : E4} (hy : y ≠ 0) (hyδ : δ * ‖y‖ ≤ ‖y‖ + ⟪y, c⟫) :
    mobiusBoost c lam y ∈ openCone c α := by
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hD : 0 < mobiusDenom c lam y := mobiusDenom_pos hc hlam hy
  have hcs : |⟪y, c⟫| ≤ ‖y‖ := by simpa [hc] using abs_real_inner_le_norm y c
  have hminus_nonneg : 0 ≤ ‖y‖ - ⟪y, c⟫ := by linarith [(abs_le.mp hcs).2]
  have hminus_le : ‖y‖ - ⟪y, c⟫ ≤ 2 * ‖y‖ := by linarith [(abs_le.mp hcs).1]
  have hD_ge : δ * ‖y‖ ≤ mobiusDenom c lam y := by
    unfold mobiusDenom
    nlinarith [sq_nonneg lam]
  have hgap : ‖y‖ - ⟪mobiusBoost c lam y, c⟫ =
      2 * ‖y‖ * lam ^ 2 * (‖y‖ - ⟪y, c⟫) / mobiusDenom c lam y := by
    rw [inner_mobiusBoost hc lam y]
    have : mobiusDenom c lam y = (‖y‖ + ⟪y, c⟫) + lam ^ 2 * (‖y‖ - ⟪y, c⟫) := rfl
    field_simp [hD.ne']; rw [this]; ring
  have hgap_lt : ‖y‖ - ⟪mobiusBoost c lam y, c⟫ < (1 - α) * ‖y‖ := by
    rw [hgap, div_lt_iff₀ hD]
    have h1 : 2 * ‖y‖ * lam ^ 2 * (‖y‖ - ⟪y, c⟫) ≤ 4 * lam ^ 2 * ‖y‖ ^ 2 := by
      have : 2 * ‖y‖ * lam ^ 2 * (‖y‖ - ⟪y, c⟫) ≤ 2 * ‖y‖ * lam ^ 2 * (2 * ‖y‖) :=
        mul_le_mul_of_nonneg_left hminus_le (by positivity)
      linarith
    have h2 : 4 * lam ^ 2 * ‖y‖ ^ 2 < δ * (1 - α) * ‖y‖ ^ 2 :=
      mul_lt_mul_of_pos_right hbound (pow_pos hr 2)
    have h3 : δ * (1 - α) * ‖y‖ ^ 2 ≤ (1 - α) * ‖y‖ * mobiusDenom c lam y := by
      have : (1 - α) * ‖y‖ * (δ * ‖y‖) ≤ (1 - α) * ‖y‖ * mobiusDenom c lam y :=
        mul_le_mul_of_nonneg_left hD_ge (by nlinarith)
      linarith
    linarith
  change α * ‖mobiusBoost c lam y‖ < ⟪mobiusBoost c lam y, c⟫
  rw [norm_mobiusBoost hc hlam y]
  linarith

/-- Smooth composition of `mobiusBoost` with smooth scalar and vector arguments
in a normed space. -/
theorem contDiffAt_mobiusBoost_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E4} (hc : ‖c‖ = 1) {f : E → ℝ} {g : E → E4} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hfp : 0 < f x) (hgz : g x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => mobiusBoost c (f z) (g z)) x := by
  have hnorm : ContDiffAt ℝ ∞ (fun z => ‖g z‖) x := (contDiffAt_id.norm ℝ hgz).comp x hg
  have hinner : ContDiffAt ℝ ∞ (fun z => ⟪g z, c⟫) x := hg.inner ℝ contDiffAt_const
  have hf2 : ContDiffAt ℝ ∞ (fun z => f z ^ 2) x := hf.pow 2
  have hD : ContDiffAt ℝ ∞ (fun z => mobiusDenom c (f z) (g z)) x :=
    (hnorm.add hinner).add (hf2.mul (hnorm.sub hinner))
  have hN : ContDiffAt ℝ ∞ (fun z => mobiusNum c (f z) (g z)) x :=
    (((hnorm.add hinner).sub (hf2.mul (hnorm.sub hinner))).smul contDiffAt_const).add
      ((contDiffAt_const.mul hf).smul (hg.sub (hinner.smul contDiffAt_const)))
  exact (hnorm.div hD (mobiusDenom_pos hc hfp hgz).ne').smul hN

/-- Smooth composition of `mobiusBoost` on any smooth manifold. -/
theorem contMDiffAt_mobiusBoost_comp {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {c : E4} (hc : ‖c‖ = 1) {f : M → ℝ} {g : M → E4} {x : M}
    (hf : ContMDiffAt IM 𝓘(ℝ, ℝ) ∞ f x) (hg : ContMDiffAt IM 𝓘(ℝ, E4) ∞ g x)
    (hfp : 0 < f x) (hgz : g x ≠ 0) :
    ContMDiffAt IM 𝓘(ℝ, E4) ∞ (fun z => mobiusBoost c (f z) (g z)) x := by
  have hmob : ContDiffAt ℝ ∞ (fun p : ℝ × E4 => mobiusBoost c p.1 p.2) (f x, g x) :=
    contDiffAt_mobiusBoost_comp hc contDiffAt_fst contDiffAt_snd hfp hgz
  exact hmob.contMDiffAt.comp (f := fun z => (f z, g z)) x (hf.prodMk_space hg)

/-! ### Smooth path in `SO(4)` from `id` to a pole-moving quaternionic rotation -/

/-- Identification of `ℍ` with `E4`. -/
abbrev quatCoords : ℍ ≃ₗᵢ[ℝ] E4 := Quaternion.linearIsometryEquivTuple

/-- Unit quaternion corresponding to a point on `S³`. -/
def poleQuat (p : Sphere) : ℍ := quatCoords.symm (p : E4)

theorem norm_poleQuat (p : Sphere) : ‖poleQuat p‖ = 1 :=
  (quatCoords.symm.norm_map _).trans (norm_eq_of_mem_sphere p)

/-- Unit quaternion realizing left-multiplication rotation from `p` to `q`. -/
def rotTargetQuat (p q : Sphere) : ℍ :=
  poleQuat q * star (poleQuat p)

theorem norm_rotTargetQuat (p q : Sphere) : ‖rotTargetQuat p q‖ = 1 := by
  simp [rotTargetQuat, norm_mul, norm_poleQuat]

/-- Geodesic rotation angle from `1` to `rotTargetQuat p q`. -/
def rotAngle (p q : Sphere) : ℝ :=
  Real.arccos (rotTargetQuat p q).re

open Classical in
/-- Pure-imaginary unit quaternion axis for the geodesic from `1` to `rotTargetQuat p q`. -/
def rotAxis (p q : Sphere) : ℍ :=
  let v : ℍ := rotTargetQuat p q - ((rotTargetQuat p q).re : ℍ)
  if v = 0 then ⟨0, 1, 0, 0⟩ else ‖v‖⁻¹ • v

private theorem norm_eq_sqrt_normSq (q : ℍ) : ‖q‖ = Real.sqrt (Quaternion.normSq q) := by
  rw [Quaternion.normSq_eq_norm_mul_self, Real.sqrt_mul_self (norm_nonneg q)]

private theorem normSq_eq_norm_sq (q : ℍ) : Quaternion.normSq q = ‖q‖ ^ 2 := by
  rw [sq, Quaternion.normSq_eq_norm_mul_self]

theorem rotAxis_re (p q : Sphere) : (rotAxis p q).re = 0 := by
  classical
  unfold rotAxis
  dsimp only
  split_ifs with hv
  · rfl
  · simp

theorem norm_rotAxis (p q : Sphere) : ‖rotAxis p q‖ = 1 := by
  classical
  unfold rotAxis
  dsimp only
  split_ifs with hv
  · rw [norm_eq_sqrt_normSq, Quaternion.normSq_def']
    norm_num
  · exact norm_smul_inv_norm hv

theorem normSq_rotAxis (p q : Sphere) : Quaternion.normSq (rotAxis p q) = 1 := by
  rw [normSq_eq_norm_sq, norm_rotAxis, one_pow]

/-- Smooth geodesic curve of unit quaternions from `1` to `rotTargetQuat p q`. -/
def quatPath (p q : Sphere) (t : ℝ) : ℍ :=
  Real.cos (t * rotAngle p q) • (1 : ℍ) + Real.sin (t * rotAngle p q) • rotAxis p q

theorem normSq_quatPath (p q : Sphere) (t : ℝ) : Quaternion.normSq (quatPath p q t) = 1 := by
  have hu : (rotAxis p q).re = 0 := rotAxis_re p q
  have hns : Quaternion.normSq (rotAxis p q) = 1 := normSq_rotAxis p q
  rw [Quaternion.normSq_def'] at hns ⊢
  simp [quatPath, hu] at hns ⊢
  nlinarith [Real.cos_sq_add_sin_sq (t * rotAngle p q)]

theorem norm_quatPath (p q : Sphere) (t : ℝ) : ‖quatPath p q t‖ = 1 := by
  rw [norm_eq_sqrt_normSq, normSq_quatPath, Real.sqrt_one]

theorem quatPath_zero (p q : Sphere) : quatPath p q 0 = 1 := by
  simp [quatPath]

theorem quatPath_one (p q : Sphere) : quatPath p q 1 = rotTargetQuat p q := by
  classical
  set w : ℍ := rotTargetQuat p q
  set v : ℍ := w - (w.re : ℍ)
  have hw_ns : Quaternion.normSq w = 1 := by
    rw [normSq_eq_norm_sq, norm_rotTargetQuat, one_pow]
  have hw_re_sq : w.re ^ 2 ≤ 1 := by
    rw [Quaternion.normSq_def'] at hw_ns
    nlinarith [sq_nonneg w.imI, sq_nonneg w.imJ, sq_nonneg w.imK]
  have hw_re_bounds : -1 ≤ w.re ∧ w.re ≤ 1 := abs_le.mp (by
    have : |w.re| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hw_re_sq
    nlinarith [abs_nonneg w.re])
  have hcos : Real.cos (rotAngle p q) = w.re :=
    Real.cos_arccos hw_re_bounds.1 hw_re_bounds.2
  have hv_ns : Quaternion.normSq v = 1 - w.re ^ 2 := by
    rw [Quaternion.normSq_def'] at hw_ns ⊢
    simp [v]
    linarith
  have hsin : Real.sin (rotAngle p q) = ‖v‖ := by
    rw [rotAngle, Real.sin_arccos, norm_eq_sqrt_normSq, hv_ns]
  have hcoe : w.re • (1 : ℍ) = (w.re : ℍ) := by
    ext <;> simp
  simp only [quatPath, one_mul, hcos, hsin, hcoe]
  change (w.re : ℍ) + ‖v‖ • (if v = 0 then ⟨0, 1, 0, 0⟩ else ‖v‖⁻¹ • v) = w
  split_ifs with hv
  · simp only [hv, norm_zero, zero_smul, add_zero]
    exact (sub_eq_zero.mp hv).symm
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
    simp only [v]
    abel

theorem contDiff_quatPath (p q : Sphere) : ContDiff ℝ ∞ (quatPath p q) := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (t * rotAngle p q) • (1 : ℍ)) :=
    (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const)).smul contDiff_const
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => Real.sin (t * rotAngle p q) • rotAxis p q) :=
    (Real.contDiff_sin.comp (contDiff_id.mul contDiff_const)).smul contDiff_const
  exact h1.add h2

/-- Smooth one-parameter family of linear isometries in `SO(4)` connecting `id` to the
quaternionic left-multiplication rotation sending `p` to `q`. -/
def rotPath (p q : Sphere) (t : ℝ) : E4 ≃ₗᵢ[ℝ] E4 where
  toLinearEquiv :=
    quatCoords.symm.toLinearEquiv.trans
      (((Units.mk0 (quatPath p q t)
        (norm_ne_zero_iff.mp (by rw [norm_quatPath]; norm_num))).mulLeftLinearEquiv
        ℝ ℍ).trans quatCoords.toLinearEquiv)
  norm_map' x := by
    change ‖quatCoords (quatPath p q t * quatCoords.symm x)‖ = ‖x‖
    rw [quatCoords.norm_map, norm_mul, norm_quatPath, one_mul, quatCoords.symm.norm_map]

theorem rotPath_apply (p q : Sphere) (t : ℝ) (x : E4) :
    rotPath p q t x = quatCoords (quatPath p q t * quatCoords.symm x) := rfl

theorem rotPath_symm_apply (p q : Sphere) (t : ℝ) (x : E4) :
    (rotPath p q t).symm x = quatCoords (star (quatPath p q t) * quatCoords.symm x) := by
  apply (rotPath p q t).injective
  rw [LinearIsometryEquiv.apply_symm_apply, rotPath_apply, quatCoords.symm_apply_apply,
    ← mul_assoc, Quaternion.self_mul_star, normSq_quatPath, Quaternion.coe_one, one_mul,
    quatCoords.apply_symm_apply]

theorem rotPath_zero (p q : Sphere) (x : E4) : rotPath p q 0 x = x := by
  rw [rotPath_apply, quatPath_zero, one_mul, quatCoords.apply_symm_apply]

/-- At `t = 1`, `rotPath p q 1` sends the unit vector `p` to `q`. -/
theorem rotPath_one_pole (p q : Sphere) : rotPath p q 1 (p : E4) = (q : E4) := by
  rw [rotPath_apply, quatPath_one, rotTargetQuat]
  change quatCoords (poleQuat q * star (poleQuat p) * poleQuat p) = (q : E4)
  rw [mul_assoc, Quaternion.star_mul_self, normSq_eq_norm_sq, norm_poleQuat, one_pow,
    Quaternion.coe_one, mul_one]
  exact quatCoords.apply_symm_apply (q : E4)

theorem contDiff_rotPath (p q : Sphere) :
    ContDiff ℝ ∞ (fun z : ℝ × E4 => rotPath p q z.1 z.2) := by
  have he : ContDiff ℝ ∞ (quatCoords : ℍ → E4) := quatCoords.toContinuousLinearEquiv.contDiff
  have hes : ContDiff ℝ ∞ (quatCoords.symm : E4 → ℍ) :=
    quatCoords.toContinuousLinearEquiv.symm.contDiff
  have hq : ContDiff ℝ ∞ (fun z : ℝ × E4 => quatPath p q z.1) :=
    (contDiff_quatPath p q).comp contDiff_fst
  have hv : ContDiff ℝ ∞ (fun z : ℝ × E4 => quatCoords.symm z.2) := hes.comp contDiff_snd
  exact he.comp (hq.mul hv)

theorem contDiff_rotPath_symm (p q : Sphere) :
    ContDiff ℝ ∞ (fun z : ℝ × E4 => (rotPath p q z.1).symm z.2) := by
  have heq : (fun z : ℝ × E4 => (rotPath p q z.1).symm z.2) =
      (fun z : ℝ × E4 => quatCoords (star (quatPath p q z.1) * quatCoords.symm z.2)) :=
    funext fun z => rotPath_symm_apply p q z.1 z.2
  rw [heq]
  have he : ContDiff ℝ ∞ (quatCoords : ℍ → E4) := quatCoords.toContinuousLinearEquiv.contDiff
  have hes : ContDiff ℝ ∞ (quatCoords.symm : E4 → ℍ) :=
    quatCoords.toContinuousLinearEquiv.symm.contDiff
  let conjCLM : ℍ →L[ℝ] ℍ :=
    (show ℍ →ₗ[ℝ] ℍ from {
      toFun := star
      map_add' := star_add
      map_smul' := Quaternion.star_smul }).mkContinuous 1 (by simp)
  have hq : ContDiff ℝ ∞ (fun z : ℝ × E4 => star (quatPath p q z.1)) :=
    conjCLM.contDiff.comp ((contDiff_quatPath p q).comp contDiff_fst)
  have hv : ContDiff ℝ ∞ (fun z : ℝ × E4 => quatCoords.symm z.2) := hes.comp contDiff_snd
  exact he.comp (hq.mul hv)

theorem contDiffAt_rotPath_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : Sphere) {f : E → ℝ} {g : E → E4} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun z => rotPath p q (f z) (g z)) x :=
  (contDiff_rotPath p q).contDiffAt.comp (f := fun z => (f z, g z)) x (hf.prodMk hg)

theorem contDiffAt_rotPath_symm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : Sphere) {f : E → ℝ} {g : E → E4} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun z => (rotPath p q (f z)).symm (g z)) x :=
  (contDiff_rotPath_symm p q).contDiffAt.comp (f := fun z => (f z, g z)) x (hf.prodMk hg)

/-! ### Conformal cap compression of a framed link in `S³` -/

/-- Homogeneous cap-compression map on `E4`: rotate `p` to `-c`, then apply `mobiusBoost c lam`. -/
def capCompressMap (p c : Sphere) (lam : ℝ) (y : E4) : E4 :=
  mobiusBoost (c : E4) lam (rotPath p (-c) 1 y)

/-- Inverse of `capCompressMap p c lam`. -/
def capCompressInv (p c : Sphere) (lam : ℝ) (y : E4) : E4 :=
  (rotPath p (-c) 1).symm (mobiusBoost (c : E4) lam⁻¹ y)

theorem norm_capCompressMap (p c : Sphere) {lam : ℝ} (hlam : 0 < lam) (y : E4) :
    ‖capCompressMap p c lam y‖ = ‖y‖ := by
  rw [capCompressMap, norm_mobiusBoost (norm_eq_of_mem_sphere c) hlam,
    LinearIsometryEquiv.norm_map]

theorem norm_capCompressInv (p c : Sphere) {lam : ℝ} (hlam : 0 < lam) (y : E4) :
    ‖capCompressInv p c lam y‖ = ‖y‖ := by
  rw [capCompressInv, LinearIsometryEquiv.norm_map,
    norm_mobiusBoost (norm_eq_of_mem_sphere c) (inv_pos.mpr hlam)]

theorem capCompressInv_capCompressMap (p c : Sphere) {lam : ℝ} (hlam : 0 < lam) (y : E4) :
    capCompressInv p c lam (capCompressMap p c lam y) = y := by
  rw [capCompressInv, capCompressMap,
    mobiusBoost_comp (norm_eq_of_mem_sphere c) hlam (inv_pos.mpr hlam),
    mul_inv_cancel₀ hlam.ne', mobiusBoost_one,
    LinearIsometryEquiv.symm_apply_apply]

theorem capCompressMap_capCompressInv (p c : Sphere) {lam : ℝ} (hlam : 0 < lam) (y : E4) :
    capCompressMap p c lam (capCompressInv p c lam y) = y := by
  rw [capCompressMap, capCompressInv, LinearIsometryEquiv.apply_symm_apply,
    mobiusBoost_comp (norm_eq_of_mem_sphere c) (inv_pos.mpr hlam) hlam,
    inv_mul_cancel₀ hlam.ne', mobiusBoost_one]

theorem capCompressMap_smul (p c : Sphere) (lam : ℝ) {t : ℝ} (ht : 0 < t) (y : E4) :
    capCompressMap p c lam (t • y) = t • capCompressMap p c lam y := by
  rw [capCompressMap, map_smul, mobiusBoost_smul _ _ ht]
  rfl

theorem capCompressInv_smul (p c : Sphere) (lam : ℝ) {t : ℝ} (ht : 0 < t) (y : E4) :
    capCompressInv p c lam (t • y) = t • capCompressInv p c lam y := by
  rw [capCompressInv, mobiusBoost_smul _ _ ht, map_smul]
  rfl

theorem contDiffAt_capCompressMap (p c : Sphere) {lam : ℝ} (hlam : 0 < lam)
    {y : E4} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (capCompressMap p c lam) y := by
  let R := rotPath p (-c) 1
  have hRy : R y ≠ 0 := by
    intro h; exact hy (R.injective (h.trans (map_zero R).symm))
  exact contDiffAt_mobiusBoost_comp (norm_eq_of_mem_sphere c) contDiffAt_const
    R.toContinuousLinearEquiv.contDiff.contDiffAt hlam hRy

theorem contDiffAt_capCompressInv (p c : Sphere) {lam : ℝ} (hlam : 0 < lam)
    {y : E4} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (capCompressInv p c lam) y := by
  let R := rotPath p (-c) 1
  exact R.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y
    (contDiffAt_mobiusBoost_comp (norm_eq_of_mem_sphere c) contDiffAt_const contDiffAt_id
      (inv_pos.mpr hlam) hy)

/-- Smooth diffeotopy of `S³` from `id` to the cap-compression diffeomorphism. -/
def capCompressSphereDiffeotopy (p c : Sphere) (lam : ℝ) :
    TauCeti.Diffeotopy (𝓡 3) ∞ Sphere where
  toDiffeomorph :=
    { toFun := fun z =>
        (z.1, ⟨mobiusBoost (c : E4) (Real.exp ((z.1 : ℝ) * Real.log lam))
            (rotPath p (-c) (z.1 : ℝ) (z.2 : E4)), by
          rw [mem_sphere_zero_iff_norm,
            norm_mobiusBoost (norm_eq_of_mem_sphere c) (Real.exp_pos _),
            LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩)
      invFun := fun z =>
        (z.1, ⟨(rotPath p (-c) (z.1 : ℝ)).symm
            (mobiusBoost (c : E4) (Real.exp (-((z.1 : ℝ) * Real.log lam))) (z.2 : E4)), by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
            norm_mobiusBoost (norm_eq_of_mem_sphere c) (Real.exp_pos _),
            norm_eq_of_mem_sphere]⟩)
      left_inv := fun z => Prod.ext rfl (Subtype.ext (by
        simp only
        rw [mobiusBoost_comp (norm_eq_of_mem_sphere c) (Real.exp_pos _) (Real.exp_pos _),
          ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          mobiusBoost_one, LinearIsometryEquiv.symm_apply_apply]))
      right_inv := fun z => Prod.ext rfl (Subtype.ext (by
        simp only
        rw [LinearIsometryEquiv.apply_symm_apply,
          mobiusBoost_comp (norm_eq_of_mem_sphere c) (Real.exp_pos _) (Real.exp_pos _),
          ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          mobiusBoost_one]))
      contMDiff_toFun := by
        have ht : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun w : I × Sphere => (w.1 : ℝ)) :=
          contMDiff_subtypeVal_Icc.comp contMDiff_fst
        have hx : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
            (fun w : I × Sphere => (w.2 : E4)) :=
          contMDiff_coe_sphere.comp contMDiff_snd
        have hrot : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
            (fun w : I × Sphere => rotPath p (-c) (w.1 : ℝ) (w.2 : E4)) :=
          (contDiff_rotPath p (-c)).contMDiff.comp
            (f := fun w : I × Sphere => ((w.1 : ℝ), (w.2 : E4))) (ht.prodMk_space hx)
        have hexp : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
            (fun w : I × Sphere => Real.exp ((w.1 : ℝ) * Real.log lam)) :=
          Real.contDiff_exp.contMDiff.comp (ht.mul contMDiff_const)
        have hmob : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
            (fun w : I × Sphere =>
              mobiusBoost (c : E4) (Real.exp ((w.1 : ℝ) * Real.log lam))
                (rotPath p (-c) (w.1 : ℝ) (w.2 : E4))) := by
          intro z
          have hrz : rotPath p (-c) (z.1 : ℝ) (z.2 : E4) ≠ 0 := by
            intro h
            have := (rotPath p (-c) (z.1 : ℝ)).norm_map (z.2 : E4)
            rw [h, norm_zero, norm_eq_of_mem_sphere] at this
            norm_num at this
          exact contMDiffAt_mobiusBoost_comp (norm_eq_of_mem_sphere c)
            (hexp z) (hrot z) (Real.exp_pos _) hrz
        exact contMDiff_fst.prodMk (hmob.codRestrict_sphere _)
      contMDiff_invFun := by
        have ht : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun w : I × Sphere => (w.1 : ℝ)) :=
          contMDiff_subtypeVal_Icc.comp contMDiff_fst
        have hx : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
            (fun w : I × Sphere => (w.2 : E4)) :=
          contMDiff_coe_sphere.comp contMDiff_snd
        have hexp : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
            (fun w : I × Sphere => Real.exp (-((w.1 : ℝ) * Real.log lam))) :=
          Real.contDiff_exp.contMDiff.comp ((ht.mul contMDiff_const).neg)
        have hmob : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
            (fun w : I × Sphere =>
              mobiusBoost (c : E4) (Real.exp (-((w.1 : ℝ) * Real.log lam))) (w.2 : E4)) :=
          fun w => contMDiffAt_mobiusBoost_comp (norm_eq_of_mem_sphere c)
            (hexp w) (hx w) (Real.exp_pos _) (ne_zero_of_mem_unit_sphere w.2)
        have hback : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
            (fun w : I × Sphere => (rotPath p (-c) (w.1 : ℝ)).symm
              (mobiusBoost (c : E4) (Real.exp (-((w.1 : ℝ) * Real.log lam))) (w.2 : E4))) :=
          (contDiff_rotPath_symm p (-c)).contMDiff.comp
            (f := fun w : I × Sphere => ((w.1 : ℝ),
              mobiusBoost (c : E4) (Real.exp (-((w.1 : ℝ) * Real.log lam))) (w.2 : E4)))
            (ht.prodMk_space hmob)
        exact contMDiff_fst.prodMk (hback.codRestrict_sphere _) }
  fst_apply _ := rfl
  snd_apply_zero' x := Subtype.ext (by
    change mobiusBoost (c : E4) (Real.exp ((0 : ℝ) * Real.log lam))
      (rotPath p (-c) 0 (x : E4)) = (x : E4)
    rw [zero_mul, Real.exp_zero, rotPath_zero, mobiusBoost_one])

theorem capCompressSphereDiffeotopy_final (p c : Sphere) {lam : ℝ} (hlam : 0 < lam) (x : Sphere) :
    ((capCompressSphereDiffeotopy p c lam).final x : E4) = capCompressMap p c lam (x : E4) := by
  rw [Diffeotopy.final_apply]
  change mobiusBoost (c : E4) (Real.exp ((1 : ℝ) * Real.log lam))
    (rotPath p (-c) 1 (x : E4)) = capCompressMap p c lam (x : E4)
  rw [one_mul, Real.exp_log hlam]
  rfl

/-- Smooth global orientation-preserving diffeomorphism of `E4` interpolating radially from `id`
on `{‖y‖ ≤ r₁}` to `capCompressMap p c lam` on `{r₂ ≤ ‖y‖}` while preserving norms. -/
def radialCompressDiffeo (p c : Sphere) (lam : ℝ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4 :=
  let θ : ℝ → ℝ := fun r => Real.smoothTransition ((r - r₁) / (r₂ - r₁))
  have hθ : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hθ0 : ∀ r ≤ r₁, θ r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  let F : E4 → E4 := fun y =>
    if y = 0 then 0 else
      mobiusBoost (c : E4) (Real.exp (θ ‖y‖ * Real.log lam)) (rotPath p (-c) (θ ‖y‖) y)
  let G : E4 → E4 := fun y =>
    if y = 0 then 0 else
      (rotPath p (-c) (θ ‖y‖)).symm (mobiusBoost (c : E4) (Real.exp (-(θ ‖y‖ * Real.log lam))) y)
  have hnormF : ∀ y, ‖F y‖ = ‖y‖ := fun y => by
    unfold F
    split_ifs with hy
    · simp [hy]
    · rw [norm_mobiusBoost (norm_eq_of_mem_sphere c) (Real.exp_pos _),
        LinearIsometryEquiv.norm_map]
  have hnormG : ∀ y, ‖G y‖ = ‖y‖ := fun y => by
    unfold G
    split_ifs with hy
    · simp [hy]
    · rw [LinearIsometryEquiv.norm_map,
        norm_mobiusBoost (norm_eq_of_mem_sphere c) (Real.exp_pos _)]
  { toFun := F
    invFun := G
    left_inv := fun y => by
      by_cases hy : y = 0
      · simp [F, G, hy]
      · have hFy : F y ≠ 0 := by
          intro h; have := hnormF y; rw [h, norm_zero] at this; exact hy (norm_eq_zero.mp this.symm)
        simp only [G, hFy, ↓reduceIte, hnormF]
        simp only [F, hy, ↓reduceIte]
        rw [mobiusBoost_comp (norm_eq_of_mem_sphere c) (Real.exp_pos _) (Real.exp_pos _),
          ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          mobiusBoost_one, LinearIsometryEquiv.symm_apply_apply]
    right_inv := fun y => by
      by_cases hy : y = 0
      · simp [F, G, hy]
      · have hGy : G y ≠ 0 := by
          intro h; have := hnormG y; rw [h, norm_zero] at this; exact hy (norm_eq_zero.mp this.symm)
        simp only [F, hGy, ↓reduceIte, hnormG]
        simp only [G, hy, ↓reduceIte]
        rw [LinearIsometryEquiv.apply_symm_apply,
          mobiusBoost_comp (norm_eq_of_mem_sphere c) (Real.exp_pos _) (Real.exp_pos _),
          ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          mobiusBoost_one]
    contMDiff_toFun := by
      intro y
      by_cases hy : y = 0
      · subst hy
        refine contMDiffAt_id.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₁)] with z hz
        have hzr : ‖z‖ ≤ r₁ := (mem_ball_zero_iff.mp hz).le
        change F z = z
        unfold F
        split_ifs with hz0
        · exact hz0.symm
        · rw [hθ0 ‖z‖ hzr, zero_mul, Real.exp_zero, rotPath_zero, mobiusBoost_one]
      · have hθy : ContDiffAt ℝ ∞ (fun z : E4 => θ ‖z‖) y :=
          hθ.contDiffAt.comp y (contDiffAt_id.norm ℝ hy)
        have hrot : ContDiffAt ℝ ∞ (fun z : E4 => rotPath p (-c) (θ ‖z‖) z) y :=
          contDiffAt_rotPath_comp p (-c) hθy contDiffAt_id
        have hexp : ContDiffAt ℝ ∞ (fun z : E4 => Real.exp (θ ‖z‖ * Real.log lam)) y :=
          Real.contDiff_exp.contDiffAt.comp y (hθy.mul contDiffAt_const)
        have hry : rotPath p (-c) (θ ‖y‖) y ≠ 0 := by
          intro h
          have := (rotPath p (-c) (θ ‖y‖)).norm_map y
          rw [h, norm_zero] at this
          exact hy (norm_eq_zero.mp this.symm)
        have hmain : ContDiffAt ℝ ∞ (fun z : E4 =>
            mobiusBoost (c : E4) (Real.exp (θ ‖z‖ * Real.log lam))
              (rotPath p (-c) (θ ‖z‖) z)) y :=
          contDiffAt_mobiusBoost_comp (norm_eq_of_mem_sphere c) hexp hrot (Real.exp_pos _) hry
        refine hmain.contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds hy] with z hz
        change F z = _
        simp [F, hz]
    contMDiff_invFun := by
      intro y
      by_cases hy : y = 0
      · subst hy
        refine contMDiffAt_id.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₁)] with z hz
        have hzr : ‖z‖ ≤ r₁ := (mem_ball_zero_iff.mp hz).le
        change G z = z
        unfold G
        split_ifs with hz0
        · exact hz0.symm
        · rw [hθ0 ‖z‖ hzr, zero_mul, neg_zero, Real.exp_zero, mobiusBoost_one]
          exact (rotPath p (-c) 0).injective
            (by rw [LinearIsometryEquiv.apply_symm_apply, rotPath_zero])
      · have hθy : ContDiffAt ℝ ∞ (fun z : E4 => θ ‖z‖) y :=
          hθ.contDiffAt.comp y (contDiffAt_id.norm ℝ hy)
        have hexp : ContDiffAt ℝ ∞ (fun z : E4 => Real.exp (-(θ ‖z‖ * Real.log lam))) y :=
          Real.contDiff_exp.contDiffAt.comp y (hθy.mul contDiffAt_const).neg
        have hmob : ContDiffAt ℝ ∞ (fun z : E4 =>
            mobiusBoost (c : E4) (Real.exp (-(θ ‖z‖ * Real.log lam))) z) y :=
          contDiffAt_mobiusBoost_comp (norm_eq_of_mem_sphere c) hexp contDiffAt_id
            (Real.exp_pos _) hy
        have hmain : ContDiffAt ℝ ∞ (fun z : E4 =>
            (rotPath p (-c) (θ ‖z‖)).symm
              (mobiusBoost (c : E4) (Real.exp (-(θ ‖z‖ * Real.log lam))) z)) y :=
          contDiffAt_rotPath_symm_comp p (-c) hθy hmob
        refine hmain.contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds hy] with z hz
        change G z = _
        simp [G, hz] }

theorem norm_radialCompressDiffeo (p c : Sphere) (lam : ℝ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (y : E4) :
    ‖radialCompressDiffeo p c lam hr₁ hr₁₂ y‖ = ‖y‖ := by
  change ‖if y = 0 then 0 else _‖ = ‖y‖
  split_ifs with hy
  · simp [hy]
  · rw [norm_mobiusBoost (norm_eq_of_mem_sphere c) (Real.exp_pos _),
      LinearIsometryEquiv.norm_map]

theorem radialCompressDiffeo_of_le (p c : Sphere) (lam : ℝ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y : E4} (hy : ‖y‖ ≤ r₁) :
    radialCompressDiffeo p c lam hr₁ hr₁₂ y = y := by
  change (if y = 0 then 0 else _) = y
  split_ifs with hy0
  · exact hy0.symm
  · dsimp only
    have hθ : Real.smoothTransition ((‖y‖ - r₁) / (r₂ - r₁)) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    rw [hθ, zero_mul, Real.exp_zero, rotPath_zero, mobiusBoost_one]

theorem radialCompressDiffeo_of_ge (p c : Sphere) {lam r₁ r₂ : ℝ} (hlam : 0 < lam)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y : E4} (hy : r₂ ≤ ‖y‖) :
    radialCompressDiffeo p c lam hr₁ hr₁₂ y = capCompressMap p c lam y := by
  have hy0 : y ≠ 0 := norm_pos_iff.mp ((hr₁.trans hr₁₂).trans_le hy)
  change (if y = 0 then 0 else _) = _
  simp only [hy0, ↓reduceIte]
  have hθ : Real.smoothTransition ((‖y‖ - r₁) / (r₂ - r₁)) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
  rw [hθ, one_mul, Real.exp_log hlam]
  rfl

theorem radialCompressDiffeo_symm_of_ge (p c : Sphere) {lam r₁ r₂ : ℝ} (hlam : 0 < lam)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y : E4} (hy : r₂ ≤ ‖y‖) :
    (radialCompressDiffeo p c lam hr₁ hr₁₂).symm y = capCompressInv p c lam y := by
  apply (radialCompressDiffeo p c lam hr₁ hr₁₂).injective
  change radialCompressDiffeo p c lam hr₁ hr₁₂ ((radialCompressDiffeo p c lam hr₁ hr₁₂).symm y) =
    radialCompressDiffeo p c lam hr₁ hr₁₂ (capCompressInv p c lam y)
  rw [Diffeomorph.apply_symm_apply,
    radialCompressDiffeo_of_ge p c hlam hr₁ hr₁₂
      (by rwa [norm_capCompressInv p c hlam]),
    capCompressMap_capCompressInv p c hlam]

theorem isOrientationPreservingAt_radialCompressDiffeo (p c : Sphere) (lam : ℝ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (y : E4) :
    Manifold.Orientation.IsOrientationPreservingAt stdOrientation stdOrientation
      (radialCompressDiffeo p c lam hr₁ hr₁₂) y := by
  let Φ := radialCompressDiffeo p c lam hr₁ hr₁₂
  have h0 : Manifold.Orientation.IsOrientationPreservingAt stdOrientation stdOrientation Φ 0 := by
    refine isOrientationPreservingAt_congr
      (Manifold.Orientation.isOrientationPreservingAt_id stdOrientation 0) ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₁)] with z hz
    exact radialCompressDiffeo_of_le p c lam hr₁ hr₁₂ (mem_ball_zero_iff.mp hz).le
  exact (isPreconnected_univ.isOrientationPreservingAt_iff
    (fun z _ => Φ.contMDiff.contMDiffAt.of_le (by simp))
    (fun z _ => Φ.isInvertible_mfderiv (by simp))
    stdOrientation stdOrientation (mem_univ 0) (mem_univ y)).mp h0

/-- Push a framed link forward by `capCompressMap p c lam`. -/
def pushLink (L : FramedLink) (p c : Sphere) {lam : ℝ} (hlam : 0 < lam) : FramedLink where
  cone := capCompressMap p c lam '' L.cone
  f := L.f ∘ capCompressInv p c lam
  smul_mem_cone t ht y := by
    constructor
    · rintro ⟨z, hz, hzy⟩
      refine ⟨t⁻¹ • z, (L.smul_mem_cone t⁻¹ (inv_pos.mpr ht) z).mpr hz, ?_⟩
      rw [capCompressMap_smul p c lam (inv_pos.mpr ht), hzy, smul_smul,
        inv_mul_cancel₀ ht.ne', one_smul]
    · rintro ⟨z, hz, rfl⟩
      exact ⟨t • z, (L.smul_mem_cone t ht z).mpr hz, capCompressMap_smul p c lam ht z⟩
  f_smul t ht y := by
    change L.f (capCompressInv p c lam (t • y)) = L.f (capCompressInv p c lam y)
    rw [capCompressInv_smul p c lam ht, L.f_smul t ht]
  zero_notMem := by
    rintro ⟨z, hz, h0⟩
    have hz0 : z = 0 := by
      have := norm_capCompressMap p c hlam z
      rw [h0, norm_zero] at this
      exact norm_eq_zero.mp this.symm
    exact L.zero_notMem (hz0 ▸ hz)
  isClosed := by
    let e := (capCompressSphereDiffeotopy p c lam).final.toHomeomorph
    have hEq : (capCompressMap p c lam '' L.cone) ∩ Sphere =
        Subtype.val '' (e '' (Subtype.val ⁻¹' (L.cone ∩ Sphere))) := by
      ext x
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hxS⟩
        have hzS : z ∈ Sphere := by
          rw [mem_sphere_zero_iff_norm] at hxS ⊢
          rwa [norm_capCompressMap p c hlam] at hxS
        refine ⟨e ⟨z, hzS⟩, ⟨⟨z, hzS⟩, ⟨hz, hzS⟩, rfl⟩, ?_⟩
        exact capCompressSphereDiffeotopy_final p c hlam ⟨z, hzS⟩
      · rintro ⟨_, ⟨⟨z, hzS⟩, ⟨hz, -⟩, rfl⟩, rfl⟩
        refine ⟨⟨z, hz, (capCompressSphereDiffeotopy_final p c hlam ⟨z, hzS⟩).symm⟩,
          (e ⟨z, hzS⟩).property⟩
    rw [hEq]
    have hcomp : IsCompact (Subtype.val ⁻¹' (L.cone ∩ Sphere) : Set Sphere) :=
      isClosed_induced_iff.mpr ⟨L.cone ∩ Sphere, L.isClosed, rfl⟩ |>.isCompact
    exact ((hcomp.image e.continuous).image continuous_subtypeVal).isClosed
  f_eq_zero := by
    rintro _ ⟨z, hz, rfl⟩
    change L.f (capCompressInv p c lam (capCompressMap p c lam z)) = 0
    rw [capCompressInv_capCompressMap p c hlam]
    exact L.f_eq_zero z hz
  smooth := by
    rw [eventually_nhdsSet_iff_forall]
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := fun h => L.zero_notMem (h ▸ hz)
    have hxz0 : capCompressMap p c lam z ≠ 0 := by
      intro h; have := norm_capCompressMap p c hlam z; rw [h, norm_zero] at this
      exact hz0 (norm_eq_zero.mp this.symm)
    have hsmL : ∀ᶠ w in 𝓝 (capCompressInv p c lam (capCompressMap p c lam z)),
        ContDiffAt ℝ ∞ L.f w := by
      rw [capCompressInv_capCompressMap p c hlam]
      exact eventually_nhdsSet_iff_forall.mp L.smooth z hz
    have hcontInv : ContinuousAt (capCompressInv p c lam) (capCompressMap p c lam z) :=
      (contDiffAt_capCompressInv p c hlam hxz0).continuousAt
    have hnear : ∀ᶠ x in 𝓝 (capCompressMap p c lam z),
        ContDiffAt ℝ ∞ L.f (capCompressInv p c lam x) ∧ x ≠ 0 :=
      (hcontInv.eventually hsmL).and (isOpen_ne.mem_nhds hxz0)
    exact hnear.mono fun x ⟨hf, hx0⟩ =>
      hf.comp x (contDiffAt_capCompressInv p c hlam hx0)
  zeros := by
    rw [eventually_nhdsSet_iff_forall]
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := fun h => L.zero_notMem (h ▸ hz)
    have hxz0 : capCompressMap p c lam z ≠ 0 := by
      intro h; have := norm_capCompressMap p c hlam z; rw [h, norm_zero] at this
      exact hz0 (norm_eq_zero.mp this.symm)
    have hzL : ∀ᶠ w in 𝓝 (capCompressInv p c lam (capCompressMap p c lam z)),
        L.f w = 0 → w ∈ L.cone := by
      rw [capCompressInv_capCompressMap p c hlam]
      exact eventually_nhdsSet_iff_forall.mp L.zeros z hz
    have hcontInv : ContinuousAt (capCompressInv p c lam) (capCompressMap p c lam z) :=
      (contDiffAt_capCompressInv p c hlam hxz0).continuousAt
    exact (hcontInv.eventually hzL).mono
      fun x hx hfx => ⟨capCompressInv p c lam x, hx hfx, capCompressMap_capCompressInv p c hlam x⟩
  submersion := by
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := fun h => L.zero_notMem (h ▸ hz)
    have hxz0 : capCompressMap p c lam z ≠ 0 := by
      intro h; have := norm_capCompressMap p c hlam z; rw [h, norm_zero] at this
      exact hz0 (norm_eq_zero.mp this.symm)
    have hinvD : DifferentiableAt ℝ (capCompressInv p c lam) (capCompressMap p c lam z) :=
      (contDiffAt_capCompressInv p c hlam hxz0).differentiableAt (by simp)
    have hmapD : DifferentiableAt ℝ (capCompressMap p c lam) z :=
      (contDiffAt_capCompressMap p c hlam hz0).differentiableAt (by simp)
    have hfD : DifferentiableAt ℝ L.f (capCompressInv p c lam (capCompressMap p c lam z)) := by
      rw [capCompressInv_capCompressMap p c hlam]
      exact (L.smooth.self_of_nhdsSet z hz).differentiableAt (by simp)
    have hcomp_id : (fderiv ℝ (capCompressInv p c lam) (capCompressMap p c lam z)).comp
        (fderiv ℝ (capCompressMap p c lam) z) = ContinuousLinearMap.id ℝ E4 := by
      have hid : capCompressInv p c lam ∘ capCompressMap p c lam = id :=
        funext (capCompressInv_capCompressMap p c hlam)
      rw [← fderiv_comp z hinvD hmapD, hid, fderiv_id]
    have hsurjInv : Surjective (fderiv ℝ (capCompressInv p c lam) (capCompressMap p c lam z)) :=
      fun v => ⟨fderiv ℝ (capCompressMap p c lam) z v, by
        have := congrArg (fun A : E4 →L[ℝ] E4 => A v) hcomp_id
        simpa using this⟩
    rw [fderiv_comp _ hfD hinvD, capCompressInv_capCompressMap p c hlam]
    exact (L.submersion z hz).comp hsurjInv

/-- Chosen pole-avoidance data and compression parameter for compressing `L` into `ball c ε`. -/
structure CompressionParams (L : FramedLink) (c : Sphere) (ε : ℝ) where
  /-- Missed pole of `L` on `S³`. -/
  pole : Sphere
  /-- The pole avoids the spherical support of `L`. -/
  avoids : (pole : E4) ∉ Movie.linkSupport L
  /-- Möbius dilation parameter. -/
  lam : ℝ
  /-- Positivity of the Möbius parameter. -/
  lam_pos : 0 < lam
  /-- The pushed cone lies inside the target open circular cone. -/
  cone_subset : (pushLink L pole c lam_pos).cone ⊆ openCone (c : E4) (1 - (min ε 1) ^ 2 / 2)

/-- Select a missed pole and a sufficiently small Möbius parameter for `L` and `ball c ε`. -/
def chooseCompressionParams (L : FramedLink) (c : Sphere) {ε : ℝ} (hε : 0 < ε) :
    CompressionParams L c ε := by
  classical
  let p : Sphere := ⟨(Movie.exists_link_pole L).choose, (Movie.exists_link_pole L).choose_spec.1⟩
  have hp : (p : E4) ∉ Movie.linkSupport L := (Movie.exists_link_pole L).choose_spec.2
  let R := rotPath p (-c) 1
  let K : Set E4 := R '' Movie.linkSupport L
  have hKclosed : IsClosed K := R.toHomeomorph.isClosed_image.mpr L.isClosed
  have hnc : (-(c : E4)) ∉ K := by
    rintro ⟨x, hx, hRx⟩
    have hRp : R (p : E4) = -(c : E4) := rotPath_one_pole p (-c)
    exact hp ((R.injective (hRx.trans hRp.symm)) ▸ hx)
  have hη_ex : ∃ η > 0, ball (-(c : E4)) η ⊆ Kᶜ :=
    Metric.isOpen_iff.mp hKclosed.isOpen_compl (-(c : E4)) hnc
  let η : ℝ := hη_ex.choose
  have hη : 0 < η := hη_ex.choose_spec.1
  have hηball : ball (-(c : E4)) η ⊆ Kᶜ := hη_ex.choose_spec.2
  let δ : ℝ := η ^ 2 / 2
  have hδ : 0 < δ := by positivity
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  let α : ℝ := 1 - ε' ^ 2 / 2
  have hα1 : α < 1 := by simp only [α]; nlinarith
  let lam : ℝ := Real.sqrt (δ * (1 - α)) / 4
  have hlam : 0 < lam := div_pos (Real.sqrt_pos.mpr (mul_pos hδ (by linarith))) (by norm_num)
  have hbound : 4 * lam ^ 2 < δ * (1 - α) := by
    have hsq : lam ^ 2 = δ * (1 - α) / 16 := by
      simp only [lam, div_pow]
      rw [Real.sq_sqrt (mul_pos hδ (by linarith)).le]
      norm_num
    rw [hsq]
    linarith [mul_pos hδ (by linarith : 0 < 1 - α)]
  refine ⟨p, hp, lam, hlam, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz0 : z ≠ 0 := fun h => L.zero_notMem (h ▸ hz)
  have hRz0 : R z ≠ 0 := fun h => hz0 (R.injective (h.trans (map_zero R).symm))
  have hz_norm : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  have hz_unit : ‖z‖⁻¹ • z ∈ Movie.linkSupport L :=
    ⟨(L.smul_mem_cone _ (inv_pos.mpr (norm_pos_iff.mpr hz0)) z).mpr hz,
      mem_sphere_zero_iff_norm.mpr hz_norm⟩
  have hRu : R (‖z‖⁻¹ • z) ∈ K := ⟨_, hz_unit, rfl⟩
  have hdist : η ≤ dist (R (‖z‖⁻¹ • z)) (-(c : E4)) := by
    by_contra hlt
    exact hηball (mem_ball.mpr (lt_of_not_ge hlt)) hRu
  have hnorm_add : η ≤ ‖R (‖z‖⁻¹ • z) + (c : E4)‖ := by
    simpa only [dist_eq_norm, sub_neg_eq_add] using hdist
  have hRu_norm : ‖R (‖z‖⁻¹ • z)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hz_norm]
  have h1plus : δ ≤ 1 + ⟪R (‖z‖⁻¹ • z), (c : E4)⟫ := by
    have hsq : ‖R (‖z‖⁻¹ • z) + (c : E4)‖ ^ 2 = 2 * (1 + ⟪R (‖z‖⁻¹ • z), (c : E4)⟫) := by
      rw [norm_add_sq_real, hRu_norm, norm_eq_of_mem_sphere c]
      ring
    have hη2 : η ^ 2 ≤ ‖R (‖z‖⁻¹ • z) + (c : E4)‖ ^ 2 := by nlinarith
    simp only [δ]
    linarith
  have hRz_delta : δ * ‖R z‖ ≤ ‖R z‖ + ⟪R z, (c : E4)⟫ := by
    have hnr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have h1 := mul_le_mul_of_nonneg_left h1plus hnr.le
    rw [map_smul, inner_smul_left, RCLike.conj_to_real] at h1
    rw [LinearIsometryEquiv.norm_map]
    have hmul : ‖z‖ * (1 + ‖z‖⁻¹ * ⟪R z, (c : E4)⟫) = ‖z‖ + ⟪R z, (c : E4)⟫ := by
      field_simp [hnr.ne']
    linarith
  exact mobiusBoost_mem_openCone (norm_eq_of_mem_sphere c) hlam hα1 hbound hRz0 hRz_delta

/-- Conformal cap compression of any framed link `L` into the open spherical cap `ball c ε ∩ S³`
(MWW l.1045–1076; F l.1294–1302). -/
def compressLink (L : FramedLink) (c : Sphere) {ε : ℝ} (hε : 0 < ε) : FramedLink :=
  let P := chooseCompressionParams L c hε
  pushLink L P.pole c P.lam_pos

/-- The cone over `compressLink L c hε` lies inside the open circular cone of radius `min ε 1`. -/
theorem compressLink_cone_subset_openCone (L : FramedLink) (c : Sphere) {ε : ℝ} (hε : 0 < ε) :
    (compressLink L c hε).cone ⊆ openCone (c : E4) (1 - (min ε 1) ^ 2 / 2) :=
  (chooseCompressionParams L c hε).cone_subset

/-- The spherical support of `compressLink L c hε` lies inside the open cap `ball c ε ∩ S³`. -/
theorem compressLink_support_subset_ball (L : FramedLink) (c : Sphere) {ε : ℝ} (hε : 0 < ε) :
    Movie.linkSupport (compressLink L c hε) ⊆ ball (c : E4) ε ∩ Sphere := by
  rintro x ⟨hxC, hxS⟩
  refine ⟨?_, hxS⟩
  have hcone := compressLink_cone_subset_openCone L c hε hxC
  have hlt := (mem_openCone_iff_dist_lt_on_sphere (norm_eq_of_mem_sphere c)
    (mem_sphere_zero_iff_norm.mp hxS) (lt_min hε one_pos)).mp hcone
  exact mem_ball.mpr (hlt.trans_le (min_le_left ε 1))

/-- `compressLink L c hε` is smoothly isotopic to `L` on `S³` via an explicit diffeotopy of `S³`. -/
theorem compressLink_isotopic_on_sphere (L : FramedLink) (c : Sphere) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : TauCeti.Diffeotopy (𝓡 3) ∞ Sphere,
      (∀ x : Sphere, (Φ.final x : E4) ∈ Movie.linkSupport (compressLink L c hε) ↔
        (x : E4) ∈ Movie.linkSupport L) ∧
      (∀ x : Sphere, (compressLink L c hε).f (Φ.final x : E4) = L.f (x : E4)) := by
  let P := chooseCompressionParams L c hε
  refine ⟨capCompressSphereDiffeotopy P.pole c P.lam, fun x => ?_, fun x => ?_⟩
  · rw [capCompressSphereDiffeotopy_final P.pole c P.lam_pos]
    constructor
    · rintro ⟨⟨z, hz, hzx⟩, -⟩
      have hzx' : z = (x : E4) := by
        have := congrArg (capCompressInv P.pole c P.lam) hzx
        rwa [capCompressInv_capCompressMap P.pole c P.lam_pos,
          capCompressInv_capCompressMap P.pole c P.lam_pos] at this
      exact ⟨hzx' ▸ hz, x.property⟩
    · rintro ⟨hx, -⟩
      refine ⟨⟨(x : E4), hx, rfl⟩, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_capCompressMap P.pole c P.lam_pos,
        norm_eq_of_mem_sphere]
  · rw [capCompressSphereDiffeotopy_final P.pole c P.lam_pos]
    change L.f (capCompressInv P.pole c P.lam (capCompressMap P.pole c P.lam (x : E4))) =
      L.f (x : E4)
    rw [capCompressInv_capCompressMap P.pole c P.lam_pos]

/-- Explicit spherical cobordism realizing the cap compression from `L` to `compressLink L c hε`
(MWW l.1045–1076; F l.1294–1302). -/
def compressLinkCobordism (L : FramedLink) (c : Sphere) {ε : ℝ} (hε : 0 < ε) :
    Movie.SphericalCobordism L (compressLink L c hε) :=
  let P := chooseCompressionParams L c hε
  let Φ := radialCompressDiffeo P.pole c P.lam (r₁ := 5 / 8) (r₂ := 3 / 4)
    (by norm_num) (by norm_num)
  have hend : (compressLink L c hε).toSurfaceData.IsMapOf Φ.toEquiv L.toSurfaceData := by
    filter_upwards [(isCompact_closedBall (0 : E4) (3 / 4)).compl_mem_cocompact] with x hx
    have hge : (3 / 4 : ℝ) ≤ ‖x‖ := by
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le
    have hsymm : Φ.symm x = capCompressInv P.pole c P.lam x :=
      radialCompressDiffeo_symm_of_ge P.pole c P.lam_pos (by norm_num) (by norm_num) hge
    refine ⟨by change L.f (capCompressInv P.pole c P.lam x) = L.f (Φ.symm x); rw [hsymm], ?_⟩
    change x ∈ capCompressMap P.pole c P.lam '' L.cone ↔ Φ.symm x ∈ L.cone
    rw [hsymm]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [capCompressInv_capCompressMap P.pole c P.lam_pos]
    · intro hxL
      exact ⟨capCompressInv P.pole c P.lam x, hxL,
        capCompressMap_capCompressInv P.pole c P.lam_pos x⟩
  let F := (Filling.radial L (1 / 2) (by norm_num) ()).map Φ
    (isOrientationPreservingAt_radialCompressDiffeo P.pole c P.lam (by norm_num) (by norm_num))
    hend
  { filling := F
    one := rfl
    input := rfl
    input_chart := by
      have hsub : closedBall (0 : E4) 1 ⊆ ball (0 : E4) (5 / 4) :=
        closedBall_subset_ball (by norm_num)
      refine eventually_of_mem (isOpen_ball.mem_nhdsSet.mpr hsub) fun y hy => ?_
      change Φ ((1 / 2 : ℝ) • y) = (1 / 2 : ℝ) • y
      refine radialCompressDiffeo_of_le P.pole c P.lam (by norm_num) (by norm_num) ?_
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hy' : ‖y‖ < 5 / 4 := mem_ball_zero_iff.mp hy
      linarith
    inUnitBall := by
      refine ⟨fun _ => ?_, 3 / 4, by norm_num, fun x hx => ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        rw [mem_ball_zero_iff]
        change ‖Φ ((1 / 2 : ℝ) • y)‖ < 1
        rw [norm_radialCompressDiffeo, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hy' : ‖y‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hy
        linarith
      · have hsymm : Φ.symm x = capCompressInv P.pole c P.lam x :=
          radialCompressDiffeo_symm_of_ge P.pole c P.lam_pos (by norm_num) (by norm_num) hx
        have hnorm : Φ.symm x ∈ {y : E4 | (1 / 2 : ℝ) ≤ ‖y‖} := by
          change (1 / 2 : ℝ) ≤ ‖Φ.symm x‖
          rw [hsymm, norm_capCompressInv P.pole c P.lam_pos]
          linarith
        refine ⟨by change L.f (Φ.symm x) = L.f (capCompressInv P.pole c P.lam x); rw [hsymm], ?_⟩
        rw [Filling.map_surface, SurfaceData.mem_map_carrier]
        change Φ.symm x ∈ L.cone ∩ {y | (1 / 2 : ℝ) ≤ ‖y‖} ↔
          x ∈ capCompressMap P.pole c P.lam '' L.cone
        rw [mem_inter_iff, and_iff_left hnorm, hsymm]
        constructor
        · intro hxL
          exact ⟨capCompressInv P.pole c P.lam x, hxL,
            capCompressMap_capCompressInv P.pole c P.lam_pos x⟩
        · rintro ⟨z, hz, rfl⟩
          rwa [capCompressInv_capCompressMap P.pole c P.lam_pos] }

/-! ### Radially cut off sector-shift diffeomorphism of `E4` -/

/-- `deriv Real.smoothTransition` is globally bounded on `ℝ`. -/
theorem exists_deriv_smoothTransition_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcont : Continuous (fun t => |deriv Real.smoothTransition t|) :=
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).abs
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max B 1, lt_max_of_lt_right one_pos, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have := hB t ht
    rw [Real.norm_eq_abs, abs_abs] at this
    exact this.trans (le_max_left B 1)
  · have hzero : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.mp ht with hlt | hgt
      · have hlt' : t ∈ Iio (0 : ℝ) := lt_of_not_ge hlt
        have heq : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          eventually_of_mem (isOpen_Iio.mem_nhds hlt') fun s hs =>
            Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
        rw [heq.deriv_eq, deriv_const]
      · have hgt' : t ∈ Ioi (1 : ℝ) := lt_of_not_ge hgt
        have heq : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
          eventually_of_mem (isOpen_Ioi.mem_nhds hgt') fun s hs =>
            Real.smoothTransition.one_of_one_le (le_of_lt hs)
        rw [heq.deriv_eq, deriv_const]
    rw [hzero, abs_zero]
    exact (lt_max_of_lt_right one_pos).le

/-- Positive uniform bound on `|deriv Real.smoothTransition|`. -/
def smoothTransitionDerivBound : ℝ :=
  exists_deriv_smoothTransition_bound.choose

theorem smoothTransitionDerivBound_pos : 0 < smoothTransitionDerivBound :=
  exists_deriv_smoothTransition_bound.choose_spec.1

theorem abs_deriv_smoothTransition_le (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ smoothTransitionDerivBound :=
  exists_deriv_smoothTransition_bound.choose_spec.2 t

/-- Radial cutoff equal to `1` for `r ≤ 1 / 4` and `0` for `3 / 4 ≤ r`. -/
def radialCutoff (r : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 * r - 1 / 2)

theorem radialCutoff_of_le {r : ℝ} (hr : r ≤ 1 / 4) : radialCutoff r = 1 := by
  have h0 : Real.smoothTransition (2 * r - 1 / 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  unfold radialCutoff
  rw [h0]
  norm_num

theorem radialCutoff_of_ge {r : ℝ} (hr : 3 / 4 ≤ r) : radialCutoff r = 0 := by
  have h1 : Real.smoothTransition (2 * r - 1 / 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  unfold radialCutoff
  rw [h1]
  norm_num

theorem radialCutoff_nonneg (r : ℝ) : 0 ≤ radialCutoff r :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem radialCutoff_le_one (r : ℝ) : radialCutoff r ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

theorem contDiff_radialCutoff : ContDiff ℝ ∞ radialCutoff :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem abs_deriv_radialCutoff_le (r : ℝ) :
    |deriv radialCutoff r| ≤ 2 * smoothTransitionDerivBound := by
  have hd : HasDerivAt (fun x : ℝ => 2 * x - 1 / 2) 2 r := by
    simpa using ((hasDerivAt_id r).const_mul (2 : ℝ)).sub_const (1 / 2 : ℝ)
  have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 * r - 1 / 2))
      (2 * r - 1 / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hcomp : HasDerivAt (Real.smoothTransition ∘ fun x : ℝ => 2 * x - 1 / 2)
      (deriv Real.smoothTransition (2 * r - 1 / 2) * 2) r := HasDerivAt.comp r hst hd
  have hrc : HasDerivAt radialCutoff (0 - deriv Real.smoothTransition (2 * r - 1 / 2) * 2) r :=
    (hasDerivAt_const r (1 : ℝ)).sub hcomp
  rw [hrc.deriv, zero_sub, abs_neg, abs_mul, mul_comm, abs_of_pos two_pos]
  linarith [abs_deriv_smoothTransition_le (2 * r - 1 / 2)]

/-- Radial shift amplitude small enough to make `x ↦ x + radialCutoff ‖x‖ • (shiftDist • c)` a
global diffeomorphism fixing `{3 / 4 ≤ ‖x‖}` with inverse fixing `{7 / 8 ≤ ‖x‖}`. -/
def shiftDist : ℝ :=
  min (1 / 8) (1 / (4 * smoothTransitionDerivBound))

theorem shiftDist_pos : 0 < shiftDist :=
  lt_min (by norm_num) (div_pos one_pos (mul_pos (by norm_num) smoothTransitionDerivBound_pos))

theorem shiftDist_le_eighth : shiftDist ≤ 1 / 8 :=
  min_le_left _ _

theorem two_mul_bound_mul_shiftDist_le_half :
    2 * smoothTransitionDerivBound * shiftDist ≤ 1 / 2 := by
  have h1 : shiftDist ≤ 1 / (4 * smoothTransitionDerivBound) := min_le_right _ _
  have hM := smoothTransitionDerivBound_pos
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * smoothTransitionDerivBound)
  have h3 : 2 * smoothTransitionDerivBound * (1 / (4 * smoothTransitionDerivBound)) = 1 / 2 := by
    field_simp [hM.ne']
    norm_num
  linarith

/-- Smooth displacement field translating a neighborhood of the origin toward `c`. -/
def sectorShiftField (c : Sphere) (x : E4) : E4 :=
  (radialCutoff ‖x‖ * shiftDist) • (c : E4)

theorem contDiff_sectorShiftField (c : Sphere) :
    ContDiff ℝ ∞ (sectorShiftField c) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    refine (contDiffAt_const (c := shiftDist • (c : E4))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with z hz
    simp [sectorShiftField, radialCutoff_of_le (mem_ball_zero_iff.mp hz).le]
  · exact ((contDiff_radialCutoff.contDiffAt.comp x (contDiffAt_id.norm ℝ hx)).mul
      contDiffAt_const).smul contDiffAt_const

theorem lipschitzWith_sectorShiftField (c : Sphere) :
    LipschitzWith (1 / 2 : ℝ≥0) (sectorShiftField c) := by
  let K : ℝ≥0 := ⟨2 * smoothTransitionDerivBound,
    mul_nonneg two_pos.le smoothTransitionDerivBound_pos.le⟩
  have hlip_cut : LipschitzWith K radialCutoff :=
    lipschitzWith_of_nnNorm_deriv_le (contDiff_radialCutoff.differentiable (by simp)) fun r => by
      change ‖deriv radialCutoff r‖₊ ≤ K
      rw [← NNReal.coe_le_coe]
      change |deriv radialCutoff r| ≤ 2 * smoothTransitionDerivBound
      exact abs_deriv_radialCutoff_le r
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, sectorShiftField, sectorShiftField, ← sub_smul, norm_smul,
    norm_eq_of_mem_sphere c, mul_one, ← sub_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos shiftDist_pos]
  have h1 : |radialCutoff ‖x‖ - radialCutoff ‖y‖| ≤
      2 * smoothTransitionDerivBound * |‖x‖ - ‖y‖| := by
    have h0 := hlip_cut.dist_le_mul ‖x‖ ‖y‖
    rw [Real.dist_eq, Real.dist_eq] at h0
    exact h0
  have h2 : |‖x‖ - ‖y‖| ≤ dist x y := by
    rw [dist_eq_norm]
    exact abs_norm_sub_norm_le x y
  have h3 : |radialCutoff ‖x‖ - radialCutoff ‖y‖| * shiftDist ≤
      (2 * smoothTransitionDerivBound * shiftDist) * dist x y := by
    have hcoeff : 0 ≤ 2 * smoothTransitionDerivBound * shiftDist :=
      mul_nonneg (mul_nonneg two_pos.le smoothTransitionDerivBound_pos.le) shiftDist_pos.le
    have ha := mul_le_mul_of_nonneg_right h1 shiftDist_pos.le
    have hb := mul_le_mul_of_nonneg_left h2 hcoeff
    linarith
  have h4 : (2 * smoothTransitionDerivBound * shiftDist) * dist x y ≤
      ((1 / 2 : ℝ≥0) : ℝ) * dist x y := by
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    simpa using two_mul_bound_mul_shiftDist_le_half
  exact h3.trans h4

/-- Global orientation-preserving diffeomorphism of `E4` translating `closedBall 0 (1/4)` by
`shiftDist • c` and fixing `{3 / 4 ≤ ‖x‖}` pointwise. -/
def sectorShiftDiffeo (c : Sphere) : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4 :=
  (Movie.smallDisplacementMotion (contDiff_sectorShiftField c)
    (lipschitzWith_sectorShiftField c) (by norm_num)).final

theorem sectorShiftDiffeo_apply (c : Sphere) (x : E4) :
    sectorShiftDiffeo c x = x + (radialCutoff ‖x‖ * shiftDist) • (c : E4) :=
  Movie.smallDisplacementMotion_final (contDiff_sectorShiftField c)
    (lipschitzWith_sectorShiftField c) (by norm_num) x

theorem isOrientationPreservingAt_sectorShiftDiffeo (c : Sphere) (x : E4) :
    Manifold.Orientation.IsOrientationPreservingAt stdOrientation stdOrientation
      (sectorShiftDiffeo c) x :=
  (Movie.smallDisplacementMotion (contDiff_sectorShiftField c)
    (lipschitzWith_sectorShiftField c) (by norm_num)).isOrientationPreservingAt_final
    (by simp) stdOrientation x

theorem sectorShiftDiffeo_of_le (c : Sphere) {x : E4} (hx : ‖x‖ ≤ 1 / 4) :
    sectorShiftDiffeo c x = x + shiftDist • (c : E4) := by
  rw [sectorShiftDiffeo_apply, radialCutoff_of_le hx, one_mul]

theorem sectorShiftDiffeo_of_ge (c : Sphere) {x : E4} (hx : 3 / 4 ≤ ‖x‖) :
    sectorShiftDiffeo c x = x := by
  rw [sectorShiftDiffeo_apply, radialCutoff_of_ge hx, zero_mul, zero_smul, add_zero]

theorem sectorShiftDiffeo_symm_of_ge (c : Sphere) {x : E4} (hx : 7 / 8 ≤ ‖x‖) :
    (sectorShiftDiffeo c).symm x = x := by
  let z := (sectorShiftDiffeo c).symm x
  have hxz : x = z + (radialCutoff ‖z‖ * shiftDist) • (c : E4) := by
    simpa only [sectorShiftDiffeo_apply] using ((sectorShiftDiffeo c).apply_symm_apply x).symm
  have hdiff : ‖x - z‖ ≤ 1 / 8 := by
    have hsub : x - z = (radialCutoff ‖z‖ * shiftDist) • (c : E4) :=
      (eq_sub_of_add_eq' hxz.symm).symm
    rw [hsub, norm_smul, norm_eq_of_mem_sphere c, mul_one,
      Real.norm_of_nonneg (mul_nonneg (radialCutoff_nonneg _) shiftDist_pos.le)]
    have h1 := radialCutoff_le_one ‖z‖
    have h2 := shiftDist_le_eighth
    nlinarith [shiftDist_pos]
  have hz_ge : 3 / 4 ≤ ‖z‖ := by
    have := norm_sub_norm_le x z
    linarith
  have hfix : sectorShiftDiffeo c z = z := sectorShiftDiffeo_of_ge c hz_ge
  exact hfix.symm.trans ((sectorShiftDiffeo c).apply_symm_apply x)

/-! ### Geometric multi-input split union and normalized split ball (`n ≥ 2`) -/

open Classical in
/-- Piecewise defining map on the disjoint equatorial open cones. -/
def equatorPiecewise {n : ℕ} (g : Fin n → E4 → E2) (x : E4) : E2 :=
  if h : ∃ i : Fin n, x ∈ openCone (equatorCenter n i : E4) (equatorAlpha n) then
    g h.choose x
  else 0

theorem equatorPiecewise_of_mem {n : ℕ} (hn : 2 ≤ n) (g : Fin n → E4 → E2)
    (i : Fin n) {x : E4} (hx : x ∈ openCone (equatorCenter n i : E4) (equatorAlpha n)) :
    equatorPiecewise g x = g i x := by
  classical
  have hex : ∃ j : Fin n, x ∈ openCone (equatorCenter n j : E4) (equatorAlpha n) := ⟨i, hx⟩
  rw [equatorPiecewise, dite_eq_left hex]
  have heq : hex.choose = i := by
    by_contra hne
    exact disjoint_left.mp (pairwise_disjoint_equatorCone hn hne) hex.choose_spec hx
  rw [heq]

theorem equatorPiecewise_of_notMem {n : ℕ} (g : Fin n → E4 → E2) {x : E4}
    (hx : ∀ i : Fin n, x ∉ openCone (equatorCenter n i : E4) (equatorAlpha n)) :
    equatorPiecewise g x = 0 := by
  classical
  rw [equatorPiecewise, dite_eq_right (by push Not; exact hx)]

/-- Disjoint union of `n ≥ 2` cap-compressed framed links in the equatorial cones of `S³`
(MWW l.1045–1076; F l.1294–1302). -/
def splitInputsMulti {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink) : FramedLink where
  cone := ⋃ i : Fin n, (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).cone
  f := equatorPiecewise fun i =>
    (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).f
  smul_mem_cone t ht y := by
    simp only [mem_iUnion]
    exact exists_congr fun i =>
      (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).smul_mem_cone t ht y
  f_smul t ht y := by
    by_cases h : ∃ i : Fin n, y ∈ openCone (equatorCenter n i : E4) (equatorAlpha n)
    · obtain ⟨i, hi⟩ := h
      have hti : t • y ∈ openCone (equatorCenter n i : E4) (equatorAlpha n) :=
        (smul_mem_openCone ht).mpr hi
      rw [equatorPiecewise_of_mem hn _ i hti, equatorPiecewise_of_mem hn _ i hi]
      exact (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).f_smul t ht y
    · push Not at h
      have ht' : ∀ i : Fin n, t • y ∉ openCone (equatorCenter n i : E4) (equatorAlpha n) :=
        fun i hi => h i ((smul_mem_openCone ht).mp hi)
      rw [equatorPiecewise_of_notMem _ ht', equatorPiecewise_of_notMem _ h]
  zero_notMem := by
    simp only [mem_iUnion, not_exists]
    exact fun i => (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).zero_notMem
  isClosed := by
    rw [iUnion_inter]
    exact isClosed_iUnion_of_finite fun i =>
      (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).isClosed
  f_eq_zero y hy := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    have hmin : min (equatorRadius n) 1 = equatorRadius n :=
      min_eq_left ((equatorRadius_le_half n).trans (by norm_num))
    have hcone : y ∈ openCone (equatorCenter n i : E4) (equatorAlpha n) := by
      simpa only [equatorAlpha, hmin] using
        compressLink_cone_subset_openCone (links i) (equatorCenter n i) (equatorRadius_pos hn) hi
    rw [equatorPiecewise_of_mem hn _ i hcone]
    exact (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).f_eq_zero y hi
  smooth := by
    rw [eventually_nhdsSet_iff_forall]
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    have hmin : min (equatorRadius n) 1 = equatorRadius n :=
      min_eq_left ((equatorRadius_le_half n).trans (by norm_num))
    have hcone : y ∈ openCone (equatorCenter n i : E4) (equatorAlpha n) := by
      simpa only [equatorAlpha, hmin] using
        compressLink_cone_subset_openCone (links i) (equatorCenter n i) (equatorRadius_pos hn) hi
    have hopen : openCone (equatorCenter n i : E4) (equatorAlpha n) ∈ 𝓝 y :=
      (isOpen_openCone _ _).mem_nhds hcone
    have hsm : ∀ᶠ z in 𝓝 y,
        ContDiffAt ℝ ∞ (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).f z :=
      eventually_nhdsSet_iff_forall.mp
        (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).smooth y hi
    filter_upwards [hopen, hsm] with z hz hsz
    exact hsz.congr_of_eventuallyEq
      (eventually_of_mem ((isOpen_openCone _ _).mem_nhds hz) fun w hw =>
        equatorPiecewise_of_mem hn _ i hw)
  zeros := by
    rw [eventually_nhdsSet_iff_forall]
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    have hmin : min (equatorRadius n) 1 = equatorRadius n :=
      min_eq_left ((equatorRadius_le_half n).trans (by norm_num))
    have hcone : y ∈ openCone (equatorCenter n i : E4) (equatorAlpha n) := by
      simpa only [equatorAlpha, hmin] using
        compressLink_cone_subset_openCone (links i) (equatorCenter n i) (equatorRadius_pos hn) hi
    have hopen : openCone (equatorCenter n i : E4) (equatorAlpha n) ∈ 𝓝 y :=
      (isOpen_openCone _ _).mem_nhds hcone
    have hze : ∀ᶠ z in 𝓝 y,
        (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).f z = 0 →
          z ∈ (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).cone :=
      eventually_nhdsSet_iff_forall.mp
        (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).zeros y hi
    filter_upwards [hopen, hze] with z hz hzz hfz
    rw [equatorPiecewise_of_mem hn _ i hz] at hfz
    exact mem_iUnion.mpr ⟨i, hzz hfz⟩
  submersion y hy := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    have hmin : min (equatorRadius n) 1 = equatorRadius n :=
      min_eq_left ((equatorRadius_le_half n).trans (by norm_num))
    have hcone : y ∈ openCone (equatorCenter n i : E4) (equatorAlpha n) := by
      simpa only [equatorAlpha, hmin] using
        compressLink_cone_subset_openCone (links i) (equatorCenter n i) (equatorRadius_pos hn) hi
    have heq : equatorPiecewise (fun j =>
        (compressLink (links j) (equatorCenter n j) (equatorRadius_pos hn)).f) =ᶠ[𝓝 y]
        (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).f :=
      eventually_of_mem ((isOpen_openCone _ _).mem_nhds hcone) fun w hw =>
        equatorPiecewise_of_mem hn _ i hw
    rw [heq.fderiv_eq]
    exact (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).submersion y hi

/-- Inner transition radius for the `n`-input split ball (`n ≥ 2`). -/
def splitTransitionRadius (n : ℕ) : ℝ :=
  min (1 / 4) ((1 - equatorAlpha n) / (2 * (1 + equatorAlpha n)) * shiftDist)

theorem splitTransitionRadius_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < splitTransitionRadius n := by
  unfold splitTransitionRadius
  have h1 : 0 < 1 - equatorAlpha n := sub_pos.mpr (equatorAlpha_lt_one hn)
  have h2 : 0 < 2 * (1 + equatorAlpha n) := by linarith [equatorAlpha_pos n]
  exact lt_min (by norm_num) (mul_pos (div_pos h1 h2) shiftDist_pos)

theorem splitTransitionRadius_le_quarter (n : ℕ) :
    splitTransitionRadius n ≤ 1 / 4 :=
  min_le_left _ _

theorem splitTransitionRadius_lt_cone_bound {n : ℕ} (hn : 2 ≤ n) :
    splitTransitionRadius n < (1 - equatorAlpha n) / (1 + equatorAlpha n) * shiftDist := by
  have hle : splitTransitionRadius n ≤
      (1 - equatorAlpha n) / (2 * (1 + equatorAlpha n)) * shiftDist := min_le_right _ _
  have hden : 0 < 1 + equatorAlpha n := by linarith [equatorAlpha_pos n]
  have hpos : 0 < (1 - equatorAlpha n) / (1 + equatorAlpha n) * shiftDist :=
    mul_pos (div_pos (sub_pos.mpr (equatorAlpha_lt_one hn)) hden) shiftDist_pos
  have hhalf : (1 - equatorAlpha n) / (2 * (1 + equatorAlpha n)) * shiftDist =
      ((1 - equatorAlpha n) / (1 + equatorAlpha n) * shiftDist) / 2 := by
    field_simp [hden.ne']
  linarith

/-- Sector diffeomorphism placing the radial filling of `links i` into the `i`-th cone. -/
def splitSectorDiffeo {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink) (i : Fin n) :
    E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4 :=
  (radialCompressDiffeo (chooseCompressionParams (links i) (equatorCenter n i)
      (equatorRadius_pos hn)).pole (equatorCenter n i)
      (chooseCompressionParams (links i) (equatorCenter n i) (equatorRadius_pos hn)).lam
      (r₁ := splitTransitionRadius n / 2) (r₂ := splitTransitionRadius n)
      (half_pos (splitTransitionRadius_pos hn))
      (half_lt_self (splitTransitionRadius_pos hn))).trans
    (sectorShiftDiffeo (equatorCenter n i))

theorem isOrientationPreservingAt_splitSectorDiffeo {n : ℕ} (hn : 2 ≤ n)
    (links : Fin n → FramedLink) (i : Fin n) (x : E4) :
    Manifold.Orientation.IsOrientationPreservingAt stdOrientation stdOrientation
      (splitSectorDiffeo hn links i) x :=
  (isOrientationPreservingAt_sectorShiftDiffeo (equatorCenter n i) _).comp
    (isOrientationPreservingAt_radialCompressDiffeo _ _ _ _ _ x)

theorem splitSectorDiffeo_symm_of_ge {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink)
    (i : Fin n) {x : E4} (hx : 7 / 8 ≤ ‖x‖) :
    (splitSectorDiffeo hn links i).symm x =
      capCompressInv
        (chooseCompressionParams (links i) (equatorCenter n i) (equatorRadius_pos hn)).pole
        (equatorCenter n i)
        (chooseCompressionParams (links i) (equatorCenter n i) (equatorRadius_pos hn)).lam x := by
  let c := equatorCenter n i
  let P := chooseCompressionParams (links i) c (equatorRadius_pos hn)
  let δ := splitTransitionRadius n
  have hδ : 0 < δ := splitTransitionRadius_pos hn
  change (radialCompressDiffeo P.pole c P.lam (half_pos hδ) (half_lt_self hδ)).symm
      ((sectorShiftDiffeo c).symm x) = capCompressInv P.pole c P.lam x
  rw [sectorShiftDiffeo_symm_of_ge c hx]
  exact radialCompressDiffeo_symm_of_ge P.pole c P.lam_pos (half_pos hδ) (half_lt_self hδ)
    ((splitTransitionRadius_le_quarter n).trans (by linarith))

theorem splitSectorDiffeo_isMapOf {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink) (i : Fin n) :
    (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).toSurfaceData.IsMapOf
      (splitSectorDiffeo hn links i).toEquiv (links i).toSurfaceData := by
  let c := equatorCenter n i
  let P := chooseCompressionParams (links i) c (equatorRadius_pos hn)
  filter_upwards [(isCompact_closedBall (0 : E4) (7 / 8)).compl_mem_cocompact] with x hx
  have hge : (7 / 8 : ℝ) ≤ ‖x‖ := by
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  have hsymm := splitSectorDiffeo_symm_of_ge hn links i hge
  refine ⟨by change (links i).f (capCompressInv P.pole c P.lam x) =
               (links i).f ((splitSectorDiffeo hn links i).symm x)
             rw [hsymm], ?_⟩
  change x ∈ capCompressMap P.pole c P.lam '' (links i).cone ↔
    (splitSectorDiffeo hn links i).symm x ∈ (links i).cone
  rw [hsymm]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [capCompressInv_capCompressMap P.pole c P.lam_pos]
  · intro hxL
    exact ⟨capCompressInv P.pole c P.lam x, hxL,
      capCompressMap_capCompressInv P.pole c P.lam_pos x⟩

/-- One sector piece of the `n`-input split ball (`n ≥ 2`): the radial filling of `links i`
pushed forward into the `i`-th equatorial open cone. -/
def splitSectorPiece {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink) (i : Fin n) :
    BallFilling (fun _ => Option (Fin n))
      (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)) :=
  (Filling.radial (links i) (splitTransitionRadius n / 4)
    (div_pos (splitTransitionRadius_pos hn) (by norm_num)) (some i)).map
    (splitSectorDiffeo hn links i)
    (isOrientationPreservingAt_splitSectorDiffeo hn links i)
    (splitSectorDiffeo_isMapOf hn links i)

/-- The sole input index of `splitSectorPiece hn links i`. -/
def splitSectorIdx {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink) (i : Fin n) :
    Fin (splitSectorPiece hn links i).n :=
  ⟨0, zero_lt_one⟩

theorem splitSectorPiece_ball_subset {n : ℕ} (hn : 2 ≤ n)
    (links : Fin n → FramedLink) (i : Fin n) :
    (splitSectorPiece hn links i).chart (splitSectorIdx hn links i) '' closedBall (0 : E4) 1 ⊆
      openCone (equatorCenter n i : E4) (equatorAlpha n) ∩ ball (0 : E4) 1 := by
  let c := equatorCenter n i
  let δ := splitTransitionRadius n
  have hδ : 0 < δ := splitTransitionRadius_pos hn
  have hδq : δ ≤ 1 / 4 := splitTransitionRadius_le_quarter n
  rintro _ ⟨y, hy, rfl⟩
  have hy1 : ‖y‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hy
  have hny : ‖(δ / 4 : ℝ) • y‖ ≤ δ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ δ / 4)]
    nlinarith
  have hval : (splitSectorPiece hn links i).chart (splitSectorIdx hn links i) y =
      (δ / 4 : ℝ) • y + shiftDist • (c : E4) := by
    change sectorShiftDiffeo c (radialCompressDiffeo _ c _ (half_pos hδ) (half_lt_self hδ)
      ((δ / 4 : ℝ) • y)) = _
    rw [radialCompressDiffeo_of_le _ c _ (half_pos hδ) (half_lt_self hδ) hny,
      sectorShiftDiffeo_of_le c (by linarith)]
  rw [hval]
  refine ⟨?_, ?_⟩
  · refine add_smul_mem_openCone_of_norm_lt (norm_eq_of_mem_sphere c)
      (equatorAlpha_pos n) (equatorAlpha_lt_one hn) shiftDist_pos ?_
    exact lt_of_le_of_lt (by linarith) (splitTransitionRadius_lt_cone_bound hn)
  · rw [mem_ball_zero_iff]
    calc ‖(δ / 4 : ℝ) • y + shiftDist • (c : E4)‖
        ≤ ‖(δ / 4 : ℝ) • y‖ + ‖shiftDist • (c : E4)‖ := norm_add_le _ _
      _ = ‖(δ / 4 : ℝ) • y‖ + shiftDist := by
          rw [norm_smul shiftDist (c : E4), Real.norm_of_nonneg shiftDist_pos.le,
            norm_eq_of_mem_sphere c, mul_one]
      _ < 1 := by linarith [shiftDist_le_eighth]

theorem splitSectorPiece_surface_subset {n : ℕ} (hn : 2 ≤ n)
    (links : Fin n → FramedLink) (i : Fin n) :
    (splitSectorPiece hn links i).surface.carrier ⊆
      openCone (equatorCenter n i : E4) (equatorAlpha n) := by
  let c := equatorCenter n i
  let hε := equatorRadius_pos hn
  let P := chooseCompressionParams (links i) c hε
  let δ := splitTransitionRadius n
  have hδ : 0 < δ := splitTransitionRadius_pos hn
  have hδq : δ ≤ 1 / 4 := splitTransitionRadius_le_quarter n
  rintro _ ⟨y, ⟨hyL, -⟩, rfl⟩
  let z := radialCompressDiffeo P.pole c P.lam (r₁ := δ / 2) (r₂ := δ)
    (half_pos hδ) (half_lt_self hδ) y
  have hnz : ‖z‖ = ‖y‖ := norm_radialCompressDiffeo P.pole c P.lam _ _ y
  change sectorShiftDiffeo c z ∈ openCone (c : E4) (equatorAlpha n)
  rcases le_total ‖y‖ δ with hle | hge
  · have hz_le : ‖z‖ ≤ δ := hnz.symm ▸ hle
    rw [sectorShiftDiffeo_of_le c (hz_le.trans hδq)]
    exact add_smul_mem_openCone_of_norm_lt (norm_eq_of_mem_sphere c)
      (equatorAlpha_pos n) (equatorAlpha_lt_one hn) shiftDist_pos
      (hz_le.trans_lt (splitTransitionRadius_lt_cone_bound hn))
  · have hz_eq : z = capCompressMap P.pole c P.lam y :=
      radialCompressDiffeo_of_ge P.pole c P.lam_pos _ _ hge
    have hz_cone : z ∈ openCone (c : E4) (equatorAlpha n) := by
      have hmin : min (equatorRadius n) 1 = equatorRadius n :=
        min_eq_left ((equatorRadius_le_half n).trans (by norm_num))
      have hmem := P.cone_subset ⟨y, hyL, hz_eq.symm⟩
      simpa only [equatorAlpha, hmin] using hmem
    rw [sectorShiftDiffeo_apply]
    exact add_smul_mem_openCone (norm_eq_of_mem_sphere c) (equatorAlpha_pos n).le
      (equatorAlpha_lt_one hn).le hz_cone (mul_nonneg (radialCutoff_nonneg _) shiftDist_pos.le)

theorem splitSectorPiece_end_ge {n : ℕ} (hn : 2 ≤ n)
    (links : Fin n → FramedLink) (i : Fin n) {x : E4} (hx : 7 / 8 ≤ ‖x‖) :
    (splitSectorPiece hn links i).surface.f x =
      (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).f x ∧
    (x ∈ (splitSectorPiece hn links i).surface.carrier ↔
      x ∈ (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).cone) := by
  let c := equatorCenter n i
  let P := chooseCompressionParams (links i) c (equatorRadius_pos hn)
  let δ := splitTransitionRadius n
  have hδq : δ ≤ 1 / 4 := splitTransitionRadius_le_quarter n
  have hsymm := splitSectorDiffeo_symm_of_ge hn links i hx
  have hnorm : (splitSectorDiffeo hn links i).symm x ∈ {y : E4 | δ / 4 ≤ ‖y‖} := by
    change δ / 4 ≤ ‖(splitSectorDiffeo hn links i).symm x‖
    rw [hsymm, norm_capCompressInv P.pole c P.lam_pos]
    linarith
  refine ⟨?_, ?_⟩
  · change (links i).f ((splitSectorDiffeo hn links i).symm x) =
      (links i).f (capCompressInv P.pole c P.lam x)
    rw [hsymm]
  · rw [splitSectorPiece, Filling.map_surface, SurfaceData.mem_map_carrier]
    change (splitSectorDiffeo hn links i).symm x ∈ (links i).cone ∩ {y | δ / 4 ≤ ‖y‖} ↔
      x ∈ capCompressMap P.pole c P.lam '' (links i).cone
    rw [mem_inter_iff, and_iff_left hnorm, hsymm]
    constructor
    · intro hxL
      exact ⟨capCompressInv P.pole c P.lam x, hxL,
        capCompressMap_capCompressInv P.pole c P.lam_pos x⟩
    · rintro ⟨z, hz, rfl⟩
      rwa [capCompressInv_capCompressMap P.pole c P.lam_pos]

/-- Normalized `n`-input split ball filling for `n ≥ 2` (MWW l.1045–1076; F l.1294–1302). -/
def splitInnerMulti {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink) :
    BallFilling (fun _ => Option (Fin n)) (splitInputsMulti hn links) where
  n := n
  chart i := (splitSectorPiece hn links i).chart (splitSectorIdx hn links i)
  link := links
  label i := some i
  surface := ⟨⋃ i : Fin n, (splitSectorPiece hn links i).surface.carrier,
    equatorPiecewise fun i => (splitSectorPiece hn links i).surface.f⟩
  isBallChart i := (splitSectorPiece hn links i).isBallChart (splitSectorIdx hn links i)
  disjoint i j hij :=
    (pairwise_disjoint_equatorCone hn hij).mono
      ((splitSectorPiece_ball_subset hn links i).trans inter_subset_left)
      ((splitSectorPiece_ball_subset hn links j).trans inter_subset_left)
  isFramedSurface := {
    isClosed := isClosed_iUnion_of_finite fun i =>
      (splitSectorPiece hn links i).isFramedSurface.isClosed
    disjoint := by
      rw [disjoint_left]
      intro x hxS hxB
      obtain ⟨i, hiS⟩ := mem_iUnion.mp hxS
      obtain ⟨j, hjB⟩ := mem_iUnion.mp hxB
      by_cases hij : i = j
      · subst hij
        exact disjoint_left.mp (splitSectorPiece hn links i).isFramedSurface.disjoint hiS
          (mem_iUnion.mpr ⟨splitSectorIdx hn links i, hjB⟩)
      · exact disjoint_left.mp (pairwise_disjoint_equatorCone hn hij)
          (splitSectorPiece_surface_subset hn links i hiS)
          (((splitSectorPiece_ball_subset hn links j).trans inter_subset_left)
            (image_mono ball_subset_closedBall hjB))
    f_eq_zero x hx := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      change equatorPiecewise (fun j => (splitSectorPiece hn links j).surface.f) x = 0
      rw [equatorPiecewise_of_mem hn _ i (splitSectorPiece_surface_subset hn links i hi)]
      exact (splitSectorPiece hn links i).isFramedSurface.f_eq_zero x hi
    smooth := by
      rw [eventually_nhdsSet_iff_forall]
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hopen : openCone (equatorCenter n i : E4) (equatorAlpha n) ∈ 𝓝 x :=
        (isOpen_openCone _ _).mem_nhds (splitSectorPiece_surface_subset hn links i hi)
      have hsm : ∀ᶠ z in 𝓝 x,
          ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ (splitSectorPiece hn links i).surface.f z :=
        eventually_nhdsSet_iff_forall.mp (splitSectorPiece hn links i).isFramedSurface.smooth x hi
      filter_upwards [hopen, hsm] with z hz hsz
      exact hsz.congr_of_eventuallyEq
        (eventually_of_mem ((isOpen_openCone _ _).mem_nhds hz) fun w hw =>
          equatorPiecewise_of_mem hn _ i hw)
    zeros := by
      rw [eventually_nhdsSet_iff_forall]
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hopen : openCone (equatorCenter n i : E4) (equatorAlpha n) ∈ 𝓝 x :=
        (isOpen_openCone _ _).mem_nhds (splitSectorPiece_surface_subset hn links i hi)
      have hze : ∀ᶠ z in 𝓝 x, (splitSectorPiece hn links i).surface.f z = 0 →
          z ∈ (splitSectorPiece hn links i).surface.carrier ∨
            z ∈ ⋃ k : Fin (splitSectorPiece hn links i).n,
              (splitSectorPiece hn links i).chart k '' ball 0 1 :=
        eventually_nhdsSet_iff_forall.mp (splitSectorPiece hn links i).isFramedSurface.zeros x hi
      filter_upwards [hopen, hze] with z hz hzz hfz
      rw [equatorPiecewise_of_mem hn _ i hz] at hfz
      rcases hzz hfz with hS | hH
      · exact Or.inl (mem_iUnion.mpr ⟨i, hS⟩)
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hH
        have hlt : k.val < 1 := k.isLt
        have hk0 : k = splitSectorIdx hn links i := Fin.ext (by change k.val = 0; omega)
        exact Or.inr (mem_iUnion.mpr ⟨i, hk0 ▸ hk⟩)
    submersion x hx := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have heq : equatorPiecewise (fun j => (splitSectorPiece hn links j).surface.f) =ᶠ[𝓝 x]
          (splitSectorPiece hn links i).surface.f :=
        eventually_of_mem
          ((isOpen_openCone _ _).mem_nhds (splitSectorPiece_surface_subset hn links i hi))
          fun w hw => equatorPiecewise_of_mem hn _ i hw
      rw [heq.mfderiv_eq]
      exact (splitSectorPiece hn links i).isFramedSurface.submersion x hi }
  collar i := by
    obtain ⟨U, hUo, hBU, -, hloc⟩ :=
      (splitSectorPiece hn links i).isBallChart (splitSectorIdx hn links i)
    have hcontU :
        ContinuousOn ((splitSectorPiece hn links i).chart (splitSectorIdx hn links i)) U :=
      fun y hy => ((hloc y hy).1.contMDiffAt.continuousAt).continuousWithinAt
    have hopen : IsOpen (U ∩ (splitSectorPiece hn links i).chart (splitSectorIdx hn links i) ⁻¹'
        openCone (equatorCenter n i : E4) (equatorAlpha n)) :=
      hcontU.isOpen_inter_preimage hUo (isOpen_openCone _ _)
    have hsub : sphere (0 : E4) 1 ⊆
        U ∩ (splitSectorPiece hn links i).chart (splitSectorIdx hn links i) ⁻¹'
          openCone (equatorCenter n i : E4) (equatorAlpha n) := fun y hy =>
      ⟨hBU (sphere_subset_closedBall hy),
        ((splitSectorPiece_ball_subset hn links i).trans inter_subset_left)
          ⟨y, sphere_subset_closedBall hy, rfl⟩⟩
    filter_upwards [(splitSectorPiece hn links i).collar (splitSectorIdx hn links i),
      hopen.mem_nhdsSet.mpr hsub] with y hy hcy
    refine ⟨(equatorPiecewise_of_mem hn _ i hcy.2).trans hy.1, fun h1 => ?_⟩
    change (splitSectorPiece hn links i).chart (splitSectorIdx hn links i) y ∈
        ⋃ j : Fin n, (splitSectorPiece hn links j).surface.carrier ↔ y ∈ (links i).cone
    rw [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      have hji : j = i := by
        by_contra hne
        exact disjoint_left.mp (pairwise_disjoint_equatorCone hn hne)
          (splitSectorPiece_surface_subset hn links j hj) hcy.2
      exact (hy.2 h1).mp (hji ▸ hj)
    · intro hyL
      exact ⟨i, (hy.2 h1).mpr hyL⟩
  end_eq := by
    filter_upwards [(isCompact_closedBall (0 : E4) (7 / 8)).compl_mem_cocompact] with x hx
    have hge : (7 / 8 : ℝ) ≤ ‖x‖ := by
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le
    constructor
    · by_cases h : ∃ i : Fin n, x ∈ openCone (equatorCenter n i : E4) (equatorAlpha n)
      · obtain ⟨i, hi⟩ := h
        change equatorPiecewise (fun j => (splitSectorPiece hn links j).surface.f) x =
          equatorPiecewise (fun j =>
            (compressLink (links j) (equatorCenter n j) (equatorRadius_pos hn)).f) x
        rw [equatorPiecewise_of_mem hn _ i hi, equatorPiecewise_of_mem hn _ i hi]
        exact (splitSectorPiece_end_ge hn links i hge).1
      · push Not at h
        change equatorPiecewise (fun j => (splitSectorPiece hn links j).surface.f) x =
          equatorPiecewise (fun j =>
            (compressLink (links j) (equatorCenter n j) (equatorRadius_pos hn)).f) x
        rw [equatorPiecewise_of_notMem _ h, equatorPiecewise_of_notMem _ h]
    · simp only [mem_iUnion, FramedLink.toSurfaceData, splitInputsMulti]
      exact exists_congr fun i => (splitSectorPiece_end_ge hn links i hge).2

theorem splitInnerMulti_isInUnitBall {n : ℕ} (hn : 2 ≤ n) (links : Fin n → FramedLink) :
    (splitInnerMulti hn links).IsInUnitBall := by
  refine ⟨fun i => (splitSectorPiece_ball_subset hn links i).trans inter_subset_right,
    7 / 8, by norm_num, fun x hx => ?_⟩
  constructor
  · by_cases h : ∃ i : Fin n, x ∈ openCone (equatorCenter n i : E4) (equatorAlpha n)
    · obtain ⟨i, hi⟩ := h
      change equatorPiecewise (fun j => (splitSectorPiece hn links j).surface.f) x =
        equatorPiecewise (fun j =>
          (compressLink (links j) (equatorCenter n j) (equatorRadius_pos hn)).f) x
      rw [equatorPiecewise_of_mem hn _ i hi, equatorPiecewise_of_mem hn _ i hi]
      exact (splitSectorPiece_end_ge hn links i hx).1
    · push Not at h
      change equatorPiecewise (fun j => (splitSectorPiece hn links j).surface.f) x =
        equatorPiecewise (fun j =>
          (compressLink (links j) (equatorCenter n j) (equatorRadius_pos hn)).f) x
      rw [equatorPiecewise_of_notMem _ h, equatorPiecewise_of_notMem _ h]
  · change x ∈ ⋃ i : Fin n, (splitSectorPiece hn links i).surface.carrier ↔
      x ∈ ⋃ i : Fin n, (compressLink (links i) (equatorCenter n i) (equatorRadius_pos hn)).cone
    simp only [mem_iUnion]
    exact exists_congr fun i => (splitSectorPiece_end_ge hn links i hx).2

/-! ### Unified `n`-input split link and normalized split ball for all `n : ℕ` -/

/-- The geometric split union of `n` framed links in `S³` for every `n : ℕ`.
Matches `nullaryInputs` at `n = 0` and `links 0` at `n = 1` definitionally
(MWW l.1045–1076; F l.1294–1302). -/
def splitInputs : ∀ {n : ℕ}, (Fin n → FramedLink) → FramedLink
  | 0, _ => FramedLink.empty
  | 1, links => links 0
  | n + 2, links => splitInputsMulti (by omega : 2 ≤ n + 2) links

@[simp] theorem splitInputs_zero (links : Fin 0 → FramedLink) :
    splitInputs links = FramedLink.empty := rfl

@[simp] theorem splitInputs_one (links : Fin 1 → FramedLink) :
    splitInputs links = links 0 := rfl

theorem splitInputs_elim0 : splitInputs (n := 0) Fin.elim0 = FramedLink.empty := rfl

/-- The normalized `n`-input split ball filling for every `n : ℕ`, with each input ball
tagged by its original index. Matches `nullaryInner` at `n = 0` and `oneInputInner` at `n = 1`
definitionally (MWW l.1045–1076; F l.1294–1302). -/
def splitInner : ∀ {n : ℕ} (links : Fin n → FramedLink),
    BallFilling (fun _ => Option (Fin n)) (splitInputs links)
  | 0, links => nullaryInner links
  | 1, links => oneInputInner links
  | n + 2, links => splitInnerMulti (by omega : 2 ≤ n + 2) links

@[simp] theorem splitInner_zero (links : Fin 0 → FramedLink) :
    splitInner links = nullaryInner links := rfl

@[simp] theorem splitInner_one (links : Fin 1 → FramedLink) :
    splitInner links = oneInputInner links := rfl

theorem splitInner_n : ∀ {n : ℕ} (links : Fin n → FramedLink), (splitInner links).n = n
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, _ => rfl

/-- The ordered identification of the input balls of `splitInner links` with `Fin n`
(F l.203–207, 1294–1302). -/
def splitOrder : ∀ {n : ℕ} (links : Fin n → FramedLink), Fin (splitInner links).n ≃ Fin n
  | 0, links => nullaryOrder links
  | 1, links => oneInputOrder links
  | _ + 2, _ => Equiv.refl _

/-- For every `n : ℕ`, the `n`-input split ball lies strictly inside the unit four-ball
(MWW l.1045–1048; F l.1294–1302). -/
theorem splitInner_unitBall : ∀ {n : ℕ} (links : Fin n → FramedLink),
    (splitInner links).IsInUnitBall
  | 0, links => nullaryInner_unitBall links
  | 1, links => oneInputInner_unitBall links
  | n + 2, links => splitInnerMulti_isInUnitBall (by omega : 2 ≤ n + 2) links

/-- Every input ball of `splitInner links` carries the tag `some (splitOrder links i)`
(F l.203–207, 1294–1302). -/
theorem splitInner_label : ∀ {n : ℕ} (links : Fin n → FramedLink) (i : Fin (splitInner links).n),
    (splitInner links).label i = some (splitOrder links i)
  | 0, _, i => i.elim0
  | 1, links, i => oneInputInner_label links i
  | _ + 2, _, _ => rfl

/-- Every input ball of `splitInner links` cuts out the original link `links (splitOrder links i)`
(MWW l.1045–1076; F l.1294–1302). -/
theorem splitInner_link : ∀ {n : ℕ} (links : Fin n → FramedLink) (i : Fin (splitInner links).n),
    (splitInner links).link i = links (splitOrder links i)
  | 0, _, i => i.elim0
  | 1, links, i => oneInputInner_link links i
  | _ + 2, _, _ => rfl

end ExoticS4.ClosedDiskMovies
