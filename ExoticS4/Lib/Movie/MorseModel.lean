/-
Explicit framed Morse clip cores and recuts (F l.582–598, 698–713).
-/
module

public import ExoticS4.Lib.Movie.SlabRealization
public import ExoticS4.Lib.Movie.SurfacePasting
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-! Explicit height and ordered normal coordinates for the elementary Morse graphs. -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MorseModel

open Set
open scoped ContDiff Manifold

/-- The three quadratic height models for an ascending elementary event. -/
inductive Kind
  | birth
  | saddle
  | death

/-- The surface variables carry their standard ordered orientation. -/
abbrev Domain := ℝ × ℝ

/-- The two surface coordinates and the remaining spatial coordinate. -/
abbrev Spatial := Domain × ℝ

/-- The fixed reading coordinates, with height preceding the spatial coordinates. -/
abbrev Ambient := SlabSpace Spatial

/-- Use the product form of the saddle, with fixed axes for its four ports. -/
def height : Kind → Domain → ℝ
  | .birth, (x, y) => x ^ 2 + y ^ 2
  | .saddle, (x, y) => x * y
  | .death, (x, y) => -(x ^ 2 + y ^ 2)

/-- The planar gradient of the quadratic height. -/
def heightGradient : Kind → Domain → Domain
  | .birth, (x, y) => (2 * x, 2 * y)
  | .saddle, (x, y) => (y, x)
  | .death, (x, y) => (-2 * x, -2 * y)

/-- The orientation of a regular slice is chosen after the increasing-height
direction in the oriented surface. -/
def sliceTangent (kind : Kind) (p : Domain) : Domain :=
  (-(heightGradient kind p).2, (heightGradient kind p).1)

/-- The tangent is killed by the planar height covector. -/
theorem heightGradient_dot_sliceTangent (kind : Kind) (p : Domain) :
    (heightGradient kind p).1 * (sliceTangent kind p).1 +
      (heightGradient kind p).2 * (sliceTangent kind p).2 = 0 := by
  simp [sliceTangent, mul_comm]

/-- The ordered increasing-height and slice directions have positive
determinant at every regular point. -/
theorem sliceOrientation (kind : Kind) (p : Domain)
    (h : heightGradient kind p ≠ 0) :
    0 < (heightGradient kind p).1 * (sliceTangent kind p).2 -
      (heightGradient kind p).2 * (sliceTangent kind p).1 := by
  have hp : 0 < (heightGradient kind p).1 ^ 2 + (heightGradient kind p).2 ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) fun heq =>
      let hz := sq_add_sq_eq_zero.mp heq.symm
      h (Prod.ext hz.1 hz.2)
  simpa [sliceTangent, pow_two] using hp

/-- The graph heights are smooth on the entire continuation. -/
theorem smooth_height (kind : Kind) : ContDiff ℝ ∞ (height kind) :=
  match kind with
  | .birth => (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  | .saddle => contDiff_fst.mul contDiff_snd
  | .death => ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).neg

/-- The two ordered defining coordinates in ambient coordinates `(s, x, y, z)`. -/
def normal (kind : Kind) (p : Ambient) : E2 :=
  WithLp.toLp 2 ![p.1 - height kind p.2.1, p.2.2]

/-- Graph embedding of the whole continuation used in this clip. -/
def graph (kind : Kind) (p : Domain) : Ambient := (height kind p, p, 0)

/-- The graph thickens by adding the first normal to height and the second
normal in the remaining spatial direction. The inverse reads both normals
exactly, even off the graph. -/
def tube (kind : Kind) : (Domain × (ℝ × ℝ)) ≃ₘ[ℝ] Ambient where
  toEquiv :=
    { toFun := fun p => (p.2.1 + height kind p.1, p.1, p.2.2)
      invFun := fun p => (p.2.1, p.1 - height kind p.2.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  contMDiff_toFun := contMDiff_iff_contDiff.mpr
    (((contDiff_fst.comp contDiff_snd).add ((smooth_height kind).comp contDiff_fst)).prodMk
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  contMDiff_invFun := contMDiff_iff_contDiff.mpr
    ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_fst.sub ((smooth_height kind).comp (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd)))

/-- The two tube coordinates are the entire original defining map. -/
@[simp] theorem normal_tube (kind : Kind) (p : Domain × (ℝ × ℝ)) :
    normal kind (tube kind p) = WithLp.toLp 2 ![p.2.1, p.2.2] := by
  change WithLp.toLp 2 ![p.2.1 + height kind p.1 - height kind p.1, p.2.2] = _
  simp

/-- Closed height band cut from the same model in a chosen spatial window.
For the saddle a square in the graph variables has four side ports. -/
def trace (kind : Kind) (window : Set Domain) (a b : ℝ) : SurfaceData Ambient :=
  ⟨{p | p.1 ∈ Icc a b ∧ p.2.1 ∈ window ∧ normal kind p = 0}, normal kind⟩

/-- Cutting twice in the same core gives the full source-trace seam germs
required by relative pasting (F l.596–598, 698–713). -/
theorem pastes_trace (kind : Kind) (window : Set Domain) {a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) :
    SurfaceData.Pastes (trace kind window a b) (trace kind window a m)
      (trace kind window m b) where
  carrier := by
    grind [trace]
  left_defining := Filter.EventuallyEq.rfl
  right_defining := Filter.EventuallyEq.rfl

/-- The full defining map vanishes on the actual model graph. -/
@[simp] theorem normal_graph (kind : Kind) (p : Domain) : normal kind (graph kind p) = 0 := by
  simp [normal, graph]

/-- There are no extra zeros off the continued graph. -/
theorem normal_eq_zero_iff (kind : Kind) (p : Ambient) :
    normal kind p = 0 ↔ p.1 = height kind p.2.1 ∧ p.2.2 = 0 := by
  simp [normal, ← WithLp.toLp_zero, sub_eq_zero]

/-- The concrete trace carrier is exactly the chosen band on the graph. -/
theorem carrier_trace (kind : Kind) (window : Set Domain) (a b : ℝ) :
    (trace kind window a b).carrier =
      graph kind '' (window ∩ height kind ⁻¹' Icc a b) := by
  ext p
  constructor
  · rintro ⟨hs, hw, hz⟩
    obtain ⟨hh, hv⟩ := (normal_eq_zero_iff kind p).mp hz
    exact ⟨p.2.1, ⟨hw, show height kind p.2.1 ∈ Icc a b from hh ▸ hs⟩,
      Prod.ext hh.symm (Prod.ext rfl hv.symm)⟩
  · rintro ⟨q, ⟨hq, ht⟩, rfl⟩
    exact ⟨ht, hq, normal_graph kind q⟩

/-- The saddle chart keeping the `x` coordinate, valid off the plane `x = 0`.
Its inputs are height, the free spatial coordinate, and the two ordered normals. -/
def saddleFromX (s x n z : ℝ) : Ambient := (s, (x, (s - n) / x), z)

/-- The complementary saddle chart keeping `y`. -/
def saddleFromY (s y n z : ℝ) : Ambient := (s, ((s - n) / y, y), z)

/-- The (x)-port formula is smooth on its open coordinate domain, with
height and both normal coordinates allowed to vary. -/
theorem smooth_saddleFromX :
    ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      saddleFromX p.1.1 p.1.2 p.2.1 p.2.2) {p | p.1.2 ≠ 0} := by
  unfold saddleFromX
  fun_prop (disch := exact fun _ h => h)

/-- The (y)-port chart has the complementary open coordinate domain. -/
theorem smooth_saddleFromY :
    ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      saddleFromY p.1.1 p.1.2 p.2.1 p.2.2) {p | p.1.2 ≠ 0} := by
  unfold saddleFromY
  fun_prop (disch := exact fun _ h => h)

@[simp] theorem normal_saddleFromX (s x n z : ℝ) (hx : x ≠ 0) :
    normal .saddle (saddleFromX s x n z) = WithLp.toLp 2 ![n, z] := by
  simp [normal, saddleFromX, height, mul_div_cancel₀ _ hx]

@[simp] theorem normal_saddleFromY (s y n z : ℝ) (hy : y ≠ 0) :
    normal .saddle (saddleFromY s y n z) = WithLp.toLp 2 ![n, z] := by
  simp [normal, saddleFromY, height, div_mul_cancel₀ _ hy]

/-- Keeping the (x)-coordinate and the complete defining map recovers the
original point at every height, including either padded cut end. -/
theorem saddleFromX_normal (p : Ambient) (hx : p.2.1.1 ≠ 0) :
    saddleFromX p.1 p.2.1.1 (normal .saddle p 0) (normal .saddle p 1) = p := by
  simp [saddleFromX, normal, height, mul_div_cancel_left₀, hx]

/-- The analogous inverse formula near the two (y)-ports. -/
theorem saddleFromY_normal (p : Ambient) (hy : p.2.1.2 ≠ 0) :
    saddleFromY p.1 p.2.1.2 (normal .saddle p 0) (normal .saddle p 1) = p := by
  simp [saddleFromY, normal, height, hy]

/-- A common round end chart for the models with nonempty round slices.
Its spatial direction is kept fixed while the radius depends on the height
and the first defining coordinate. -/
def roundFrom (birth : Bool) (s n z : ℝ) (u : Domain) : Ambient :=
  let radius := Real.sqrt (if birth then s - n else n - s)
  (s, (u.1 * radius, u.2 * radius), z)

/-- The full round collar formula is smooth throughout its positive-radius
domain, including normal offsets. -/
theorem smooth_roundFrom (birth : Bool) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × Domain =>
      roundFrom birth p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 0 < if birth then p.1 - p.2.1 else p.2.1 - p.1} := by
  cases birth <;> simp only [roundFrom, Bool.false_eq_true, ite_false, ite_true] <;>
    fun_prop (disch := exact fun _ h => ne_of_gt h)

/-- The round chart is exact for every normal offset in its height window.
The positive-radius domain gives the padded regular end charts. -/
theorem normal_roundFrom (birth : Bool) (s n z : ℝ) (u : Domain)
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (hr : 0 ≤ if birth then s - n else n - s) :
    normal (if birth then .birth else .death) (roundFrom birth s n z u) =
      WithLp.toLp 2 ![n, z] := by
  cases birth <;>
    simp_all [normal, height, roundFrom, mul_pow, ← add_mul, Real.sq_sqrt, sub_sub_cancel]

/-- A birth with identical sheet and first normal differential and a
different critical-value germ on the nearby normal fibers. -/
def curvedBirthNormal (p : Ambient) : E2 :=
  WithLp.toLp 2 ![p.1 - height .birth p.2.1 - p.2.2 ^ 2, p.2.2]

/-- The standard birth point with height zero and nonzero second normal
coordinate has no matching point in the other birth at that height. -/
theorem curvedBirthNormal_obstruction (x y z : ℝ) (hz : z ≠ 0) :
    curvedBirthNormal (0, (x, y), z) ≠ normal .birth (0, (0, 0), z) := by
  intro heq
  have h := congrArg (fun v : E2 => v 0) heq
  simp [normal, curvedBirthNormal, height] at h
  nlinarith [sq_nonneg x, sq_nonneg y, sq_pos_of_ne_zero hz]

end ExoticS4.Movie.MorseModel
