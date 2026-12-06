module

public import ExoticS4.Lib.Movie.FlagRotation
import Mathlib.Topology.Order.IntermediateValue

/-!
# A protected cylindrical collar constrains the height axis

F l.589–601. The round cylinder through the origin has ordered normal equation
`((r+x₀)²+x₁²-r², x₃)`. It admits either sign of the original height axis.
Even one protected product germ forces that axis to lie on the original line.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagCylinder

open Set Metric Filter
open scoped Manifold Topology

/-- The movie-height unit vector in the parametrized ball (F l.596–598). -/
def heightAxis : E4 := EuclideanSpace.single 2 1

/-- A framed surface model on the reading coordinates. For r > 0 its
normal equation is a submersion along the whole cylinder (F l.589–598). -/
def cylinder (r : ℝ) : SurfaceData E4 where
  carrier := {x | (r + x 0) ^ 2 + (x 1) ^ 2 = r ^ 2 ∧ x 3 = 0}
  f x := WithLp.toLp 2 ![(r + x 0) ^ 2 + (x 1) ^ 2 - r ^ 2, x 3]

/-- At every point and every off-sheet offset the model has one common
spatial profile in its original coordinates (F l.589–598). -/
def patch (r : ℝ) : BallProductPatch where
  lower := -2
  upper := 2
  spatial := ⊤
  profile :=
    { carrier := {v | (r + v.1) ^ 2 + v.2.1 ^ 2 = r ^ 2 ∧ v.2.2 = 0}
      f := fun v => WithLp.toLp 2 ![(r + v.1) ^ 2 + v.2.1 ^ 2 - r ^ 2, v.2.2] }

theorem patch_agrees (r : ℝ) : (patch r).Agrees id (cylinder r) :=
  fun _ _ => ⟨Iff.rfl, rfl⟩

private theorem still_axis (t : ℝ) :
    ballSpatialCoordinates (t • heightAxis) = ballSpatialCoordinates 0 := by
  simp [ballSpatialCoordinates, heightAxis]

/-- One product tube through the origin forces the physical height axis of
the reading to be parallel to the cylinder axis. Only equality of the normal
equation on that one open tube is used (F l.589–598, PR 491). -/
theorem axis_of_product (r : ℝ) (Q : E4 ≃ₗᵢ[ℝ] E4) {P : BallProductPatch}
    (hP : P.Agrees Q (cylinder r)) (h₀ : (0 : E4) ∈ P.tube) :
    Q heightAxis 0 = 0 ∧ Q heightAxis 1 = 0 ∧ Q heightAxis 3 = 0 :=
  let u := Q heightAxis
  have hc : Continuous (fun t : ℝ => t • heightAxis) := continuous_id.smul continuous_const
  have hn : ∀ᶠ t : ℝ in 𝓝 0, t • heightAxis ∈ P.tube :=
    hc.continuousAt.eventually_mem (P.tube.isOpen.mem_nhds (by simpa using h₀))
  let ⟨ε, hε, hmem⟩ := Metric.eventually_nhds_iff.mp hn
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  have hpos : dist t 0 < ε := by
    simpa [Real.dist_eq, abs_of_pos ht] using (show t < ε from half_lt_self hε)
  have hneg : dist (-t) 0 < ε := by
    simpa [Real.dist_eq, abs_of_pos ht] using (show t < ε from half_lt_self hε)
  have normal (v : ℝ) (hv : dist v 0 < ε) :
      (cylinder r).f (v • u) = (cylinder r).f 0 := by
    simpa only [map_zero, map_smul] using
      BallProductPatch.normal_eq_of_spatial_eq hP hP (hmem hv) h₀ (still_axis v)
  have plus : (r + t * u 0) ^ 2 + (t * u 1) ^ 2 - r ^ 2 = 0 := by
    simpa [cylinder] using congrArg (fun x : E2 => x 0) (normal t hpos)
  have minus : (r + (-t) * u 0) ^ 2 + ((-t) * u 1) ^ 2 - r ^ 2 = 0 := by
    simpa [cylinder] using congrArg (fun x : E2 => x 0) (normal (-t) hneg)
  have hz : (t * u 0) ^ 2 + (t * u 1) ^ 2 = 0 := by nlinarith only [plus, minus]
  have hz₃ : t * u 3 = 0 := by
    simpa [cylinder] using congrArg (fun x : E2 => x 1) (normal t hpos)
  ⟨(mul_eq_zero.mp (sq_add_sq_eq_zero.mp hz).1).resolve_left ht.ne',
    (mul_eq_zero.mp (sq_add_sq_eq_zero.mp hz).2).resolve_left ht.ne',
    (mul_eq_zero.mp hz₃).resolve_left ht.ne'⟩

/-- A half-turn taking the height axis to its negative cannot be joined
to the identity by rigid readings through protected product tubes, even if a
different tube and profile may be chosen at each time (F l.596–598). -/
theorem no_product_path_to_reversed_height (r : ℝ) (R : ReadingRotation)
    (hend : R.frame 1 heightAxis = -heightAxis) :
    ¬ ∀ s ∈ Icc (0 : ℝ) 1, ∃ P : BallProductPatch,
      (0 : E4) ∈ P.tube ∧ P.Agrees (R.frame s) (cylinder r) :=
  fun path =>
    let h := fun s => R.frame s heightAxis 2
    have hc : Continuous h :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).continuous.comp
        (R.smooth.continuous.comp (continuous_id.prodMk continuous_const))
    have hcross : (0 : ℝ) ∈ Icc (h 1) (h 0) := by
      simp only [h, hend, R.initial, mem_Icc]
      exact (show (-1 : ℝ) ≤ 0 ∧ 0 ≤ (1 : ℝ) by norm_num)
    let ⟨s, hs, hs₂⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn hcross
    let ⟨P, h₀, hP⟩ := path s hs
    let ⟨hx, hy, hz⟩ := axis_of_product r (R.frame s) hP h₀
    have hzero : R.frame s heightAxis = 0 := PiLp.ext fun i => by
      fin_cases i <;> first | exact hx | exact hy | exact hs₂ | exact hz
    have haxis : heightAxis = 0 := (R.frame s).injective (hzero.trans (R.frame s).map_zero.symm)
    have hone : (1 : ℝ) = 0 := by
      simpa [heightAxis] using congrArg (fun x : E4 => x 2) haxis
    one_ne_zero hone

/-- Physical location on the generator of the round cylinder selected by
the planar unit normal (A,B). The parameter h is the original height. -/
def generator (r A B h : ℝ) : E4 := WithLp.toLp 2 ![r * A - r, r * B, h, 0]

/-- The second test keeps the two endpoint heights equal if desired. Any
path reversing depth has a time when a whole generator has the depth vector
in its tangent plane. The full equation along each depth fiber has zero
linear term, at every original height (F l.589–601). -/
theorem exists_edge_on_generator (r : ℝ) (R : ReadingRotation)
    (hend : R.frame 1 (EuclideanSpace.single 3 1) = -EuclideanSpace.single 3 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ A B : ℝ, A ^ 2 + B ^ 2 = 1 ∧
      ∀ h t : ℝ, let d := R.frame s (EuclideanSpace.single 3 1)
        (cylinder r).f (generator r A B h + t • d) =
          WithLp.toLp 2 ![t ^ 2 * ((d 0) ^ 2 + (d 1) ^ 2), 0] :=
  let depth : E4 := EuclideanSpace.single 3 1
  let f := fun s => R.frame s depth 3
  have hc : Continuous f :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).continuous.comp
      (R.smooth.continuous.comp (continuous_id.prodMk continuous_const))
  have hcross : (0 : ℝ) ∈ Icc (f 1) (f 0) := by
    simp only [f, depth, hend, R.initial, mem_Icc]
    exact (show (-1 : ℝ) ≤ 0 ∧ 0 ≤ (1 : ℝ) by norm_num)
  let ⟨s, hs, hs₃⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn hcross
  let d := R.frame s depth
  let g := fun θ : ℝ => Real.cos θ * d 0 + Real.sin θ * d 1
  have hg : Continuous g := (Real.continuous_cos.mul continuous_const).add
    (Real.continuous_sin.mul continuous_const)
  have hzero : (0 : ℝ) ∈ g '' Icc 0 Real.pi :=
    if hp : 0 ≤ d 0 then intermediate_value_Icc' Real.pi_pos.le hg.continuousOn
      (by simpa [g] using hp) else intermediate_value_Icc Real.pi_pos.le hg.continuousOn
      (by simpa [g] using le_of_not_ge hp)
  let ⟨θ, _, ht⟩ := hzero
  let A := Real.cos θ
  let B := Real.sin θ
  have hunit : A ^ 2 + B ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have horth : A * d 0 + B * d 1 = 0 := ht
  have h₃ : d 3 = 0 := hs₃
  have eqn (t : ℝ) : (r + (r * A - r + t * d 0)) ^ 2 + (r * B + t * d 1) ^ 2 - r ^ 2 =
      t ^ 2 * ((d 0) ^ 2 + (d 1) ^ 2) := by
    linear_combination r ^ 2 * hunit + 2 * r * t * horth
  ⟨s, hs, A, B, hunit, fun h t => PiLp.ext fun i => by
    fin_cases i <;> first | exact eqn t | simpa [cylinder, generator, d, depth] using
      (show 0 + t * d 3 = 0 by rw [h₃, mul_zero, add_zero])⟩

end ExoticS4.Movie.FlagCylinder
