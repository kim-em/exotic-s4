module

public import ExoticS4.Lib.Lasagna.Module
public import TauCeti.Topology.Circle.Degree

/-!
# Product-framed normal circles in the cap exterior

Remove the closed unit disk in each of a family of disjoint torus-cap charts.
At every point of the torus factor and every radius greater than one the positive
normal circle lies in the resulting exterior (X 658–715, 816–856).
-/

@[expose] public section

namespace ExoticS4.TorusCap

variable {X : ClosedSmooth4} {ι : Type*} (cap : ι → TorusCap X)

/-- The complement of the closed radius-one disks in the charts of a family of caps. -/
abbrev exterior := ↥(⋃ j, (cap j).ι '' {p | ‖p.2‖ ≤ 1})ᶜ

variable (disj : ∀ i j, i ≠ j → Disjoint (Set.range (cap i).ι) (Set.range (cap j).ι))

include disj in
/-- The portion of a chart outside its closed disk lies in the common exterior. -/
theorem mem_exterior_of_one_lt_norm (i : ι) (u : Circle × Circle) {v : E2} (hv : 1 < ‖v‖) :
    (cap i).ι (u, v) ∈ (⋃ j, (cap j).ι '' {p | ‖p.2‖ ≤ 1})ᶜ := by
  rintro h
  obtain ⟨j, p, hp, he⟩ := Set.mem_iUnion.mp h
  by_cases hij : i = j
  · subst j
    have he' := (cap i).injective he
    subst p
    exact hv.not_ge hp
  · exact Set.disjoint_left.mp (disj i j hij) ⟨_, rfl⟩ ⟨p, he⟩

/-- Real normal-plane coordinates for the point of phase `z` on a radius-`r` circle. -/
noncomputable def normalVector (r : ℝ) (z : Circle) : E2 :=
  WithLp.toLp 2 ![r * (z : ℂ).re, r * (z : ℂ).im]

/-- The Euclidean norm of the normal-plane vector is its nonnegative radius. -/
theorem norm_normalVector {r : ℝ} (hr : 0 ≤ r) (z : Circle) :
    ‖normalVector r z‖ = r := by
  have hz := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at hz
  have hsq := EuclideanSpace.real_norm_sq_eq (normalVector r z)
  rw [Fin.sum_univ_two] at hsq
  change ‖normalVector r z‖ ^ 2 = (r * (z : ℂ).re) ^ 2 + (r * (z : ℂ).im) ^ 2 at hsq
  have he : ‖normalVector r z‖ ^ 2 = r ^ 2 := by
    rw [hsq]
    linear_combination -r ^ 2 * hz
  nlinarith [norm_nonneg (normalVector r z)]

include disj in
/-- The normal circles vary continuously with the torus point, the exterior radius,
and the phase of the product framing. -/
noncomputable def normalCircleFamily (i : ι) :
    C(((Circle × Circle) × Set.Ioi (1 : ℝ)) × Circle, exterior cap) where
  toFun p := ⟨(cap i).ι (p.1.1, normalVector p.1.2 p.2),
    mem_exterior_of_one_lt_norm cap disj i _ (by
      have hr : 1 < (p.1.2 : ℝ) := p.1.2.property
      rwa [norm_normalVector (zero_le_one.trans hr.le)])⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (cap i).smooth.continuous.comp
    apply Continuous.prodMk (by fun_prop)
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    fin_cases j <;> fun_prop

/-- The positive normal meridian with its foot in the exterior at phase one. -/
noncomputable def normalMeridian (i : ι) (u : Circle × Circle) (r : ℝ) (hr : 1 < r) :
    Path (normalCircleFamily cap disj i ((u, ⟨r, hr⟩), 1))
      (normalCircleFamily cap disj i ((u, ⟨r, hr⟩), 1)) :=
  Circle.expLoop.map ((normalCircleFamily cap disj i).continuous.comp
    (continuous_const.prodMk continuous_id))

/-- In the ambient manifold the meridian is exactly its positive framed coordinate loop. -/
theorem normalMeridian_apply (i : ι) (u : Circle × Circle) (r : ℝ) (hr : 1 < r)
    (t : unitInterval) :
    (normalMeridian cap disj i u r hr t).val = (cap i).ι (u,
      WithLp.toLp 2 ![r * (Circle.expLoop t : ℂ).re, r * (Circle.expLoop t : ℂ).im]) := rfl

end ExoticS4.TorusCap
