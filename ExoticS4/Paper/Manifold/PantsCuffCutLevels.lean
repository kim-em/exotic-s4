import ExoticS4.Paper.Manifold.PantsCuffAperture

/-!
# Four successive aperture charts can obstruct a common cut

At each time use one of the proper polar balls on the U08 output strand.
Their open diameters together contain the whole cuff. A single ambient
isotopy cannot make all the transported balls miss one angular cut. The
hypothesis concerns supports retained at different stages of a string
(F 354–368, 378–398), so simultaneous disjointness within an operation
does not prohibit it.
-/

noncomputable section

namespace ExoticS4.PantsCuffMovie.Aperture

open Dots Set
open scoped unitInterval

/-- Centre angles in traversal order. The first two balls overlap near the
positive imaginary axis, away from both cuts (F 354–368, 378–385). -/
def centreAngle : Fin 4 → ℝ := ![Real.pi/4, 3*Real.pi/4, -3*Real.pi/4, -Real.pi/4]

private theorem angle_cover (b : Circle) :
    ∃ i : Fin 4, |Complex.arg b - centreAngle i| < 1 :=
  let s := Complex.arg (b : ℂ)
  have sector (i : Fin 4) (h : |s - centreAngle i| ≤ Real.pi/4) :
      ∃ j : Fin 4, |s - centreAngle j| < 1 :=
    ⟨i, lt_of_le_of_lt h (by linarith [Real.pi_lt_four])⟩
  if h₁ : s ≤ -Real.pi/2 then
    sector 2 (by
      simp only [centreAngle, Matrix.cons_val]
      exact abs_le.mpr ⟨by linarith [Complex.neg_pi_lt_arg (b : ℂ)], by linarith⟩)
  else if h₂ : s ≤ 0 then
    sector 3 (by
      simp only [centreAngle, Matrix.cons_val]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
  else if h₃ : s ≤ Real.pi/2 then
    sector 0 (by
      simp only [centreAngle, Matrix.cons_val]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
  else sector 1 (by
    simp only [centreAngle, Matrix.cons_val]
    exact abs_le.mpr ⟨by linarith, by linarith [Complex.arg_le_pi (b : ℂ)]⟩)

/-- The physical open diameter of one of the four successive balls
(F 313–324, 378–385). -/
def diameter (i : Fin 4) : Set Movie :=
  {p | ∃ x : Across, |(x : ℝ)| < 1 ∧ chart (Circle.exp (centreAngle i)) (x,tip,tip) = p}

/-- Every physical centre on the cuff belongs to a proper ball interior
in this four-stage string (F 378–398). -/
theorem cuff_covered (b : Circle) : ∃ i, chart b (tip,tip,tip) ∈ diameter i :=
  let ⟨i, hi⟩ := angle_cover b
  let x : Across := ⟨Complex.arg b - centreAngle i, (abs_lt.mp hi).1.le, (abs_lt.mp hi).2.le⟩
  have he : Circle.exp (centreAngle i) * Circle.exp (x : ℝ) = b :=
    (Circle.exp_add _ _).symm.trans (by simpa only [x, add_sub_cancel] using Circle.exp_arg b)
  ⟨i, x, hi, (chart_diameter _ _).trans (congrArg (fun c => chart c (tip,tip,tip)) he)⟩

/-- The angular reading of a simultaneous transport still meets every
level, since it starts at the degree-one circuit. Any common ambient
isotopy followed by projection about the omitted pants hole gives such
a free loop homotopy (F 378–398). -/
theorem transported_hits {b : Circle} (p : Path b b) (H : C(I × I, Circle))
    (start : ∀ t, H (0, t) = Circle.expLoop t) (finish : ∀ t, H (1, t) = p t)
    (loops : ∀ s, H (s, 0) = H (s, 1)) (level : Circle) :
    ∃ t : I, ∃ i : Fin 4, chart (Circle.expLoop t) (tip,tip,tip) ∈ diameter i ∧ p t = level :=
  have deg := Circle.degree_eq_of_homotopy Circle.expLoop p H start finish loops
  have hits : ∃ t, p t = level := by
    by_contra! avoid
    exact one_ne_zero ((Circle.degree_expLoop.symm.trans deg).trans
      (Circle.degree_eq_zero_of_forall_ne p avoid))
  let ⟨t, ht⟩ := hits
  let ⟨i, hi⟩ := cuff_covered (Circle.expLoop t)
  ⟨t, i, hi, ht⟩

end ExoticS4.PantsCuffMovie.Aperture
