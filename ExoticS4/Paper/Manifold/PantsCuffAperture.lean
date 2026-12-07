import ExoticS4.Paper.Manifold.PantsCuffDots

/-!
# The moving common aperture on the output cuff

Use the outer strand in the stationary output collar of the U08 movie.
A single periodic polar chart carries the two dots and their common
aperture all the way around the cuff (F 313–324, 354–368, 578–586).
-/

noncomputable section

namespace ExoticS4.PantsCuffMovie.Aperture

open Set Dots
open scoped unitInterval

/-- An interior circle in the stationary collar (F 578–586). -/
def level : Across := ⟨7/8, by norm_num, by norm_num⟩

/-- Move the positions to a single output time along their own radial
sections, preserving all existing collisions (F 378–385, 578–586). -/
def toOutput : (.id ↥annulus.carrier : C(_, _)).Homotopy
    ((parametrization.toContinuousMap.comp
      ((ContinuousMap.id Circle).prodMk (.const _ level))).comp angle) where
  toFun p := parametrization
    (angle p.2, Icc.convexComb (parametrization.symm p.2).2 level p.1)
  continuous_toFun := parametrization.continuous.comp
    ((angle.continuous.comp continuous_snd).prodMk (Icc.continuous_convexComb_prod.comp
      (((parametrization.symm.continuous.comp continuous_snd).snd).prodMk
        (continuous_const.prodMk continuous_fst))))
  map_zero_left x := (congrArg (fun u => parametrization (angle x, u))
    (Icc.convexComb_zero _ _)).trans (parametrization.apply_symm_apply x)
  map_one_left x := congrArg (fun u => parametrization (angle x, u)) (Icc.convexComb_one _ _)

/-- Simultaneous radial transport as a homotopy of the physical pairs
in every weight (F 447–530). -/
def moveDots (j : ℕ) := transportHomotopy j toOutput

/-- Use coordinates (tangent, inward radial, page depth). The restriction
of this box to the Euclidean unit ball is the common aperture (F 313–324). -/
abbrev Box := Across × Across × Across

private def shell (y : Across) : ℝ := 1/2 - (y : ℝ)/32

private theorem shell_bounds (y : Across) : 15/32 ≤ shell y ∧ shell y ≤ 17/32 :=
  ⟨by unfold shell; linarith [y.property.2], by unfold shell; linarith [y.property.1]⟩

private def planar (b : Circle) (x y : Across) : ℂ :=
  (shell y : ℂ) * ((b * Circle.exp x : Circle) : ℂ)

private theorem planar_norm (b : Circle) (x y : Across) : ‖planar b x y‖ = shell y := by
  simp [planar, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ shell y by linarith [(shell_bounds y).1])]

/-- A periodic family in the pants, with the tangle and aperture parametrization
carried together. The angular parameter is a point of the circle (F 313–324). -/
def chart (b : Circle) (p : Box) : Movie :=
  (⟨113/128, by norm_num, by norm_num⟩,
   ⟨planar b p.1 p.2.1, mem_pants_of_radius
      (by rw [planar_norm]; linarith [(shell_bounds p.2.1).1])
      (by rw [planar_norm]; linarith [(shell_bounds p.2.1).2])⟩,
   ⟨3/4 + (p.2.2 : ℝ)/32, by linarith [p.2.2.property.1], by linarith [p.2.2.property.2]⟩)

theorem continuous_chart : Continuous (Function.uncurry chart) := by
  unfold Function.uncurry chart planar shell
  fun_prop

/-- The aperture stays embedded as it crosses either of the two seams
(F 313–324, 378–385). -/
theorem chart_injective (b : Circle) : Function.Injective (chart b) := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ e
  have hp : planar b x y = planar b x' y' := congrArg (fun m : Movie => (m.2.1 : ℂ)) e
  have hr := congrArg norm hp
  rw [planar_norm, planar_norm] at hr
  have hz : 3/4 + (z : ℝ)/32 = 3/4 + (z' : ℝ)/32 := congrArg (fun m : Movie => (m.2.2 : ℝ)) e
  have ey : y = y' := Subtype.ext (by unfold shell at hr; linarith)
  subst y'
  have ha := mul_left_cancel₀ (show (shell y : ℂ) ≠ 0 by
    exact_mod_cast (show shell y ≠ 0 by linarith [(shell_bounds y).1])) hp
  have hx : Circle.exp (x : ℝ) = Circle.exp (x' : ℝ) :=
    mul_left_cancel (Subtype.ext ha : b * Circle.exp (x : ℝ) = b * Circle.exp (x' : ℝ))
  exact Prod.ext (Subtype.ext (Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three])
    x.property x'.property hx)) (Prod.ext rfl (Subtype.ext (by linarith)))

/-- The actual link inside every moving ball is exactly its product
diameter. The other outgoing component is outside (F 313–324, 578–586). -/
theorem chart_strand (b : Circle) (p : Box) :
    chart b p ∈ annulus.carrier ↔ (p.2.1 : ℝ) = 0 ∧ (p.2.2 : ℝ) = 0 := by
  rw [output (show 3/4 ≤ ((chart b p).1 : ℝ) by norm_num [chart])]
  change (3/4 + _/32 = 3/4 ∧ (‖planar b p.1 p.2.1‖ = 3/8 ∨ ‖planar b p.1 p.2.1‖ = 1/2)) ↔ _
  rw [planar_norm]
  have hr := (shell_bounds p.2.1).1
  unfold shell at *
  constructor
  · rintro ⟨hz, hr' | hr'⟩ <;> constructor <;> linarith
  · rintro ⟨hy, hz⟩; rw [hy, hz]; norm_num

/-- The entire pulled-back disk marking is independent of the centre angle,
including both normal coordinates (F 943–960). -/
theorem chart_normal (a b : Circle) (p : Box) :
    normalDisk (chart a p) = normalDisk (chart b p) := by
  change coordinates _ ‖planar a p.1 p.2.1‖ _ = coordinates _ ‖planar b p.1 p.2.1‖ _
  rw [planar_norm, planar_norm]
  rfl

/-- The actual marking closes around the cuff with the full Thom path
(F 943–960). -/
theorem chart_lift (T : ThomModel) (s : I) (a b : Circle) (p : Box) :
    (lift T).path (s, chart a p) = (lift T).path (s, chart b p) :=
  congrArg (fun v => (TorusPairDisk.lift T).path (s, v)) (chart_normal a b p)

private theorem radius_level : radius level = 1/2 := by
  change 7/16 + (if (7/8 : ℝ) ≤ 0 then _ else
    Real.sqrt ((clock (movieTime (7/8)) - 1/2)/128)) = 1/2
  norm_num [clock_late (show 3/4 ≤ movieTime (7/8) by norm_num [movieTime]),
    Real.sqrt_div, Real.sqrt_eq_iff_mul_self_eq]

/-- The centre of the joint aperture is the endpoint of the radial
transport, also at either occupied seam (F 378–385, 578–586). -/
theorem chart_centre (b : Circle) :
    chart b (tip, tip, tip) = (parametrization (b,level)).val := by
  change chart b (tip, tip, tip) = point b level
  simp only [chart, point, radius_level]
  norm_num [planar, shell, tip, level, movieTime]

/-- Sliding on the physical diameter changes the centre angle by that
angular displacement (F 313–324, 378–385). -/
theorem chart_diameter (b : Circle) (x : Across) :
    chart b (x,tip,tip) = chart (b * Circle.exp x) (tip,tip,tip) := by
  simp [chart, planar, tip]

/-- A repeated pair on the physical sheet remembers its unique point
continuously, even at a cup tip (F 378–385, 447–454). -/
def repeatPoint : ↥annulus.carrier ≃ₜ (sheetPair 2).snd :=
  let pair (x : ↥annulus.carrier) : (sheetPair 2).snd :=
    ⟨Sym.ofFn (fun _ : Fin 2 => x), fun h =>
      (by decide : (0 : Fin 2) ≠ 1) ((Sym.nodup_coe_ofFn_iff.mp h) rfl)⟩
  let cont : Continuous pair :=
    (Sym.continuous_ofFn.comp (continuous_pi fun _ => continuous_id)).subtype_mk _
  have bij : Function.Bijective pair := by
    constructor
    · intro x y eq
      have hm : x ∈ (pair y).val := congrArg Subtype.val eq ▸ Sym.mem_ofFn.mpr ⟨0, rfl⟩
      exact (Sym.mem_ofFn.mp hm).choose_spec.symm
    · rintro ⟨s, hs⟩
      obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
      have eq : f 0 = f 1 := by
        by_contra ne
        exact hs (Sym.nodup_coe_ofFn_iff.mpr (fun i l h => by
          fin_cases i <;> fin_cases l <;> simp_all))
      exact ⟨f 0, Subtype.ext (congrArg Sym.ofFn (funext fun i => by fin_cases i <;> simp [eq]))⟩
  letI := parametrization.compactSpace
  letI : T2Space (sheetPair 2).snd := inferInstanceAs (T2Space {s : Sym (↥annulus.carrier) 2 //
    ¬ s.val.Nodup})
  (Equiv.ofBijective pair bij).toHomeomorphOfContinuousClosed cont cont.isClosedMap

/-- The centre of the actual joint aperture over the full weight-two collision
locus. Composing with the periodic chart gives its moving parametrization
(F 313–324, 354–368). -/
def centre : C((sheetPair 2).snd, Circle) := angle.comp repeatPoint.symm.toContinuousMap

end ExoticS4.PantsCuffMovie.Aperture
