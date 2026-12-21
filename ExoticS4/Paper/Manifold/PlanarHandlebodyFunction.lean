import ExoticS4.Lib.Movie.PuncturedSurface
import TauCeti.Geometry.Manifold.RegularValue.NormSq

/-!
# A defining function for a disk with finitely many circular holes

For the explicit smooth-model route to X 1489–1496, take unit holes centred at
`3,6,...,3g` inside the circle of radius `3(g+1)`. The product of their circle
equations and the outer circle equation is smooth and regular at zero.
This construction does not yet identify a C7 marked handlebody boundary.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- Centres of the inner boundary circles (X 1489–1496). -/
def holeCenter {g : ℕ} (i : Fin g) : ℂ := ((3 * (i.val : ℝ) + 3 : ℝ) : ℂ)

/-- Radius of the outer boundary circle (X 1489–1496). -/
def outerRadius (g : ℕ) : ℝ := 3 * (g : ℝ) + 3

/-- The equation of an inner boundary circle (X 1489–1496). -/
def holeFactor {g : ℕ} (i : Fin g) (z : ℂ) : ℝ := ‖z - holeCenter i‖ ^ 2 - 1

/-- The equation of the outer boundary circle (X 1489–1496). -/
def outerFactor (g : ℕ) (z : ℂ) : ℝ := ‖z‖ ^ 2 - outerRadius g ^ 2

/-- Polynomial defining the planar disk with `g` holes (X 1489–1496). -/
def polynomial (g : ℕ) (z : ℂ) : ℝ := outerFactor g z * ∏ i : Fin g, holeFactor i z

/-- The actual compact planar region, with all its boundary circles retained
(X 1489–1496). -/
def Region (g : ℕ) : Set ℂ := {z | ‖z‖ ≤ outerRadius g ∧ ∀ i : Fin g, 1 ≤ ‖z - holeCenter i‖}

private theorem norm_holeCenter {g : ℕ} (i : Fin g) :
    ‖holeCenter i‖ = 3 * (i.val : ℝ) + 3 := by
  rw [holeCenter, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private theorem outerRadius_pos (g : ℕ) : 0 < outerRadius g := by
  unfold outerRadius
  positivity

private theorem holeCenter_bound {g : ℕ} (i : Fin g) :
    ‖holeCenter i‖ + 3 ≤ outerRadius g := by
  rw [norm_holeCenter, outerRadius]
  exact_mod_cast (show 3 * i.val + 3 + 3 ≤ 3 * g + 3 by omega)

private theorem centers_separated {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    3 ≤ ‖holeCenter i - holeCenter j‖ := by
  rw [holeCenter, holeCenter, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, le_abs]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  all_goals have h' := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt h)
  all_goals simp only [Nat.cast_succ] at h'
  all_goals first | exact Or.inl (by linarith) | exact Or.inr (by linarith)

private theorem center_triangle {g : ℕ} (i j : Fin g) (z : ℂ) :
    ‖holeCenter i - holeCenter j‖ ≤ ‖z - holeCenter i‖ + ‖z - holeCenter j‖ := by
  simpa [dist_eq_norm, norm_sub_rev] using dist_triangle (holeCenter i) z (holeCenter j)

private theorem outer_triangle {g : ℕ} (i : Fin g) (z : ℂ) :
    ‖z‖ ≤ ‖z - holeCenter i‖ + ‖holeCenter i‖ := by
  simpa using norm_add_le (z - holeCenter i) (holeCenter i)

/-- An inner boundary circle stays strictly inside the outer circle
(X 1489–1496). -/
theorem holeCircle_inside {g : ℕ} (i : Fin g) (z : ℂ)
    (hz : ‖z - holeCenter i‖ = 1) : ‖z‖ < outerRadius g := by
  linarith [outer_triangle i z, holeCenter_bound i]

/-- An inner boundary circle stays strictly outside every other hole
(X 1489–1496). -/
theorem holeCircle_other {g : ℕ} (i j : Fin g) (hij : i ≠ j) (z : ℂ)
    (hz : ‖z - holeCenter i‖ = 1) : 1 < ‖z - holeCenter j‖ := by
  linarith [centers_separated hij, center_triangle i j z]

private theorem holeFactor_nonpos {g : ℕ} (i : Fin g) (z : ℂ) :
    holeFactor i z ≤ 0 ↔ ‖z - holeCenter i‖ ≤ 1 := by
  exact sub_nonpos.trans (sq_le_one_iff₀ (norm_nonneg _))

private theorem other_hole_pos {g : ℕ} (i j : Fin g) (hij : i ≠ j) (z : ℂ)
    (hi : holeFactor i z ≤ 0) : 0 < holeFactor j z := by
  by_contra! hj
  linarith [(holeFactor_nonpos i z).mp hi, (holeFactor_nonpos j z).mp hj,
    centers_separated hij, center_triangle i j z]

private theorem outerFactor_nonpos (g : ℕ) (z : ℂ) :
    outerFactor g z ≤ 0 ↔ ‖z‖ ≤ outerRadius g :=
  sub_nonpos.trans (sq_le_sq₀ (norm_nonneg _) (outerRadius_pos g).le)

private theorem hole_inside_outer {g : ℕ} (i : Fin g) (z : ℂ)
    (hi : holeFactor i z ≤ 0) : outerFactor g z < 0 := by
  have h : ‖z‖ < outerRadius g := by
    linarith [(holeFactor_nonpos i z).mp hi, outer_triangle i z, holeCenter_bound i]
  exact sub_neg.mpr ((sq_lt_sq₀ (norm_nonneg _) (outerRadius_pos g).le).mpr h)

private theorem holeFactor_smooth {g : ℕ} (i : Fin g) : ContDiff ℝ ∞ (holeFactor i) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const

private theorem outerFactor_smooth (g : ℕ) : ContDiff ℝ ∞ (outerFactor g) :=
  (contDiff_norm_sq ℝ).sub contDiff_const

/-- The planar circle product is smooth for every number of holes (X 1489–1496). -/
theorem polynomial_smooth (g : ℕ) : ContDiff ℝ ∞ (polynomial g) :=
  (outerFactor_smooth g).mul (contDiff_prod fun i _ ↦ holeFactor_smooth i)

private theorem holeFactor_regular {g : ℕ} (i : Fin g) (z : ℂ)
    (hz : holeFactor i z = 0) : IsRegularPoint 𝓘(ℝ, ℂ) 𝓘(ℝ) (holeFactor i) z := by
  have hr := (isRegularValue_norm_sub_sq (holeCenter i) one_ne_zero).isRegularPoint
    (x := z) (sub_eq_zero.mp hz)
  unfold holeFactor
  simpa only [isRegularPoint_iff_surjective_fderiv, fderiv_sub_const] using hr

private theorem outerFactor_regular (g : ℕ) (z : ℂ)
    (hz : outerFactor g z = 0) : IsRegularPoint 𝓘(ℝ, ℂ) 𝓘(ℝ) (outerFactor g) z := by
  have hr := (isRegularValue_norm_sq (pow_ne_zero 2 (outerRadius_pos g).ne')).isRegularPoint
    (x := z) (sub_eq_zero.mp hz)
  unfold outerFactor
  simpa only [isRegularPoint_iff_surjective_fderiv, fderiv_sub_const] using hr

private theorem hole_pos_of_outer_nonneg {g : ℕ} (i : Fin g) (z : ℂ)
    (ho : 0 ≤ outerFactor g z) : 0 < holeFactor i z :=
  lt_of_not_ge fun hi ↦ (not_lt_of_ge ho) (hole_inside_outer i z hi)

private def signedFactor (g : ℕ) : Option (Fin g) → ℂ → ℝ
  | none => fun z ↦ -outerFactor g z
  | some i => holeFactor i

private theorem signedFactor_disjoint (g : ℕ) (z : ℂ) :
    ∀ i j, i ≠ j → signedFactor g i z ≤ 0 → 0 < signedFactor g j z
  | none, none, hij, _ => (hij rfl).elim
  | none, some j, _, hi => hole_pos_of_outer_nonneg j z (neg_nonpos.mp hi)
  | some i, none, _, hi => neg_pos.mpr (hole_inside_outer i z hi)
  | some i, some j, hij, hi => other_hole_pos i j (fun h ↦ hij (congrArg some h)) z hi

private theorem holeFactor_nonneg {g : ℕ} (i : Fin g) (z : ℂ) :
    0 ≤ holeFactor i z ↔ 1 ≤ ‖z - holeCenter i‖ := by
  simpa only [holeFactor, sub_nonneg, one_pow] using
    (sq_le_sq₀ (zero_le_one : (0 : ℝ) ≤ 1) (norm_nonneg (z - holeCenter i)))

/-- The nonpositive locus is exactly the closed disk minus the open holes,
including every boundary circle (X 1489–1496). -/
theorem polynomial_nonpos (g : ℕ) (z : ℂ) : polynomial g z ≤ 0 ↔ z ∈ Region g := by
  have h := ExoticS4.Movie.prod_nonneg_iff_of_disjoint (fun i ↦ signedFactor g i z)
    (signedFactor_disjoint g z)
  simpa only [Fintype.prod_option, Option.forall, signedFactor, neg_mul, neg_nonneg,
    outerFactor_nonpos, holeFactor_nonneg, polynomial, Region, mem_ofPred_eq] using h

/-- Every circle is a regular zero of the planar product (X 1489–1496). -/
theorem polynomial_regular (g : ℕ) :
    IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (polynomial g) 0 := by
  rw [isRegularValue_iff]
  intro z hz
  rcases mul_eq_zero.mp hz with ho | hp
  · exact ExoticS4.Movie.regularPoint_mul_of_zero ((outerFactor_smooth g).contMDiff z)
      ((contDiff_prod fun i _ ↦ holeFactor_smooth i).contMDiff z) ho
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hole_pos_of_outer_nonneg i z ho.ge).ne')
      (outerFactor_regular g z ho)
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hp
    let q : ℂ → ℝ := fun u ↦ outerFactor g u * ∏ j ∈ Finset.univ.erase i, holeFactor j u
    have he : polynomial g = holeFactor i * q := by
      funext u
      dsimp only [polynomial, q, Pi.mul_apply]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ holeFactor j u) (Finset.mem_univ i)]
      exact mul_left_comm _ _ _
    rw [he]
    exact ExoticS4.Movie.regularPoint_mul_of_zero ((holeFactor_smooth i).contMDiff z)
      (((outerFactor_smooth g).mul (contDiff_prod fun j _ ↦ holeFactor_smooth j)).contMDiff z) hi
      (mul_ne_zero (hole_inside_outer i z hi.le).ne
        (Finset.prod_ne_zero_iff.mpr fun j hj ↦
          (other_hole_pos i j (Finset.mem_erase.mp hj).1.symm z hi.le).ne'))
      (holeFactor_regular i z hi)

/-- The multiply punctured planar disk is compact (X 1489–1496). -/
theorem isCompact_region (g : ℕ) : IsCompact (Region g) := by
  refine (isCompact_closedBall (0 : ℂ) (outerRadius g)).of_isClosed_subset ?_ ?_
  · simp only [Region, ofPred_and, ofPred_forall]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const
        (continuous_norm.comp (continuous_id.sub continuous_const)))
  · exact fun z hz ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1

private def bound (g : ℕ) : ℝ :=
  max 1 (sSup ((fun z ↦ -polynomial g z) '' Region g))

private theorem bound_pos (g : ℕ) : 0 < bound g :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- A bounded nonnegative defining function on the planar region, used to retain
vertical annuli in an explicit smooth thickening (X 1489–1496). -/
def planar (g : ℕ) (z : ℂ) : ℝ := -polynomial g z / (4 * bound g)

/-- The defining function is smooth (X 1489–1496). -/
theorem planar_smooth (g : ℕ) : ContDiff ℝ ∞ (planar g) :=
  (polynomial_smooth g).neg.div_const _

/-- Its nonnegative locus is the entire planar region (X 1489–1496). -/
theorem planar_nonneg (g : ℕ) (z : ℂ) : 0 ≤ planar g z ↔ z ∈ Region g := by
  rw [planar, le_div_iff₀ (mul_pos (by norm_num) (bound_pos g)), zero_mul,
    neg_nonneg, polynomial_nonpos]

/-- The height parameter stays uniformly below the limiting value of the flat
smooth transition function (X 1489–1496). -/
theorem planar_lt_half {g : ℕ} {z : ℂ} (hz : z ∈ Region g) : planar g z < 1 / 2 := by
  have hb : -polynomial g z ≤ bound g :=
    (le_csSup ((isCompact_region g).bddAbove_image
      (polynomial_smooth g).continuous.neg.continuousOn) (mem_image_of_mem _ hz)).trans
      (le_max_right _ _)
  exact (div_lt_iff₀ (mul_pos (by norm_num) (bound_pos g))).mpr (by linarith [bound_pos g])

private theorem planar_zero (g : ℕ) (z : ℂ) : planar g z = 0 ↔ polynomial g z = 0 := by
  simp [planar, div_eq_zero_iff, (bound_pos g).ne']

/-- Scaling preserves regularity on all the boundary circles (X 1489–1496). -/
theorem planar_regular (g : ℕ) : IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (planar g) 0 := by
  have he : planar g = polynomial g * (fun _ ↦ -(4 * bound g)⁻¹) := by
    funext z
    simp only [planar, div_eq_mul_inv, neg_mul, mul_neg, Pi.mul_apply]
  refine isRegularValue_iff.mpr fun z hz ↦ ?_
  rw [he]
  exact ExoticS4.Movie.regularPoint_mul_of_zero ((polynomial_smooth g).contMDiff z)
    contMDiffAt_const ((planar_zero g z).mp hz)
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (by norm_num) (bound_pos g).ne')))
    ((polynomial_regular g).isRegularPoint ((planar_zero g z).mp hz))

private theorem holeFactor_zero {g : ℕ} (i : Fin g) (z : ℂ) :
    holeFactor i z = 0 ↔ ‖z - holeCenter i‖ = 1 := by
  simpa only [holeFactor, sub_eq_zero, one_pow] using
    (sq_eq_sq₀ (norm_nonneg (z - holeCenter i)) (zero_le_one : (0 : ℝ) ≤ 1))

private theorem outerFactor_zero (g : ℕ) (z : ℂ) :
    outerFactor g z = 0 ↔ ‖z‖ = outerRadius g :=
  sub_eq_zero.trans (sq_eq_sq₀ (norm_nonneg z) (outerRadius_pos g).le)

/-- The zero set consists of precisely the outer circle and the `g` inner
circles (X 1489–1496). -/
theorem planar_zero_iff (g : ℕ) (z : ℂ) : planar g z = 0 ↔
    ‖z‖ = outerRadius g ∨ ∃ i : Fin g, ‖z - holeCenter i‖ = 1 := by
  simp only [planar_zero, polynomial, mul_eq_zero, outerFactor_zero,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, holeFactor_zero]

end ExoticS4.KnotBar.PlanarHandlebody
