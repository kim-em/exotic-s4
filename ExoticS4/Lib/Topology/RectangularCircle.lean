import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.UnitInterval

/-!
# A circle parametrizing the complete boundary of a rectangle

These coordinates retain all four sides, including corners. They are used
for the unrounded meridians at X 1489–1496.
-/

open Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.RectangularCircle

/-- The unit sphere for the maximum norm is the boundary of the square
(X 1489–1496). -/
abbrev Rim := Metric.sphere (0 : ℝ × ℝ) 1

/-- The exact maximum-norm equation on the square boundary (X 1489–1496). -/
theorem rim_norm (a : Rim) : max |a.val.1| |a.val.2| = 1 := by
  simpa only [Prod.norm_def, Real.norm_eq_abs] using mem_sphere_zero_iff_norm.mp a.property

private theorem rim_fst (a : Rim) : |a.val.1| ≤ 1 :=
  (rim_norm a) ▸ le_max_left _ _

private theorem rim_snd (a : Rim) : |a.val.2| ≤ 1 :=
  (rim_norm a) ▸ le_max_right _ _

/-- Affine coordinates on the boundary of the unit square (X 1489–1496). -/
def coord (a : Rim) : I × I :=
  (⟨(a.val.1 + 1) / 2,
    ⟨by linarith [(abs_le.mp (rim_fst a)).1], by linarith [(abs_le.mp (rim_fst a)).2]⟩⟩,
   ⟨(a.val.2 + 1) / 2,
    ⟨by linarith [(abs_le.mp (rim_snd a)).1], by linarith [(abs_le.mp (rim_snd a)).2]⟩⟩)

/-- All four square sides are retained (X 1489–1496). -/
theorem coord_boundary (a : Rim) :
    (coord a).1 = 0 ∨ (coord a).1 = 1 ∨ (coord a).2 = 0 ∨ (coord a).2 = 1 := by
  have h := rim_norm a
  exact (le_total |a.val.1| |a.val.2|).elim
    (fun hab => ((abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp
      ((max_eq_right hab).symm.trans h)).elim
        (fun he => Or.inr (Or.inr (Or.inr (Subtype.ext
          (show (a.val.2 + 1) / 2 = 1 by linarith)))))
        (fun he => Or.inr (Or.inr (Or.inl (Subtype.ext
          (show (a.val.2 + 1) / 2 = 0 by linarith))))))
    (fun hab => ((abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp
      ((max_eq_left hab).symm.trans h)).elim
        (fun he => Or.inr (Or.inl (Subtype.ext
          (show (a.val.1 + 1) / 2 = 1 by linarith))))
        (fun he => Or.inl (Subtype.ext
          (show (a.val.1 + 1) / 2 = 0 by linarith))))

/-- Continuity through the square corners (X 1489–1496). -/
theorem continuous_coord : Continuous coord :=
  (((continuous_fst.comp continuous_subtypeVal).add continuous_const).div_const 2
    |>.subtype_mk _).prodMk
    (((continuous_snd.comp continuous_subtypeVal).add continuous_const).div_const 2 |>.subtype_mk _)

/-- The square-boundary coordinates identify no distinct circle points
(X 1489–1496). -/
theorem coord_injective : Function.Injective coord :=
  fun a b h => Subtype.ext (Prod.ext
    (by linarith [show (a.val.1 + 1) / 2 = (b.val.1 + 1) / 2 from
      congrArg (fun p : I × I => p.1.val) h])
    (by linarith [show (a.val.2 + 1) / 2 = (b.val.2 + 1) / 2 from
      congrArg (fun p : I × I => p.2.val) h]))

/-- Every point on any of the four sides occurs in the square-boundary
coordinates, including the corners (X 1489–1496). -/
theorem exists_coord (s t : I) (h : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) :
    ∃ a : Rim, coord a = (s, t) := by
  have hs : |2 * s.val - 1| ≤ 1 := abs_le.mpr
    ⟨by linarith [s.property.1], by linarith [s.property.2]⟩
  have ht : |2 * t.val - 1| ≤ 1 := abs_le.mpr
    ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
  have hm : max |2 * s.val - 1| |2 * t.val - 1| = 1 := by
    rcases h with h | h | h | h
    · simp only [h, show ((0 : I) : ℝ) = 0 from rfl]
      convert max_eq_left ht using 1; norm_num
    · simp only [h, show ((1 : I) : ℝ) = 1 from rfl]
      convert max_eq_left ht using 1; norm_num
    · simp only [h, show ((0 : I) : ℝ) = 0 from rfl]
      convert max_eq_right hs using 1; norm_num
    · simp only [h, show ((1 : I) : ℝ) = 1 from rfl]
      convert max_eq_right hs using 1; norm_num
  refine ⟨⟨(2 * s.val - 1, 2 * t.val - 1),
    mem_sphere_zero_iff_norm.mpr (by simpa only [Prod.norm_def, Real.norm_eq_abs] using hm)⟩, ?_⟩
  exact Prod.ext (Subtype.ext (by dsimp [coord]; ring))
    (Subtype.ext (by dsimp [coord]; ring))

/-- The lower left corner is the reference point of the four-sided
meridian loop (X 1493–1496). -/
def base : Rim := ⟨(-1, -1), mem_sphere_zero_iff_norm.mpr (by norm_num [Prod.norm_def])⟩

/-- The reference corner has coordinates `(0,0)` (X 1493–1496). -/
@[simp] theorem coord_base : coord base = (0, 0) :=
  Prod.ext (Subtype.ext (by norm_num [coord, base])) (Subtype.ext (by norm_num [coord, base]))

/-- The square boundary and the usual circle are homeomorphic; no smooth
assertion is made at the corners (X 1489–1496). -/
def circleHomeomorph : Circle ≃ₜ Rim :=
  TauCeti.sphereHomeomorphOfFinrankEq (by simp)

end ExoticS4.RectangularCircle
