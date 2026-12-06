/-
The lower hemisphere of the independent-rounding example as an elementary
birth in oriented Morse coordinates (F l.582–586, 692–698).
-/
module

public import ExoticS4.Lib.Movie.LiftedCylinderEnds
public import ExoticS4.Lib.Movie.MorseModel

/-!
# Morse coordinates at the rounding birth

The lower hemisphere is the graph of the standard cup after increasing
reparametrization of height. The two defining maps agree off the sheet
after the rotation of the ordered normal plane.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.OrderedCutCylinder

open scoped ContDiff

/-- Write the spatial coordinates as the standard Morse plane and external
normal, and set the birth time to zero (F l.582–586, 692–698). -/
def sphereBirthCoord (p : (ℝ × ℝ × ℝ) × ℝ) : MorseModel.Ambient :=
  (1 - p.2 ^ 2, (p.1.1, p.1.2.1), p.1.2.2)

/-- The ambient change of coordinates is smooth (F l.582–586). -/
theorem sphereBirthCoord_smooth : ContDiff ℝ ∞ sphereBirthCoord := by
  fun_prop [sphereBirthCoord]

/-- The normal rotation sends the two full sphere coordinates to the
ordered normals of the elementary birth, also at off-sheet points
(F l.582–586, 692–698). -/
theorem sphereBirthCoord_normal (p : (ℝ × ℝ × ℝ) × ℝ) :
    MorseModel.normal .birth (sphereBirthCoord p) =
      WithLp.toLp 2 ![-roundingSphere.f p 1, roundingSphere.f p 0] := by
  ext i
  fin_cases i
  · exact show 1 - p.2 ^ 2 - (p.1.1 ^ 2 + p.1.2.1 ^ 2) =
        -(p.1.1 ^ 2 + p.1.2.1 ^ 2 + p.2 ^ 2 - 1) from by ring
  · rfl

/-- Increasing the old height strictly increases the birth height through
the entire lower hemisphere (F l.582–586, 692–698). -/
theorem sphereBirthHeight_mono : StrictMonoOn (fun t : ℝ => 1 - t ^ 2) (Set.Iic 0) :=
  fun a ha b hb hab =>
    show 1 - a ^ 2 < 1 - b ^ 2 from by
      nlinarith [mul_pos (sub_pos.mpr hab) (neg_pos.mpr (add_neg_of_neg_of_nonpos
        (lt_of_lt_of_le hab hb) hb))]

/-- In the open chart about the birth the inverse chooses the negative
height, namely the lower hemisphere (F l.582–586, 692–698). -/
def sphereBirthInverse (p : MorseModel.Ambient) : (ℝ × ℝ × ℝ) × ℝ :=
  ((p.2.1.1, p.2.1.2, p.2.2), -Real.sqrt (1 - p.1))

/-- The inverse is smooth throughout the open birth chart (F l.582–586). -/
theorem sphereBirthInverse_smooth :
    ContDiffOn ℝ ∞ sphereBirthInverse {p : MorseModel.Ambient | p.1 < 1} :=
  (show ContDiffOn ℝ ∞ (fun p : MorseModel.Ambient => (p.2.1.1, p.2.1.2, p.2.2)) _
    from by fun_prop).prodMk
      (((contDiffOn_const.sub contDiffOn_fst).sqrt fun _ h => (sub_pos.mpr h).ne').neg)

/-- In the open lower interval, changing height and changing back
recover the complete ambient point (F l.582–586, 692–698). -/
theorem sphereBirthInverse_left {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p.2 < 0) :
    sphereBirthInverse (sphereBirthCoord p) = p :=
  Prod.ext rfl (show -Real.sqrt (1 - (1 - p.2 ^ 2)) = p.2 from by
    rw [sub_sub_cancel, Real.sqrt_sq_eq_abs, abs_of_neg hp, neg_neg])

/-- The negative square-root coordinate is inverse throughout the open
birth chart (F l.582–586, 692–698). -/
theorem sphereBirthInverse_right {p : MorseModel.Ambient} (hp : p.1 < 1) :
    sphereBirthCoord (sphereBirthInverse p) = p :=
  Prod.ext (show 1 - (-Real.sqrt (1 - p.1)) ^ 2 = p.1 from by
    rw [neg_sq, Real.sq_sqrt (sub_nonneg.mpr hp.le), sub_sub_cancel]) rfl

/-- The lower normal-zero carrier is the graph of the standard Morse birth
whenever the sphere lies in the strip (F l.582–586, 692–698). -/
theorem roundingSphere_mem_iff_birth (p : (ℝ × ℝ × ℝ) × ℝ) :
    p ∈ roundingSphere.carrier ↔ MorseModel.normal .birth (sphereBirthCoord p) = 0 :=
  (show (p.1.2.2 = 0 ∧ p.1.1 ^ 2 + p.1.2.1 ^ 2 + p.2 ^ 2 = 1) ↔
      (1 - p.2 ^ 2 = p.1.1 ^ 2 + p.1.2.1 ^ 2 ∧ p.1.2.2 = 0) from
    ⟨fun h => ⟨by linarith only [h.2], h.1⟩, fun h => ⟨h.2, by linarith only [h.1]⟩⟩).trans
      (MorseModel.normal_eq_zero_iff .birth (sphereBirthCoord p)).symm

end ExoticS4.Movie.OrderedCutCylinder
