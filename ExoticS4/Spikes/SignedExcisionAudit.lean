module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

/-!
# Test cases for signed excision

For the test of F l.220–228, 254–266 and 943–947 in
`blueprint/spikes/RT-F11.md`, the boundary coordinates are longitude, meridian.
The two solid tori restrict changes of lift to (a,0) and (b,-n*b).
The second test checks the secondary composite of the dot cone over the disk with
two ends (F l.213–219, 245–247, 571–574 and 1201–1212).
-/

@[expose] public section

namespace ExoticS4.Spikes.SignedExcisionAudit

/-- F l.399–426. When a single genuine input center runs through the whole
collar, every continuous choice of one interior level hits the center. -/
theorem movingCenter_hitsLevel (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (-1) 1))
    (h : Set.MapsTo f (Set.Icc (-1) 1) (Set.Ioo (-1) 1)) :
    ∃ t ∈ Set.Icc (-1 : ℝ) 1, f t = t :=
  exists_mem_Icc_isFixedPt hf (by norm_num) (h (Set.left_mem_Icc.mpr (by norm_num))).1.le
    (h (Set.right_mem_Icc.mpr (by norm_num))).2.le

/-- F l.399–426. The weight on the lower of the two levels in the realized
section of the moving-center example, in a collar normalized to (-1,1). -/
noncomputable def lowerWeight (t : ℝ) : ℝ :=
  max 0 (min 1 (2 * t + 1 / 2))

/-- F l.399–426. The two weights are barycentric coordinates. -/
theorem lowerWeight_mem (t : ℝ) : lowerWeight t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

/-- F l.399–426. At a collision with either vertex its weight is zero,
so the realized section only uses admissible levels. -/
theorem weight_at_collisions :
    lowerWeight (-(1 / 2)) = 0 ∧ 1 - lowerWeight (1 / 2) = 0 := by
  norm_num [lowerWeight]

/-- F l.227–228, 943–947. The seam mismatch can be absorbed by changes of lift
on both sides exactly when its meridional coordinate vanishes modulo the slope. -/
theorem seamMatch_iff (n u v : ℤ) :
    (∃ a b : ℤ, a - b = u ∧ n * b = v) ↔ n ∣ v :=
  ⟨fun ⟨_, b, _, h⟩ => ⟨b, h.symm⟩,
    fun ⟨b, h⟩ => ⟨u + b, b, by omega, h.symm⟩⟩

/-- F l.254–266, 943–947. A single core fails the integral matching test in
the slope-two Heegaard splitting, although both absolute restrictions lift. -/
theorem oneCore_noMatch : ¬ ∃ a b : ℤ, a - b = 0 ∧ 2 * b = 1 := by
  omega

open scoped DualNumber

/-- F l.571–574. Writing the two nullhomotopies of the cone triangle as
multipliers s and t, the scalar part of their secondary composite is one. -/
theorem dotCone_residue {k : Type*} [CommRing k] (s t : DualNumber k)
    (hs : ε * s = ε) : (s - t * ε).fst = 1 := by
  simpa [DualNumber.snd_mul] using congrArg TrivSqZeroExt.snd hs

end ExoticS4.Spikes.SignedExcisionAudit
