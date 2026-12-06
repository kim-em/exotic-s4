module

public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Test cases for signed excision

The collar tests use one strand or one moving center (F l.319–324, 378–426).
The lift equations use longitude and meridian on a Heegaard torus (F l.220–228,
943–947). The two-end disk tests compute triple and fourfold Toda residues
(F l.213–219, 245–247, 561–576, 1201–1212). Two moving centers force a
section over their parameter triangle to use three levels (F l.399–426).
See `blueprint/spikes/RT-F11.md` for the geometric identifications.
-/

@[expose] public section

namespace ExoticS4.Spikes.SignedExcisionAudit

/-- Horizontal displacement of a smooth family of product germs, F l.319–324.
The second coordinate of the argument is the height, the first is time. -/
noncomputable def collarDisplacement (p : ℝ × ℝ) : ℝ :=
  p.1 * expNegInvGlue (p.2 - p.1)

/-- F l.319–324. The counterexample is jointly smooth in time and height. -/
theorem collarDisplacement_smooth : ContDiff ℝ (⊤ : ℕ∞) collarDisplacement :=
  contDiff_fst.mul (expNegInvGlue.contDiff.comp (contDiff_snd.sub contDiff_fst))

/-- F l.319–324. At positive time the graph agrees with the product
exactly through height t. At time zero the displacement vanishes identically. -/
theorem collarDisplacement_eq_zero {t z : ℝ} (ht : 0 < t) :
    collarDisplacement (t, z) = 0 ↔ z ≤ t := by
  simp [collarDisplacement, ht.ne']

open scoped Topology

/-- F l.319–324, 405–408. A right-continuous choice of exact product
widths for this graph has nonpositive initial width. The endpoint of a
product interval has zero displacement by continuity of the graph. -/
theorem collarWidth_limit (w : ℝ → ℝ) (hw : ContinuousWithinAt w (Set.Ioi 0) 0)
    (hgraph : ∀ᶠ t in 𝓝[>] (0 : ℝ), collarDisplacement (t, w t) = 0) : w 0 ≤ 0 :=
  le_of_tendsto_of_tendsto hw continuousWithinAt_id
    (((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and hgraph).mono
      fun _ ⟨ht, hz⟩ => (collarDisplacement_eq_zero ht).mp hz)

/-- The strict width pullback of F l.319–324 on the test interval. The
coordinates are time and positive width, with the subspace topology. -/
abbrev WidthPoint :=
  {p : ℝ × ℝ // p.1 ∈ Set.Icc 0 (1 / 4) ∧ p.2 ∈ Set.Ioo 0 (1 / 2) ∧
    (p.1 = 0 ∨ p.2 ≤ p.1)}

/-- F l.319–324, 405–408. The entire initial fiber is clopen in the
strict pullback: it is also the locus where width is greater than time. -/
theorem widthPoint_initial_isClopen : IsClopen {p : WidthPoint | p.val.1 = 0} :=
  let ht : Continuous (fun p : WidthPoint => p.val.1) := continuous_fst.comp continuous_subtypeVal
  let hw : Continuous (fun p : WidthPoint => p.val.2) := continuous_snd.comp continuous_subtypeVal
  let he : {p : WidthPoint | p.val.1 = 0} = {p | p.val.1 < p.val.2} :=
    Set.ext fun p => ⟨fun h => lt_of_eq_of_lt h p.property.2.1.1,
      fun h => p.property.2.2.resolve_right (not_le.mpr h)⟩
  ⟨isClosed_eq ht continuous_const, (congrArg IsOpen he).mpr (isOpen_lt ht hw)⟩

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

/-- F l.659–686. On three normalized bar directions of lengths i,j,k, the
short path swaps j,k and then moves i past both. The long path performs the
three individual swaps. Both orient every summand in the same way. -/
theorem threeSeam_pentagon_sign (i j k : ℕ) :
    (-1 : ℤ) ^ (j * k) * (-1) ^ (i * (k + j)) =
      (-1) ^ (i * j) * (-1) ^ (i * k) * (-1) ^ (j * k) := by
  simp only [Nat.mul_add, pow_add, mul_comm, mul_assoc]

/-- F l.561–576, 664–686. In the length-three dot complex, the nullhomotopy
of the triple composite lifts the preceding nullhomotopy across a second dot.
Every resulting fourfold bracket value has scalar part one. -/
theorem fourfoldDot_residue {k : Type*} [CommRing k] (s u v : DualNumber k)
    (hs : ε * s = ε) (hu : ε * u = s * ε) : (u - v * ε).fst = 1 :=
  dotCone_residue u v (hu.trans ((mul_comm s ε).trans hs))

/-- F l.378–385, 399–426. The first two gap lengths between two ordered
input heights. The last gap has length one minus their sum. -/
def gapTriangle : Set (ℝ × ℝ) :=
  (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 1) ∩ {p | p.1 + p.2 ≤ 1}

private theorem gapTriangle_fixedPoint (f : C(gapTriangle, gapTriangle)) :
    ∃ p, Function.IsFixedPt f p :=
  TauCeti.brouwerFixedPoint_compactConvex (C := gapTriangle)
    ((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    (((convex_Icc _ _).prod (convex_Icc _ _)).inter
      (convex_halfSpace_le IsLinearMap.isLinearMap_add 1))
    ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, by norm_num⟩ f

private def rotateGaps : C(gapTriangle, gapTriangle) where
  toFun p :=
    let a := p.val.1
    let b := p.val.2
    have ha : 0 ≤ a := p.property.1.1.1
    have hb : 0 ≤ b := p.property.1.2.1
    have hab : a + b ≤ 1 := p.property.2
    ⟨(b, 1 - (a + b)), ⟨p.property.1.2, sub_nonneg.mpr hab, by linarith⟩,
      show b + (1 - (a + b)) ≤ 1 by linarith⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_snd.comp continuous_subtypeVal).prodMk (continuous_const.sub
      ((continuous_fst.add continuous_snd).comp continuous_subtypeVal))) _

/-- F l.399–426. Any continuous distribution of cut weights among the three
gaps, assigning zero to a vanished gap, uses all three at some parameter.
The triangle coordinates give the first two weights, with the third implicit. -/
theorem threeGaps_necessary (w : C(gapTriangle, gapTriangle))
    (h₀ : ∀ p, p.val.1 = 0 → (w p).val.1 = 0)
    (h₁ : ∀ p, p.val.2 = 0 → (w p).val.2 = 0)
    (h₂ : ∀ p, p.val.1 + p.val.2 = 1 → (w p).val.1 + (w p).val.2 = 1) :
    ∃ p, 0 < (w p).val.1 ∧ 0 < (w p).val.2 ∧ (w p).val.1 + (w p).val.2 < 1 :=
  let ⟨p, hp⟩ := gapTriangle_fixedPoint (rotateGaps.comp w)
  have hx : (w p).val.2 = p.val.1 := congrArg (fun q : gapTriangle => q.val.1) hp
  have hy : 1 - ((w p).val.1 + (w p).val.2) = p.val.2 :=
    congrArg (fun q : gapTriangle => q.val.2) hp
  have ha : 0 ≤ (w p).val.1 := (w p).property.1.1.1
  have hb : 0 ≤ (w p).val.2 := (w p).property.1.2.1
  have hab : (w p).val.1 + (w p).val.2 ≤ 1 := (w p).property.2
  have e₀ := h₀ p
  have e₁ := h₁ p
  have e₂ := h₂ p
  ⟨p, by grind⟩

end ExoticS4.Spikes.SignedExcisionAudit
