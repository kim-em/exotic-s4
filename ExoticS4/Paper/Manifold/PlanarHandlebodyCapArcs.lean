import ExoticS4.Paper.Manifold.PlanarHandlebodyCapSmooth

/-! # Explicit disjoint cap arcs between consecutive holes

For the direct construction at X 1489–1496, the real gaps between consecutive
unit holes give an explicit family of disjoint planar arcs. Lift them to both
curved caps with their actual height functions. This is a partial arc family,
not the full labelled triangulation required by the C7 pants decomposition.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff unitInterval
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- The straight planar arc across a unit gap between consecutive holes
(X 1489–1496). -/
def gapPoint {g : ℕ} (i : Fin (g - 1)) (t : I) : ℂ :=
  ((3 * (i.val : ℝ) + 4 + (t : ℝ) : ℝ) : ℂ)

private theorem gapPoint_mem {g : ℕ} (i : Fin (g - 1)) (t : I) :
    gapPoint i t ∈ Region g := by
  refine ⟨?_, fun j => ?_⟩
  case refine_2 =>
    rw [gapPoint, holeCenter, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      le_abs]
    by_cases h : i.val < j.val
    · exact Or.inr (by linarith [t.property.2,
        (show (i.val : ℝ) + 1 ≤ (j.val : ℝ) from by exact_mod_cast Nat.succ_le_of_lt h)])
    · exact Or.inl (by linarith [t.property.1,
        (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_not_gt h)])
  rw [gapPoint, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i.val, t.property.1]), outerRadius]
  linarith [t.property.2,
    (show (i.val : ℝ) + 2 ≤ (g : ℝ) from by exact_mod_cast (show i.val + 2 ≤ g by omega))]

/-- The actual closed planar gap arc with both endpoints retained
(X 1489–1496). -/
def gapPath {g : ℕ} (i : Fin (g - 1)) :
    Path (⟨gapPoint i 0, gapPoint_mem i 0⟩ : Region g)
      ⟨gapPoint i 1, gapPoint_mem i 1⟩ where
  toFun t := ⟨gapPoint i t, gapPoint_mem i t⟩
  continuous_toFun := by unfold gapPoint; fun_prop
  source' := rfl
  target' := rfl

/-- Every planar gap arc is injective (X 1489–1496). -/
theorem gapPath_injective {g : ℕ} (i : Fin (g - 1)) : Injective (gapPath i) := by
  exact fun s t h => Subtype.ext (add_left_cancel
    (show 3 * (i.val : ℝ) + 4 + (s : ℝ) = 3 * (i.val : ℝ) + 4 + (t : ℝ) from
      congrArg (fun z : Region g => z.val.re) h))

/-- The complete closed planar gap arcs are pairwise disjoint, including
all endpoints (X 1489–1496). -/
theorem gapPaths_disjoint {g : ℕ} :
    Pairwise fun i j : Fin (g - 1) => Disjoint (range (gapPath i)) (range (gapPath j)) := by
  exact fun i j hij => disjoint_left.mpr fun _ ⟨s, hs⟩ ⟨t, ht⟩ =>
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim
      (fun h => by linarith [s.property.2, t.property.1,
        (show (i.val : ℝ) + 1 ≤ (j.val : ℝ) from by exact_mod_cast Nat.succ_le_of_lt h),
        (show 3 * (i.val : ℝ) + 4 + (s : ℝ) = 3 * (j.val : ℝ) + 4 + (t : ℝ) from
          congrArg (fun z : Region g => z.val.re) (hs.trans ht.symm))])
      (fun h => by linarith [t.property.2, s.property.1,
        (show (j.val : ℝ) + 1 ≤ (i.val : ℝ) from by exact_mod_cast Nat.succ_le_of_lt h),
        (show 3 * (i.val : ℝ) + 4 + (s : ℝ) = 3 * (j.val : ℝ) + 4 + (t : ℝ) from
          congrArg (fun z : Region g => z.val.re) (hs.trans ht.symm))])

/-- The actual curved cap arc across a gap between consecutive holes
(X 1489–1496). -/
def capGapPath {g : ℕ} (top : Bool) (i : Fin (g - 1)) := capPath top (gapPath i)

/-- Every closed gap arc on either curved cap is embedded (X 1489–1496). -/
theorem capGapPath_isClosedEmbedding {g : ℕ} (top : Bool) (i : Fin (g - 1)) :
    IsClosedEmbedding (capGapPath top i) := by
  exact capPath_isClosedEmbedding top (gapPath i) (gapPath_injective i)

/-- All gap arcs on a fixed cap are simultaneously disjoint
(X 1489–1496). -/
theorem capGapPaths_disjoint {g : ℕ} (top : Bool) :
    Pairwise fun i j : Fin (g - 1) =>
      Disjoint (range (capGapPath top i)) (range (capGapPath top j)) := by
  exact fun i j hij => (capPaths_disjoint_iff top (gapPath i) (gapPath j)).mpr
    (gapPaths_disjoint hij)

/-- Top and bottom gap arcs are disjoint for all hole indices, even when
their planar projections agree (X 1489–1496). -/
theorem capGapPaths_opposite_disjoint {g : ℕ} (i j : Fin (g - 1)) :
    Disjoint (range (capGapPath true i)) (range (capGapPath false j)) := by
  exact (capGraphs_disjoint g).mono
    (range_comp_subset_range (gapPath i) (capGraph g true))
    (range_comp_subset_range (gapPath j) (capGraph g false))

/-- The two actual holes adjacent to a planar gap (X 1489–1496). -/
def gapHole {g : ℕ} (i : Fin (g - 1)) (right : Bool) : Fin g :=
  ⟨i.val + if right then 1 else 0, by cases right <;> simp <;> omega⟩

/-- The planar gap endpoints lie at the prescribed angles on the two
adjacent circular walls (X 1489–1496). -/
theorem gapPoint_end {g : ℕ} (i : Fin (g - 1)) (right : Bool) :
    gapPoint i (if right then 1 else 0) =
      wallPoint (some (gapHole i right)) (if right then -1 else 1) := by
  cases right <;> simp [gapPoint, gapHole, wallPoint, wallCenter, wallRadius, holeCenter] <;> ring

/-- Both ends of every lifted gap arc meet their actual cap-wall junction
circles with the exact angular parameters (X 1489–1496). -/
theorem capGapPath_end {g : ℕ} (top : Bool) (i : Fin (g - 1)) (right : Bool) :
    capGapPath top i (if right then 1 else 0) =
      wallJunction (some (gapHole i right)) top (if right then -1 else 1) := by
  exact capGraph_wallJunction top (gapPath i (if right then 1 else 0))
    (some (gapHole i right)) (if right then -1 else 1) (gapPoint_end i right)

/-- Except for its two endpoints, each gap arc lies strictly inside the
planar region (X 1489–1496). -/
theorem gapPoint_planar_pos {g : ℕ} (i : Fin (g - 1)) (t : I)
    (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) : 0 < planar g (gapPoint i t) := by
  refine lt_of_le_of_ne ((planar_nonneg g _).mpr (gapPoint_mem i t)) ?_
  intro hp
  rcases (planar_zero_iff g _).mp hp.symm with ho | ⟨j, hj⟩
  case inr =>
    rw [gapPoint, holeCenter, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_eq (zero_le_one : (0 : ℝ) ≤ 1)] at hj
    by_cases h : i.val < j.val
    · rcases hj with hj | hj <;> linarith [ht.2,
        (show (i.val : ℝ) + 1 ≤ (j.val : ℝ) from by exact_mod_cast Nat.succ_le_of_lt h)]
    · rcases hj with hj | hj <;> linarith [ht.1,
        (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_not_gt h)]
  rw [gapPoint, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i.val, t.property.1]), outerRadius] at ho
  linarith [ht.2,
    (show (i.val : ℝ) + 2 ≤ (g : ℝ) from by exact_mod_cast (show i.val + 2 ≤ g by omega))]

/-- The open parameter interval of a gap arc (X 1489–1496). -/
def gapParameter : TopologicalSpace.Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩

/-- The gap arc restricted to the open planar interior (X 1489–1496). -/
def gapInteriorPoint {g : ℕ} (i : Fin (g - 1)) (t : gapParameter) : planarInterior g :=
  ⟨gapPoint i ⟨t.val, t.property.1.le, t.property.2.le⟩,
    gapPoint_planar_pos i ⟨t.val, t.property.1.le, t.property.2.le⟩ t.property⟩

/-- Each open planar gap arc is smooth, with its original affine parameter
(X 1489–1496). -/
theorem gapInteriorPoint_smooth {g : ℕ} (i : Fin (g - 1)) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (gapInteriorPoint i) := by
  exact (TauCeti.ContMDiff.subtypeVal_comp_iff (planarInterior g) _).mp
    (show ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞
      (fun t : gapParameter => (gapInteriorPoint i t).val) from by
        exact Complex.ofRealCLM.contDiff.contMDiff.comp
          (contMDiff_const.add contMDiff_subtypeVal))

/-- Each explicit cap gap arc is smooth in the intrinsic boundary atlas
at all parameters strictly between its endpoints (X 1489–1496). -/
theorem capGapPath_interior_smooth {g : ℕ} (top : Bool) (i : Fin (g - 1)) :
    ContMDiff 𝓘(ℝ) (𝓡 2) ∞
      (fun t : gapParameter => capGapPath top i ⟨t.val, t.property.1.le, t.property.2.le⟩) := by
  exact (capInteriorGraph_smooth g top).comp (gapInteriorPoint_smooth i)

end ExoticS4.KnotBar.PlanarHandlebody
