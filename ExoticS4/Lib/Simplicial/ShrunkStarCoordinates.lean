import ExoticS4.Lib.Simplicial.ShrunkStar

/-!
# Barycentric inequalities for shrunken stars

The closed disks used for the C7 exterior at X 1489–1496 are exactly the
regions where one original barycentric coordinate is at least `3/4`.
-/

open AbstractSimplicialComplex PreAbstractSimplicialComplex Set

noncomputable section
namespace ExoticS4.FiniteSimplicial

variable {ι : Type*} [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι)

private def expandCoordinates (x : Realization K) : ι →₀ ℝ :=
  (4 : ℝ) • x.val - Finsupp.single v 3

private theorem expandCoordinates_apply (x : Realization K) (w : ι) :
    expandCoordinates K v x w = 4 * x.val w - if v = w then 3 else 0 := by
  simp [expandCoordinates, Finsupp.single_apply]

omit [DecidableEq ι] in
private theorem expandCoordinates_nonneg (x : Realization K) (hx : 3 / 4 ≤ x.val v)
    (w : ι) : 0 ≤ expandCoordinates K v x w := by
  classical
  exact if h : v = w then by
    simpa [expandCoordinates_apply, ← h] using
      (show 0 ≤ 4 * x.val v - 3 by linarith)
  else by
    simpa [expandCoordinates_apply, h] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Realization.nonneg K x w)

omit [DecidableEq ι] in
private theorem expandCoordinates_sum (x : Realization K) :
    (expandCoordinates K v x).sum (fun _ r => r) = 1 := by
  norm_num [expandCoordinates, Finsupp.sum_sub_index, Finsupp.sum_smul_index,
    ← Finsupp.mul_sum]

omit [DecidableEq ι] in
private theorem expandCoordinates_support (x : Realization K) (hx : 3 / 4 ≤ x.val v) :
    (expandCoordinates K v x).support ⊆ x.val.support := by
  classical
  exact Finsupp.support_sub.trans (Finset.union_subset Finsupp.support_smul
    (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr
      (Finsupp.mem_support_iff.mpr (ne_of_gt
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) hx))))))

private def expandStar (x : Realization K) (hx : 3 / 4 ≤ x.val v) :
    K.closedStarRealization {v} :=
  let y : Realization K := ⟨expandCoordinates K v x, mem_realization_iff.mpr
    ⟨x.val.support, support_mem K x, by simpa only [Finset.coe_image] using
      (mem_standardSimplex_iff.mpr ⟨expandCoordinates_nonneg K v x hx,
        expandCoordinates_sum K v x, expandCoordinates_support K v x hx⟩)⟩⟩
  ⟨y, K.mem_closedStarRealization_iff.mpr
    (K.isRelLowerSet_faces.mem_of_le (support_mem K x)
      (Finset.union_subset (expandCoordinates_support K v x hx)
        (Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr
          (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) hx)))))
      ((Finset.singleton_nonempty v).mono Finset.subset_union_right))⟩

private theorem shrinkStar_expandStar (x : Realization K) (hx : 3 / 4 ≤ x.val v) :
    shrinkStar K v (expandStar K v x hx) = x := by
  exact Subtype.ext (Finsupp.ext fun w => by
    simp only [shrinkStar_apply, expandStar, expandCoordinates_apply]
    grind)

/-- The shrunken closed star is exactly one barycentric superlevel set
(X 1489–1496). -/
theorem mem_shrunkStar_iff (x : Realization K) :
    x ∈ shrunkStar K v ↔ 3 / 4 ≤ x.val v :=
  ⟨fun ⟨y, hy⟩ => hy ▸ shrinkStar_self K v y,
    fun hx => ⟨expandStar K v x hx, shrinkStar_expandStar K v x hx⟩⟩

/-- The strict barycentric inequality gives interior points of the disk
(X 1489–1496). -/
theorem strict_subset_interior_shrunkStar :
    {x : Realization K | 3 / 4 < x.val v} ⊆ interior (shrunkStar K v) :=
  interior_maximal (fun _ hx => (mem_shrunkStar_iff K v _).mpr hx.le)
    (isOpen_lt continuous_const ((continuous_apply v).comp (continuous_realization_coe K)))

end ExoticS4.FiniteSimplicial
