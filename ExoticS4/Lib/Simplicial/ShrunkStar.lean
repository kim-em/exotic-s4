import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Link

/-!
# Closed vertex stars shrunk inside their open stars

For the closed face disks needed at X 1489–1496, use the affine contraction
`x ↦ x/4 + 3v/4` on a finite closed vertex star. These are topological
parametrizations in simplicial coordinates; no smoothness is asserted.
-/

open AbstractSimplicialComplex PreAbstractSimplicialComplex Set

noncomputable section
namespace ExoticS4.FiniteSimplicial

variable {ι : Type*} [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι)

/-- Affine contraction of a closed vertex star, retaining its entire link
(X 1489–1496). -/
def shrinkStar (x : K.closedStarRealization {v}) : Realization K :=
  ⟨(1 - (3 / 4 : ℝ)) • x.val.val + (3 / 4 : ℝ) • Finsupp.single v 1,
    mem_realization_iff.mpr ⟨insert v x.val.val.support,
      by simpa [Finset.union_comm] using (K.mem_closedStarRealization_iff).mp x.property,
      by simpa only [Finset.coe_image, carrier] using StandardSimplex.smul_add_single_mem
          ⟨x.val.val, mem_convexHull_carrier K x.val⟩ v ⟨3 / 4, by norm_num⟩⟩⟩

/-- Coordinates of the contraction (X 1489–1496). -/
theorem shrinkStar_apply (x : K.closedStarRealization {v}) (w : ι) :
    (shrinkStar K v x).val w = x.val.val w / 4 + if v = w then 3 / 4 else 0 := by
  norm_num [shrinkStar, Finsupp.single_apply, div_eq_mul_inv, mul_comm]

/-- Shrinking retains the full closed star, including its boundary (X 1489–1496). -/
theorem shrinkStar_injective : Function.Injective (shrinkStar K v) :=
  fun x y h => Subtype.ext (Subtype.ext (Finsupp.ext fun w => by
    linarith [congrArg (fun z : Realization K => z.val w) h,
      shrinkStar_apply K v x w, shrinkStar_apply K v y w]))

/-- The affine contraction is continuous in the weak realization topology
for a finite vertex set (X 1489–1496). -/
theorem continuous_shrinkStar [Finite ι] : Continuous (shrinkStar K v) :=
  (K.isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding.isInducing.continuous_iff.mpr
    (continuous_pi fun w =>
      (((((continuous_apply w).comp ((continuous_realization_coe K).comp
        continuous_subtypeVal)).div_const 4).add continuous_const).congr
          fun x => (shrinkStar_apply K v x w).symm))

/-- The shrunken closed star as a subset of the original realization
(X 1489–1496). -/
def shrunkStar : Set (Realization K) := range (shrinkStar K v)

/-- The shrunken star retains a closed embedding of its full domain
(X 1489–1496). -/
theorem isClosedEmbedding_shrinkStar [Finite ι] :
    Topology.IsClosedEmbedding (shrinkStar K v) :=
  letI : CompactSpace (K.closedStarRealization {v}) :=
    isCompact_iff_compactSpace.mp (K.isCompact_closedStarRealization (Set.toFinite _))
  (continuous_shrinkStar K v).isClosedEmbedding (shrinkStar_injective K v)

/-- The original closed star parametrizes the entire shrunken star,
including the link (X 1489–1496). -/
def shrinkStarHomeomorph [Finite ι] : K.closedStarRealization {v} ≃ₜ shrunkStar K v :=
  (isClosedEmbedding_shrinkStar K v).isEmbedding.toHomeomorph

/-- Shrunken stars are compact, rather than open faces (X 1489–1496). -/
theorem isCompact_shrunkStar [Finite ι] : IsCompact (shrunkStar K v) :=
  letI : CompactSpace (K.closedStarRealization {v}) :=
    isCompact_iff_compactSpace.mp (K.isCompact_closedStarRealization (Set.toFinite _))
  isCompact_range (continuous_shrinkStar K v)

/-- The distinguished coordinate is at least three quarters (X 1489–1496). -/
theorem shrinkStar_self (x : K.closedStarRealization {v}) :
    3 / 4 ≤ (shrinkStar K v x).val v := by
  linarith [show (shrinkStar K v x).val v = x.val.val v / 4 + 3 / 4 from
    by simpa using shrinkStar_apply K v x v, Realization.nonneg K x.val v]

/-- Every other coordinate is at most one quarter (X 1489–1496). -/
theorem shrinkStar_other (x : K.closedStarRealization {v}) {w : ι} (hw : v ≠ w) :
    (shrinkStar K v x).val w ≤ 1 / 4 := by
  linarith [show (shrinkStar K v x).val w = x.val.val w / 4 from
    by simpa [hw] using shrinkStar_apply K v x w, Realization.le_one K x.val w]

/-- The closed sets lie strictly inside the corresponding open stars
(X 1489–1496). -/
theorem shrunkStar_subset_openStar : shrunkStar K v ⊆ K.openStarRealization v :=
  fun _ ⟨x, hx⟩ => hx ▸ lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) (shrinkStar_self K v x)

/-- Shrunken closed stars at distinct vertices are disjoint (X 1489–1496). -/
theorem pairwise_disjoint_shrunkStar : Pairwise (fun v w : ι =>
    Disjoint (shrunkStar K v) (shrunkStar K w)) :=
  fun v w hvw => Set.disjoint_left.mpr fun y ⟨a, ha⟩ ⟨b, hb⟩ => by
    linarith [shrinkStar_other K v a hvw, shrinkStar_self K w b,
      congrArg (fun z : Realization K => z.val w) ha,
      congrArg (fun z : Realization K => z.val w) hb]

/-- The apex coordinate uniquely exceeds all other coordinates in a
shrunken star (X 1489–1496). -/
theorem shrinkStar_strict_max (x : K.closedStarRealization {v}) {w : ι} (hw : v ≠ w) :
    (shrinkStar K v x).val w < (shrinkStar K v x).val v := by
  linarith [shrinkStar_other K v x hw, shrinkStar_self K v x]

/-- The distinguished coordinate is maximal (X 1489–1496). -/
theorem shrinkStar_le_self (x : K.closedStarRealization {v}) (w : ι) :
    (shrinkStar K v x).val w ≤ (shrinkStar K v x).val v :=
  if h : w = v then le_of_eq (congrArg (fun u => (shrinkStar K v x).val u) h)
  else (shrinkStar_strict_max K v x (Ne.symm h)).le

/-- The unique maximal coordinate is precisely the labelled vertex
(X 1489–1496). -/
theorem shrinkStar_max_iff (x : K.closedStarRealization {v}) (w : ι) :
    (∀ u, (shrinkStar K v x).val u ≤ (shrinkStar K v x).val w) ↔ w = v :=
  ⟨fun h => Classical.byContradiction fun hw =>
    (not_lt_of_ge (h v)) (shrinkStar_strict_max K v x (Ne.symm hw)),
    fun h u => (shrinkStar_le_self K v x u).trans_eq
      (congrArg (fun u => (shrinkStar K v x).val u) h.symm)⟩

/-- The distinguished vertex remains fixed by contraction (X 1489–1496). -/
@[simp] theorem shrinkStar_apex : shrinkStar K v (starApex K v) = vertex K v := by
  norm_num [shrinkStar, ← add_smul]

end ExoticS4.FiniteSimplicial
