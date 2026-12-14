module

public import ExoticS4.Lib.Movie.FoamSaddlePatches

/-!
# Rectangular coordinates on the four saddle pieces

The coordinate maps are continuous bijections on compact pieces, so
their inverses are continuous. The proof covers the complete branch,
including its chronological end, both vertical sides and its two
central arms (BHPW Figure 1, l.458–487, l.597–627).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamSaddleModel

open ExoticS4.Gl2.Blanchet Set Function Topology

/-- The same compact coordinate rectangle for all four pieces
(BHPW l.597–620). -/
def patchRectangle : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc 0 1

/-- Difference and normalized distance from the critical height
(BHPW l.597–620). -/
def patchCoordinates (upper negative : Bool) (z : DiskPlane × ℝ) : ℝ × ℝ :=
  (patchDifference upper negative z.1, 2 * endSign upper * (z.2 - 1 / 2))

/-- The entire branch maps to the entire closed parameter rectangle
(BHPW l.597–620). -/
theorem patchCoordinates_mem {upper negative : Bool} {z : DiskPlane × ℝ}
    (hz : z ∈ patch upper negative) :
    patchCoordinates upper negative z ∈ patchRectangle := by
  have hu := patchDifference_sq_le_one hz
  have ht := hz.1.2.2
  have hh := hz.2.1
  change _ ∈ Icc (-1) 1 ∧ _ ∈ Icc 0 1
  exact ⟨⟨by change -1 ≤ patchDifference upper negative z.1; nlinarith,
    by change patchDifference upper negative z.1 ≤ 1; nlinarith⟩,
    ⟨by dsimp [patchCoordinates]; linarith,
    by cases upper <;> dsimp [patchCoordinates, endSign] at * <;> linarith [ht.1, ht.2]⟩⟩

/-- Continuity on the whole ambient space precedes restriction to each
compact branch (BHPW l.597–620). -/
theorem continuous_patchCoordinates (upper negative : Bool) :
    Continuous (patchCoordinates upper negative) := by
  exact (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
    continuous_fst).sub (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_fst)))).prodMk
        (continuous_const.mul (continuous_snd.sub continuous_const))

/-- The coordinate map restricted to the complete compact piece
(BHPW l.597–620). -/
def patchCoordinateMap (upper negative : Bool) :
    ↥(patch upper negative) → ↥patchRectangle :=
  fun z => ⟨patchCoordinates upper negative z, patchCoordinates_mem z.property⟩

/-- Coordinates do not identify distinct points, even at the middle
axes or the stationary vertical sides (BHPW l.597–620). -/
theorem injective_patchCoordinateMap (upper negative : Bool) :
    Injective (patchCoordinateMap upper negative) := by
  intro z w he
  have hh := congrArg (fun q : ↥patchRectangle => q.val.2) he
  have ht : z.val.2 = w.val.2 := by
    cases upper <;> dsimp [patchCoordinateMap, patchCoordinates, endSign] at hh <;> linarith
  exact Subtype.ext (Prod.ext (patchDifference_injective z.property.2.1 z.property.1.1
    (ht.symm ▸ w.property.1.1) z.property.2.2 w.property.2.2
      (congrArg (fun q : ↥patchRectangle => q.val.1) he)) ht)

/-- Every point of the closed rectangle has a geometric preimage on the
specified branch (BHPW l.597–620). -/
theorem surjective_patchCoordinateMap (upper negative : Bool) :
    Surjective (patchCoordinateMap upper negative) := by
  intro q
  let t := (1 + endSign upper * q.val.2) / 2
  have ht : 0 ≤ endSign upper * (t - 1 / 2) := by
    cases upper <;> dsimp [t, endSign] <;> linarith [q.property.2.1]
  obtain ⟨p, hp, he, hs, hu⟩ := exists_patchPoint upper negative ht
    (show q.val.1 ^ 2 ≤ 1 by nlinarith [q.property.1.1, q.property.1.2])
  have hti : t ∈ Icc (0 : ℝ) 1 := by
    cases upper <;> dsimp [t, endSign] <;> constructor <;> linarith [q.property.2.1, q.property.2.2]
  refine ⟨⟨(p, t), ⟨⟨he, hp, hti⟩, ht, hs⟩⟩, Subtype.ext (Prod.ext hu ?_)⟩
  cases upper <;> dsimp [patchCoordinateMap, patchCoordinates, t, endSign] <;> ring

/-- Each complete closed branch is homeomorphic to a rectangle. This
constructs the four geometric pieces; it does not assign a genus to an
unspecified surface (BHPW l.458–487, 597–620). -/
def patchHomeomorph (upper negative : Bool) :
    ↥(patch upper negative) ≃ₜ ↥patchRectangle :=
  letI : CompactSpace ↥(patch upper negative) :=
    isCompact_iff_compactSpace.mp (isCompact_patch upper negative)
  (((continuous_patchCoordinates upper negative).comp continuous_subtypeVal).subtype_mk
    (fun z => patchCoordinates_mem z.property)).isClosedEmbedding
      (injective_patchCoordinateMap upper negative) |>.isEmbedding.toHomeomorphOfSurjective
        (surjective_patchCoordinateMap upper negative)

/-- The homeomorphism retains the actual signed difference and height
coordinates (BHPW l.597–620). -/
theorem patchHomeomorph_apply (upper negative : Bool) (z : ↥(patch upper negative)) :
    (patchHomeomorph upper negative z).val = patchCoordinates upper negative z := rfl

end ExoticS4.Movie.FoamSaddleModel
