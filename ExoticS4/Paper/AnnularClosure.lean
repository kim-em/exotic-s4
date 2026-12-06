module

public import ExoticS4.Paper.AnnularComparisonAssembly

/-!
# Meridional closure and the annular existence theorem

Constructing the common marked geometry supplies the remaining C9
existence step (X 1752–1765, 4202–4222, 4294–4302).
-/

@[expose] public noncomputable section

namespace ExoticS4

/-- **Construct node C9** (X, Sections 4 and 7): a single geometric gluing and
annular theory supplies both the annular realization and the meridional cut comparison.
The existential quantifier permits constructing the signed disk data and this comparison
together (F l.237–266). -/
theorem exists_annularComparison (k : Type) [Field k] [CharZero k] :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) := by
  suffices h : Nonempty (AnnularComparisonGeometry.{0, 1} k) from
    h.elim AnnularComparisonGeometry.exists_comparison
  -- Common small geometric perfect category, calibrated cut, placed heart and radial data.
  sorry

/-- The standalone annular existence assertion follows by forgetting the disk cut of
the same construction (X, Sections 4 and 7). -/
theorem exists_annularTheory (k : Type) [Field k] [CharZero k] :
    Nonempty (AnnularTheory k) :=
  let ⟨_, A, _⟩ := exists_annularComparison k
  ⟨A⟩

end ExoticS4
