import ExoticS4.Paper.Manifold.ModelPantsSurface
import ExoticS4.Paper.Manifold.BarSelfTransport

/-! # Paths through the finite pants gluing

The connected dual graph in X 1489–1496 connects the actual pants regions
through their cuff cylinders. This module constructs those paths.
-/

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.ModelPants

open StandardMarking

variable {m e : ℕ} [NeZero m]
  (pairing : (Fin m × Fin 3) ≃ (Fin e × Bool))

attribute [local instance] finrank_real_complex_fact'

private instance : PathConnectedSpace planarPants := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  convert Set.Countable.isPathConnected_compl_of_one_lt_rank (E := ℂ)
    (by norm_num [Complex.rank_real_complex])
    (Set.toFinite ({0, 1} : Set ℂ)).countable using 1
  ext z
  simp [planarPants, PantsShear.pants]

/-- A fixed point in each complementary pants (X 1490–1496). -/
noncomputable def pantsBase (i : Fin m) : MarkedSurface pairing :=
  pantsInclusion pairing i (pantsLegPoint 0 0)

/-- Each cuff is connected to either of its incident pants through the
corresponding half-annulus (X 1490–1496). -/
theorem joined_cuff_pants (i : Fin m) (r : Fin 3) :
    Joined (cuffInclusion pairing (pairing (i, r)).1 (1, 0)) (pantsBase pairing i) := by
  have hc := (PathConnectedSpace.joined (1, (0 : ℝ))
    ((if (pairing (i, r)).2 then Circle.expLoop.symm 0 else Circle.expLoop 0),
      (if (pairing (i, r)).2 then 1 else -1 : ℝ))).map
        (isOpenEmbedding_cuffInclusion pairing (pairing (i, r)).1).continuous
  rw [← pantsLegPoint_eq_cuff pairing i r 0] at hc
  exact hc.trans ((PathConnectedSpace.joined (pantsLegPoint r 0) (pantsLegPoint 0 0)).map
    (isOpenEmbedding_pantsInclusion pairing i).continuous)

/-- Pants sharing an edge are joined through its full cuff cylinder
(X 1490–1496). -/
theorem joined_pants_of_edge {i j : Fin m} {r s : Fin 3}
    (h : (pairing (i, r)).1 = (pairing (j, s)).1) :
    Joined (pantsBase pairing i) (pantsBase pairing j) := by
  have hi := joined_cuff_pants pairing i r
  have hj := joined_cuff_pants pairing j s
  rw [h] at hi
  exact hi.symm.trans hj

/-- Every point of the glued surface is joined to a point in one of its
complementary pants (X 1490–1496). -/
theorem exists_joined_pants (x : MarkedSurface pairing) :
    ∃ i, Joined x (pantsBase pairing i) := by
  obtain ⟨p | z, rfl⟩ := OpenGlue.mk_surjective (e := markingGlue pairing) x
  · obtain ⟨j, p⟩ := p
    obtain ⟨⟨i, r⟩, h⟩ := pairing.surjective (j, false)
    have hi := joined_cuff_pants pairing i r
    rw [show (pairing (i, r)).1 = j from congrArg Prod.fst h] at hi
    exact ⟨i, ((PathConnectedSpace.joined p (1, 0)).map
      (isOpenEmbedding_cuffInclusion pairing j).continuous).trans hi⟩
  · exact ⟨z.1, (PathConnectedSpace.joined z.2 (pantsLegPoint 0 0)).map
      (isOpenEmbedding_pantsInclusion pairing z.1).continuous⟩

/-- Connectedness of the pants incidence gives path-connectedness of the
actual glued surface (X 1489–1496). -/
theorem pathConnectedSpace_of_joined (i₀ : Fin m)
    (h : ∀ i, Joined (pantsBase pairing i) (pantsBase pairing i₀)) :
    PathConnectedSpace (MarkedSurface pairing) where
  nonempty := ⟨pantsBase pairing i₀⟩
  joined x y := by
    obtain ⟨i, hx⟩ := exists_joined_pants pairing x
    obtain ⟨j, hy⟩ := exists_joined_pants pairing y
    exact (hx.trans (h i)).trans (hy.trans (h j)).symm

end ExoticS4.KnotBar.ModelPants
