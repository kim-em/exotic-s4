/-
The two punctured-torus regions of the three-cuff marking.
-/
import ExoticS4.Paper.Manifold.GenusTwoSurface
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The punctured-torus sides of the marked boundary

The external cuff splits the surface of X l.652–656 into two connected open
regions. Each is the union of one pants with its self cuff. Cutting the
self cuff leaves that pants, with the exact marking in `GenusTwoSurface`.
-/

open Set Topology TopologicalSpace
open scoped unitInterval

namespace ExoticS4.KnotBar.StandardMarking

private theorem selfCuff_pants_index :
    ∀ (j i : Fin 2) (r : Fin 3), j.castSucc = pantsLegCuff i r → j = i := by
  decide

private theorem pantsInclusion_disjoint :
    Disjoint (range (pantsInclusion 0)) (range (pantsInclusion 1)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨z, rfl⟩ ⟨w, h⟩
  exact (show (1 : Fin 2) ≠ 0 by decide) (congrArg Sigma.fst (OpenGlue.inr_injective h))

/-- The side of the external circle associated to one planar pants. -/
noncomputable def torusRegion (i : Fin 2) : Opens MarkedSurface :=
  ⟨range (pantsInclusion i) ∪ range (cuffInclusion i.castSucc),
    (isOpenEmbedding_pantsInclusion i).isOpen_range.union
      (isOpenEmbedding_cuffInclusion i.castSucc).isOpen_range⟩

/-- Only the middle circle of the self cuff is added to the planar pants. -/
theorem torusRegion_eq (i : Fin 2) :
    (torusRegion i : Set MarkedSurface) =
      range (pantsInclusion i) ∪ range (markedCuff i.castSucc) := by
  ext x
  change (x ∈ range (pantsInclusion i) ∨ x ∈ range (cuffInclusion i.castSucc)) ↔ _
  constructor
  · rintro (hp | ⟨p, rfl⟩)
    · exact Or.inl hp
    · by_cases h : p.2 = 0
      · exact Or.inr ⟨p.1, congrArg (cuffInclusion i.castSucc) (Prod.ext rfl h.symm)⟩
      · obtain ⟨j, r, z, hs, he, -⟩ := exists_pants_of_cuff i.castSucc p h
        have hij := selfCuff_pants_index _ _ _ hs
        subst j
        exact Or.inl ⟨z, he.symm⟩
  · rintro (hp | ⟨u, rfl⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨(u, 0), rfl⟩

/-- The two open sides of the external circle are disjoint. -/
theorem disjoint_torusRegions :
    Disjoint (torusRegion 0 : Set MarkedSurface) (torusRegion 1 : Set MarkedSurface) := by
  rw [torusRegion_eq, torusRegion_eq, disjoint_union_left, disjoint_union_right,
    disjoint_union_right]
  have h (i : Fin 2) (j : Fin 3) :
      Disjoint (range (pantsInclusion i)) (range (markedCuff j)) := by
    refine disjoint_left.mpr fun x hx hc ↦ ?_
    have h₁ : x ∈ ⋃ k, range (pantsInclusion k) := mem_iUnion_of_mem i hx
    rw [pants_complement_cuffs] at h₁
    exact h₁ (mem_iUnion_of_mem j hc)
  exact ⟨⟨pantsInclusion_disjoint, h _ _⟩, ⟨(h _ _).symm,
    disjoint_markedCuffs (by decide : (0 : Fin 2).castSucc ≠ (1 : Fin 2).castSucc)⟩⟩

/-- The external circle cuts out exactly the two marked regions. -/
theorem external_complement :
    (range (markedCuff 2))ᶜ =
      (torusRegion 0 : Set MarkedSurface) ∪ (torusRegion 1 : Set MarkedSurface) := by
  ext x
  rw [torusRegion_eq, torusRegion_eq]
  constructor
  · intro hx
    by_cases hx' : x ∈ ⋃ i, range (pantsInclusion i)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inr (Or.inl hi)
    · rw [pants_complement_cuffs, mem_compl_iff, not_not] at hx'
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
      fin_cases j
      · exact Or.inl (Or.inr hj)
      · exact Or.inr (Or.inr hj)
      · exact (hx hj).elim
  · have h (i : Fin 2) (hi : i.castSucc ≠ 2) :
        x ∈ range (pantsInclusion i) ∪ range (markedCuff i.castSucc) →
          x ∉ range (markedCuff 2) := by
      rintro (hp | hc) h₂
      · have hp' : x ∈ ⋃ j, range (pantsInclusion j) := mem_iUnion_of_mem i hp
        rw [pants_complement_cuffs] at hp'
        exact hp' (mem_iUnion_of_mem 2 h₂)
      · exact disjoint_left.mp (disjoint_markedCuffs hi) hc h₂
    exact fun hx ↦ hx.elim (h 0 (by decide)) (h 1 (by decide))

attribute [local instance] finrank_real_complex_fact'

private instance : PathConnectedSpace planarPants := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  convert Set.Countable.isPathConnected_compl_of_one_lt_rank (E := ℂ)
    (by norm_num [Complex.rank_real_complex])
    (Set.toFinite ({0, 1} : Set ℂ)).countable using 1
  ext z
  simp [planarPants, PantsShear.pants]

/-- Each punctured-torus region is connected through its overlap with the self cuff. -/
theorem connected_torusRegion (i : Fin 2) : IsConnected (torusRegion i : Set MarkedSurface) := by
  apply IsConnected.union ?_
    (isConnected_range (isOpenEmbedding_pantsInclusion i).continuous)
    (isConnected_range (isOpenEmbedding_cuffInclusion i.castSucc).continuous)
  let z := pantsLegPoint 0 0
  refine ⟨pantsInclusion i z, ⟨z, rfl⟩, ?_⟩
  exact ⟨_, (pantsLegPoint_eq_cuff i 0 0).symm⟩

private theorem externalCuff_meets_region (i : Fin 2) :
    ((torusRegion i : Set MarkedSurface) ∩ range (cuffInclusion 2)).Nonempty := by
  let z := pantsLegPoint 2 0
  exact ⟨pantsInclusion i z, Or.inl ⟨z, rfl⟩, ⟨_, (pantsLegPoint_eq_cuff i 2 0).symm⟩⟩

/-- The external annular collar connects the two punctured-torus sides. -/
theorem markedSurface_connected : ConnectedSpace MarkedSurface := by
  let A : Set MarkedSurface := torusRegion 0
  let B : Set MarkedSurface := range (cuffInclusion 2)
  let C : Set MarkedSurface := torusRegion 1
  have hAB : IsConnected (A ∪ B) := IsConnected.union
    (externalCuff_meets_region 0) (connected_torusRegion 0)
    (isConnected_range (isOpenEmbedding_cuffInclusion 2).continuous)
  have hmeet : ((A ∪ B) ∩ C).Nonempty := by
    obtain ⟨x, hx, hy⟩ := externalCuff_meets_region 1
    exact ⟨x, Or.inr hy, hx⟩
  have hABC : IsConnected ((A ∪ B) ∪ C) := IsConnected.union hmeet hAB (connected_torusRegion 1)
  have hc : A ∪ B ∪ C = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ range (markedCuff 2)
    · obtain ⟨u, rfl⟩ := hx
      exact Or.inl (Or.inr ⟨(u, 0), rfl⟩)
    · have hx' : x ∈ (range (markedCuff 2))ᶜ := hx
      rw [external_complement] at hx'
      exact hx'.elim (fun h ↦ Or.inl (Or.inl h)) Or.inr
  rw [hc] at hABC
  exact connectedSpace_iff_univ.mpr hABC

instance : ConnectedSpace MarkedSurface := markedSurface_connected

end ExoticS4.KnotBar.StandardMarking
