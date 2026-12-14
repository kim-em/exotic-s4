module

public import ExoticS4.Paper.Manifold.KnotBarPantsSeedCertificate
import Mathlib.Data.Finset.Powerset

/-! # Contraction of the three triangles of a stellar subdivision (X 1489–1504) -/

@[expose] public section

namespace ExoticS4.KnotBar.Pants

open Finset

variable {V : Type*} [DecidableEq V]

/-- Two faces are adjacent in the dual graph when they share an edge (X 1489–1496). -/
def DualAdjacent (T : Finset (Finset V)) (s t : Finset V) : Prop :=
  s ∈ T ∧ t ∈ T ∧ ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ u ∈ t ∧ v ∈ t

/-- Any two faces are joined by a path in the dual graph (X 1489–1496). -/
def DualConnected (T : Finset (Finset V)) : Prop :=
  ∀ s ∈ T, ∀ t ∈ T, Relation.ReflTransGen (DualAdjacent T) s t

/-- Replace the three faces at the subdivision centre by the boundary triangle
(X 1489–1504). -/
def contractTriangles (T : Finset (Finset V)) (x : V) (B : Finset V) :
    Finset (Finset V) :=
  insert B (T.filter (x ∉ ·))

private theorem card_trianglesOn_powersetCard {K : Finset V} (hK : K.card = 4)
    {u v : V} (hu : u ∈ K) (hv : v ∈ K) (huv : u ≠ v) :
    (trianglesOn (u, v) (K.powersetCard 3)).card = 2 := by
  have h := card_filter_powersetCard_subset {u, v} K 3 (by simp [insert_subset_iff, hu, hv])
    (by simp [huv])
  simpa [trianglesOn, insert_subset_iff, hK, huv] using h

/-- Double incidence on the edges at the centre forces all three faces of the
subdivision. Here `B` is the set of three neighbours (X 1489–1504). -/
theorem mem_triangles_at_centre {T : Finset (Finset V)} {x : V} {B : Finset V}
    (hB : B.card = 3) (hx : x ∉ B)
    (hsize : ∀ t ∈ T, t.card = 3)
    (hbound : ∀ t ∈ T, x ∈ t → t ⊆ insert x B)
    (hcount : ∀ u ∈ B, (trianglesOn (x, u) T).card = 2)
    {t : Finset V} (htx : x ∈ t) :
    t ∈ T ↔ t ∈ (insert x B).powersetCard 3 := by
  refine ⟨fun ht => mem_powersetCard.mpr ⟨hbound t ht htx, hsize t ht⟩, ?_⟩
  intro ht
  have hu : ((t.erase x).card) = 2 := by rw [card_erase_of_mem htx, (mem_powersetCard.mp ht).2]
  obtain ⟨u, huErase⟩ := card_pos.mp (show 0 < (t.erase x).card by omega)
  obtain ⟨hux, hut⟩ := mem_erase.mp huErase
  have huB : u ∈ B := (mem_insert.mp ((mem_powersetCard.mp ht).1 hut)).resolve_left hux
  have hsub : trianglesOn (x, u) T ⊆ trianglesOn (x, u) ((insert x B).powersetCard 3) := by
    intro s hs
    simp only [trianglesOn, mem_filter] at hs ⊢
    exact ⟨mem_powersetCard.mpr ⟨hbound s hs.1 hs.2.1, hsize s hs.1⟩, hs.2⟩
  have heq := eq_of_subset_of_card_le hsub (by
    rw [hcount u huB, card_trianglesOn_powersetCard (by simp [hx, hB])
      (mem_insert_self _ _) (mem_insert_of_mem huB) hux.symm])
  exact (mem_filter.mp (show t ∈ trianglesOn (x, u) T from
    heq.symm ▸ mem_filter.mpr ⟨ht, htx, hut⟩)).1

end ExoticS4.KnotBar.Pants
