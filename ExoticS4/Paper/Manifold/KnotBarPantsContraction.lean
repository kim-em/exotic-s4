module

public import ExoticS4.Paper.Manifold.KnotBarPantsSeedCertificate
public import Mathlib.Data.Finset.Powerset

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

/-- If the boundary triangle were also present, every edge of the resulting
tetrahedron would have both incidences inside it. Dual connectedness and the
presence of a face outside the tetrahedron rule this out (X 1489–1504). -/
theorem boundary_not_mem_of_dualConnected {T : Finset (Finset V)} {x : V} {B : Finset V}
    (hB : B.card = 3) (hx : x ∉ B)
    (hpatch : ∀ t, x ∈ t → (t ∈ T ↔ t ∈ (insert x B).powersetCard 3))
    (hcount : ∀ u ∈ insert x B, ∀ v ∈ insert x B, u ≠ v →
      (trianglesOn (u, v) T).card = 2)
    (hconn : DualConnected T) (hout : ∃ t ∈ T, ¬t ⊆ insert x B) :
    B ∉ T := by
  intro hBT
  have hfull : (insert x B).powersetCard 3 ⊆ T := by
    intro t ht
    by_cases hxt : x ∈ t
    · exact (hpatch t hxt).mpr ht
    · have hsub : t ⊆ B := fun u hu =>
        (mem_insert.mp ((mem_powersetCard.mp ht).1 hu)).resolve_left (fun he => hxt (he ▸ hu))
      rwa [eq_of_subset_of_card_le hsub (by rw [hB, (mem_powersetCard.mp ht).2])]
  have hclosed (s t : Finset V) (hs : s ⊆ insert x B) (hst : DualAdjacent T s t) :
      t ⊆ insert x B := by
    obtain ⟨_, ht, u, hus, v, hvs, huv, hut, hvt⟩ := hst
    have heq : trianglesOn (u, v) ((insert x B).powersetCard 3) = trianglesOn (u, v) T :=
      eq_of_subset_of_card_le (filter_subset_filter _ hfull) (by
        rw [hcount u (hs hus) v (hs hvs) huv,
          card_trianglesOn_powersetCard (by simp [hx, hB]) (hs hus) (hs hvs) huv])
    have hmem : t ∈ trianglesOn (u, v) ((insert x B).powersetCard 3) :=
      heq.symm ▸ mem_filter.mpr ⟨ht, hut, hvt⟩
    exact (mem_powersetCard.mp (mem_filter.mp hmem).1).1
  obtain ⟨t, ht, hnt⟩ := hout
  apply hnt
  have hpath := hconn B hBT t ht
  clear ht hnt
  induction hpath with
  | refl => exact subset_insert _ _
  | tail _ hstep ih => exact hclosed _ _ ih hstep

private theorem eq_triangle_of_mem {t : Finset V} (ht : t.card = 3)
    {x u v : V} (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (hx : x ∈ t) (hu : u ∈ t) (hv : v ∈ t) :
    t = {x, u, v} :=
  (eq_of_subset_of_card_le (show {x, u, v} ⊆ t by simp [insert_subset_iff, hx, hu, hv])
    (by simp [ht, hxu, hxv, huv])).symm

/-- Contraction preserves the number of incidences at each old edge
(X 1489–1504). -/
theorem card_trianglesOn_contract {T : Finset (Finset V)} {x : V} {B : Finset V}
    (hBn : B ∉ T) (hsize : ∀ t ∈ T, t.card = 3)
    (hpatch : ∀ t, x ∈ t → (t ∈ T ↔ t ∈ (insert x B).powersetCard 3))
    {u v : V} (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v) :
    (trianglesOn (u, v) (contractTriangles T x B)).card =
      (trianglesOn (u, v) T).card := by
  let S := trianglesOn (u, v) (T.filter (x ∉ ·))
  have hS : B ∉ S := fun h => hBn (mem_filter.mp (mem_filter.mp h).1).1
  have htriangle : ({x, u, v} : Finset V) ∈ T ↔ u ∈ B ∧ v ∈ B := by
    rw [hpatch _ (by simp), mem_powersetCard]
    simp [insert_subset_iff, hxu, hxv, huv, Ne.symm hxu, Ne.symm hxv]
  have hold {t : Finset V} (ht : t ∈ trianglesOn (u, v) T) (hxt : x ∈ t) :
      t = {x, u, v} :=
    eq_triangle_of_mem (hsize t (mem_filter.mp ht).1) hxu hxv huv hxt
      (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2
  by_cases he : u ∈ B ∧ v ∈ B
  · have hnewEq : trianglesOn (u, v) (contractTriangles T x B) = insert B S := by
      ext t
      simp only [trianglesOn, contractTriangles, S, mem_filter, mem_insert]
      aesop
    have holdEq : trianglesOn (u, v) T = insert {x, u, v} S := by
      ext t
      constructor
      · intro ht
        by_cases hxt : x ∈ t
        · exact mem_insert.mpr (Or.inl (hold ht hxt))
        · exact mem_insert_of_mem (mem_filter.mpr
            ⟨mem_filter.mpr ⟨(mem_filter.mp ht).1, hxt⟩, (mem_filter.mp ht).2⟩)
      · intro ht
        rcases mem_insert.mp ht with rfl | ht
        · exact mem_filter.mpr ⟨htriangle.mpr he, by simp, by simp⟩
        · simp only [S, trianglesOn, mem_filter] at ht ⊢
          exact ⟨ht.1.1, ht.2⟩
    have hnot : ({x, u, v} : Finset V) ∉ S := by simp [S, trianglesOn]
    rw [hnewEq, holdEq, card_insert_of_notMem hS, card_insert_of_notMem hnot]
  · have hnewEq : trianglesOn (u, v) (contractTriangles T x B) = S := by
      ext t
      simp only [trianglesOn, contractTriangles, S, mem_filter, mem_insert]
      aesop
    have holdEq : trianglesOn (u, v) T = S := by
      ext t
      constructor
      · intro ht
        have hxt : x ∉ t := fun hxt =>
          he (htriangle.mp (hold ht hxt ▸ (mem_filter.mp ht).1))
        simp only [S, trianglesOn, mem_filter] at ht ⊢
        exact ⟨⟨ht.1, hxt⟩, ht.2⟩
      · intro ht
        simp only [S, trianglesOn, mem_filter] at ht ⊢
        exact ⟨ht.1.1, ht.2⟩
    rw [hnewEq, holdEq]

/-- Contracting the three faces to their boundary triangle preserves dual
connectedness (X 1489–1504). -/
theorem dualConnected_contract {T : Finset (Finset V)} {x : V} {B : Finset V}
    (hbound : ∀ t ∈ T, x ∈ t → t ⊆ insert x B)
    (hpatch : ∃ t ∈ T, x ∈ t) (hconn : DualConnected T) :
    DualConnected (contractTriangles T x B) := by
  let f (t : Finset V) := if x ∈ t then B else t
  have hf (t : Finset V) (ht : t ∈ T) : f t ∈ contractTriangles T x B := by
    by_cases hxt : x ∈ t <;> simp [f, hxt, contractTriangles, ht]
  have hsurj (t : Finset V) (ht : t ∈ contractTriangles T x B) : ∃ s ∈ T, f s = t := by
    rcases mem_insert.mp ht with rfl | ht
    · obtain ⟨s, hs, hxs⟩ := hpatch
      exact ⟨s, hs, ite_eq_left hxs⟩
    · exact ⟨t, (mem_filter.mp ht).1, ite_eq_right (mem_filter.mp ht).2⟩
  have hstep s t (h : DualAdjacent T s t) :
      Relation.ReflTransGen (DualAdjacent (contractTriangles T x B)) (f s) (f t) := by
    obtain ⟨hs, ht, u, hus, v, hvs, huv, hut, hvt⟩ := h
    by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t
    · simpa [f, hxs, hxt] using
        (Relation.ReflTransGen.refl (r := DualAdjacent (contractTriangles T x B)) (a := B))
    · have hmem (w) (hw : w ∈ s) (hwt : w ∈ t) : w ∈ B :=
        (mem_insert.mp (hbound s hs hxs hw)).resolve_left (fun he => hxt (he ▸ hwt))
      exact .single ⟨hf _ hs, hf _ ht, u, by simpa [f, hxs] using hmem u hus hut,
        v, by simpa [f, hxs] using hmem v hvs hvt, huv, by simpa [f, hxt] using hut,
        by simpa [f, hxt] using hvt⟩
    · have hmem (w) (hw : w ∈ t) (hws : w ∈ s) : w ∈ B :=
        (mem_insert.mp (hbound t ht hxt hw)).resolve_left (fun he => hxs (he ▸ hws))
      exact .single ⟨hf _ hs, hf _ ht, u, by simpa [f, hxs] using hus,
        v, by simpa [f, hxs] using hvs, huv, by simpa [f, hxt] using hmem u hut hus,
        by simpa [f, hxt] using hmem v hvt hvs⟩
    · exact .single ⟨hf _ hs, hf _ ht, u, by simpa [f, hxs] using hus,
        v, by simpa [f, hxs] using hvs, huv, by simpa [f, hxt] using hut,
        by simpa [f, hxt] using hvt⟩
  intro s hs t ht
  obtain ⟨s', hs', rfl⟩ := hsurj s hs
  obtain ⟨t', ht', rfl⟩ := hsurj t ht
  exact (hconn s' hs' t' ht').lift' f hstep

end ExoticS4.KnotBar.Pants
