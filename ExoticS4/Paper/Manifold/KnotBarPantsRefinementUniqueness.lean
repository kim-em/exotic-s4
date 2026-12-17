module

public import ExoticS4.Paper.Manifold.KnotBarPantsIndexing
public import ExoticS4.Paper.Manifold.KnotBarPantsContraction
import Mathlib.Data.Finset.Preimage

/-! # Face uniqueness in every three-zone triangulation (X 1489–1504) -/

@[expose] public section

namespace ExoticS4.KnotBar.Pants

open Finset

/-- The three vertices of a labelled face (X 1489–1496). -/
def faceTriangle {n : ℕ} (P : Face n) : Finset (Vertex n) :=
  {face P 0, face P 1, face P 2}

private def vertexEmbedding (n : ℕ) : Vertex n ↪ Vertex (n + 1) :=
  ⟨oldVertex, oldVertex_injective n⟩

private abbrev liftTriangle (n : ℕ) := (mapEmbedding (vertexEmbedding n)).toEmbedding

private def oldEdge {n : ℕ} : Edge n → Edge (n + 1)
  | .inl e => .inl e
  | .inr (j, i) => .inr (j.castSucc, i)

private theorem edge_oldEdge {n : ℕ} (e : Edge n) :
    edge (oldEdge e) = (oldVertex (edge e).1, oldVertex (edge e).2) := by
  rcases e with e | ⟨j, i⟩
  · rfl
  · fin_cases i <;> simp [oldEdge, edge, oldVertex, tip_oldVertex]

private theorem old_or_new_edge {n : ℕ} (e : Edge (n + 1)) :
    (∃ d, e = oldEdge d) ∨ ∃ i, e = .inr (Fin.last n, i) := by
  rcases e with e | ⟨j, i⟩
  · exact Or.inl ⟨.inl e, rfl⟩
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
    · exact Or.inl ⟨.inr (k, i), rfl⟩
    · exact Or.inr ⟨i, rfl⟩

private theorem old_or_new_vertex {n : ℕ} (v : Vertex (n + 1)) :
    (∃ w, oldVertex w = v) ∨ v = newVertex n := by
  rcases v with v | v
  · exact Or.inl ⟨.inl v, rfl⟩
  · rcases Fin.eq_castSucc_or_eq_last v with ⟨w, rfl⟩ | rfl
    · exact Or.inl ⟨.inr w, rfl⟩
    · exact Or.inr rfl

private theorem edge_endpoints_ne {n : ℕ} (e : Edge n) : (edge e).1 ≠ (edge e).2 := by
  rcases e with e | ⟨j, i⟩
  · have h : ∀ e : Fin 78, (Seed.edge e).1 ≠ (Seed.edge e).2 := by decide
    exact fun hEq => h e (Sum.inl.inj hEq)
  · fin_cases i <;> simp [edge, tip]
    split_ifs <;> simp_all [Fin.ext_iff]
    omega

private def boundaryTriangle (n : ℕ) : Finset (Vertex (n + 1)) :=
  liftTriangle n (faceTriangle (.inl 51))

private theorem boundaryTriangle_eq (n : ℕ) :
    boundaryTriangle n = {.inl 20, .inl 16, oldVertex (tip (Fin.last n))} := by
  simp [boundaryTriangle, liftTriangle, vertexEmbedding, faceTriangle, face, oldVertex,
    map_insert, map_singleton]

private theorem new_edge {n : ℕ} (i : Fin 3) :
    (edge (n := n + 1) (.inr (Fin.last n, i))).1 ∈ boundaryTriangle n ∧
    (edge (n := n + 1) (.inr (Fin.last n, i))).2 = newVertex n := by
  fin_cases i <;> simp [edge, boundaryTriangle_eq, tip_oldVertex, newVertex]

private theorem adjacent_oldVertex {n : ℕ} {a b : Vertex n} :
    Adjacent (oldVertex a) (oldVertex b) ↔ Adjacent a b := by
  constructor
  · rintro ⟨e, he⟩
    rcases old_or_new_edge e with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [edge_oldEdge, Sym2.eq_iff] at he
      exact ⟨d, Sym2.eq_iff.mpr (by simpa only [(oldVertex_injective n).eq_iff] using he)⟩
    · rw [Sym2.eq_iff, (new_edge i).2] at he
      exact False.elim (he.elim (fun h => newVertex_not_old b h.2.symm)
        (fun h => newVertex_not_old a h.2.symm))
  · rintro ⟨e, he⟩
    exact ⟨oldEdge e, by
      simpa only [edge_oldEdge, Sym2.map_mk] using congrArg (Sym2.map oldVertex) he⟩

private theorem adjacent_newVertex_iff {n : ℕ} {v : Vertex (n + 1)} :
    Adjacent (newVertex n) v ↔ v ∈ boundaryTriangle n := by
  constructor
  · rintro ⟨e, he⟩
    rw [Sym2.eq_iff] at he
    rcases old_or_new_edge e with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [edge_oldEdge] at he
      exact False.elim (he.elim (fun h => newVertex_not_old _ h.1)
        (fun h => newVertex_not_old _ h.2))
    · rcases he with ⟨hf, hs⟩ | ⟨hf, _⟩
      · exact False.elim (edge_endpoints_ne _ (hf.trans (new_edge i).2.symm))
      · exact hf ▸ (new_edge i).1
  · rw [boundaryTriangle_eq]
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact ⟨.inr (Fin.last n, 0), Sym2.eq_swap⟩
    · exact ⟨.inr (Fin.last n, 1), Sym2.eq_swap⟩
    · exact ⟨.inr (Fin.last n, 2), by simp [edge, tip_oldVertex, newVertex, Sym2.eq_swap]⟩

private theorem faceTriangle_card {n : ℕ} (P : Face n) : (faceTriangle P).card = 3 := by
  obtain ⟨h₀₁, h₁₂, h₀₂, _, _, _⟩ := face_incidence P
  simp [faceTriangle, h₀₁, h₁₂, h₀₂]

private theorem faceTriangle_clique {n : ℕ} (P : Face n) :
    (faceTriangle P : Set (Vertex n)).Pairwise Adjacent := by
  obtain ⟨_, _, _, h₀, h₁, h₂⟩ := face_incidence P
  have hsymm {a b : Vertex n} : Adjacent a b → Adjacent b a :=
    fun ⟨e, he⟩ => ⟨e, he.trans Sym2.eq_swap⟩
  have hab : Adjacent (face P 0) (face P 1) := ⟨_, h₀⟩
  have hbc : Adjacent (face P 1) (face P 2) := ⟨_, h₁⟩
  have hac : Adjacent (face P 0) (face P 2) := ⟨_, h₂⟩
  intro a ha b hb hab'
  simp only [faceTriangle, mem_coe, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first | exact (hab' rfl).elim | exact hab | exact hbc | exact hac |
    exact hsymm hab | exact hsymm hbc | exact hsymm hac

private theorem centre_notMem_lift (n : ℕ) (s : Finset (Vertex n)) :
    newVertex n ∉ liftTriangle n s := by
  intro h
  obtain ⟨v, _, hv⟩ := mem_map.mp h
  exact newVertex_not_old v hv

private theorem boundary_card (n : ℕ) : (boundaryTriangle n).card = 3 := by
  change ((faceTriangle (.inl 51)).map (vertexEmbedding n)).card = 3
  rw [Finset.card_map, faceTriangle_card]

private theorem boundary_clique (n : ℕ) :
    (boundaryTriangle n : Set (Vertex (n + 1))).Pairwise Adjacent := by
  intro u hu v hv huv
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
  exact adjacent_oldVertex.mpr (faceTriangle_clique (.inl 51) ha hb (fun h => huv (congrArg _ h)))

private theorem tetrahedron_clique (n : ℕ) :
    (↑(insert (newVertex n) (boundaryTriangle n)) : Set (Vertex (n + 1))).Pairwise Adjacent := by
  intro u hu v hv huv
  rcases mem_insert.mp hu with rfl | hu
  · exact adjacent_newVertex_iff.mpr ((mem_insert.mp hv).resolve_left (Ne.symm huv))
  · rcases mem_insert.mp hv with rfl | hv
    · obtain ⟨e, he⟩ := adjacent_newVertex_iff.mpr hu
      exact ⟨e, he.trans Sym2.eq_swap⟩
    · exact boundary_clique n hu hv huv

private theorem count_of_adjacent {n : ℕ} {T : Finset (Finset (Vertex n))}
    (hcount : HasTwoIncidences (edge (n := n)) T) {u v : Vertex n} (he : Adjacent u v) :
    (trianglesOn (u, v) T).card = 2 := by
  obtain ⟨e, he⟩ := he
  rcases Sym2.eq_iff.mp he with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · simpa [trianglesOn, hl, hr] using hcount e
  · simpa [trianglesOn, hl, hr, and_comm] using hcount e

private theorem bound_at_centre {n : ℕ} {t : Finset (Vertex (n + 1))}
    (hclique : (t : Set (Vertex (n + 1))).Pairwise Adjacent)
    (hx : newVertex n ∈ t) : t ⊆ insert (newVertex n) (boundaryTriangle n) := by
  intro v hv
  by_cases he : newVertex n = v
  · exact mem_insert.mpr (Or.inl he.symm)
  · exact mem_insert_of_mem (adjacent_newVertex_iff.mp (hclique hx hv he))

private noncomputable def lowerTriangle (n : ℕ) (t : Finset (Vertex (n + 1))) :
    Finset (Vertex n) :=
  t.preimage (vertexEmbedding n) (oldVertex_injective n).injOn

private theorem lift_lower {n : ℕ} {t : Finset (Vertex (n + 1))} (ht : newVertex n ∉ t) :
    liftTriangle n (lowerTriangle n t) = t := by
  ext v
  rcases old_or_new_vertex v with ⟨w, rfl⟩ | rfl
  · exact (mem_map' (vertexEmbedding n)).trans mem_preimage
  · exact iff_of_false (centre_notMem_lift n _) ht

private theorem lower_dualConnected {n : ℕ} {C : Finset (Finset (Vertex (n + 1)))}
    (hc : ∀ t ∈ C, newVertex n ∉ t) (hconn : DualConnected C) :
    DualConnected (C.image (lowerTriangle n)) := by
  have hstep s t (h : DualAdjacent C s t) :
      DualAdjacent (C.image (lowerTriangle n)) (lowerTriangle n s) (lowerTriangle n t) := by
    obtain ⟨hs, ht, u, hus, v, hvs, huv, hut, hvt⟩ := h
    obtain ⟨a, rfl⟩ := (old_or_new_vertex u).resolve_right (fun e => hc s hs (e ▸ hus))
    obtain ⟨b, rfl⟩ := (old_or_new_vertex v).resolve_right (fun e => hc s hs (e ▸ hvs))
    exact ⟨mem_image_of_mem _ hs, mem_image_of_mem _ ht, a, mem_preimage.mpr hus,
      b, mem_preimage.mpr hvs, fun e => huv (congrArg _ e), mem_preimage.mpr hut,
      mem_preimage.mpr hvt⟩
  intro s hs t ht
  obtain ⟨s', hs', rfl⟩ := mem_image.mp hs
  obtain ⟨t', ht', rfl⟩ := mem_image.mp ht
  exact (hconn s' hs' t' ht').lift (lowerTriangle n) hstep

private theorem map_trianglesOn {n : ℕ} (S : Finset (Finset (Vertex n))) (u v : Vertex n) :
    (trianglesOn (u, v) S).map (liftTriangle n) =
      trianglesOn (oldVertex u, oldVertex v) (S.map (liftTriangle n)) := by
  rw [trianglesOn, trianglesOn, filter_map]
  congr 1
  exact filter_congr (fun _ _ =>
    ((mem_map' (vertexEmbedding n)).and (mem_map' (vertexEmbedding n))).symm)

private theorem contraction_step {n : ℕ} {T : Finset (Finset (Vertex (n + 1)))}
    (hclique : ∀ t ∈ T, t.card = 3 ∧ (t : Set (Vertex (n + 1))).Pairwise Adjacent)
    (hcount : HasTwoIncidences (edge (n := n + 1)) T) (hconn : DualConnected T) :
    ∃ S : Finset (Finset (Vertex n)),
      S.map (liftTriangle n) = contractTriangles T (newVertex n) (boundaryTriangle n) ∧
      (∀ t ∈ S, t.card = 3 ∧ (t : Set (Vertex n)).Pairwise Adjacent) ∧
      HasTwoIncidences (edge (n := n)) S ∧ DualConnected S ∧
      boundaryTriangle n ∉ T ∧
      (∀ t, newVertex n ∈ t → (t ∈ T ↔
        t ∈ (insert (newVertex n) (boundaryTriangle n)).powersetCard 3)) := by
  let x := newVertex n
  let B := boundaryTriangle n
  let C := contractTriangles T x B
  have hx : x ∉ B := centre_notMem_lift n _
  have hsize t (ht : t ∈ T) := (hclique t ht).1
  have hbound t (ht : t ∈ T) := bound_at_centre (hclique t ht).2
  have hrad u (hu : u ∈ B) := count_of_adjacent hcount (adjacent_newVertex_iff.mpr hu)
  have hpatch t (ht : x ∈ t) :=
    mem_triangles_at_centre (boundary_card n) hx hsize hbound hrad ht
  have hout : ∃ t ∈ T, ¬t ⊆ insert x B := by
    have h01 : Adjacent (Sum.inl 0 : Vertex (n + 1)) (.inl 1) := ⟨.inl 0, rfl⟩
    have hpos := count_of_adjacent hcount h01
    obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (trianglesOn (.inl 0, .inl 1) T).card by omega)
    refine ⟨t, (mem_filter.mp ht).1, fun h => ?_⟩
    have h0 : (Sum.inl 0 : Vertex (n + 1)) ∉ insert x B := by
      simp [x, B, newVertex, boundaryTriangle_eq, tip, oldVertex]
      split_ifs <;> simp
    exact h0 (h (mem_filter.mp ht).2.1)
  have hBT : B ∉ T :=
    boundary_not_mem_of_dualConnected (boundary_card n) hx hpatch
      (fun u hu v hv huv => count_of_adjacent hcount (tetrahedron_clique n hu hv huv))
      hconn hout
  have hsome : ∃ t ∈ T, x ∈ t := by
    have h20 : (Sum.inl 20 : Vertex (n + 1)) ∈ B := by simp [B, boundaryTriangle_eq]
    have hpos : (trianglesOn (x, .inl 20) T).card = 2 := hrad _ h20
    obtain ⟨t, ht⟩ := card_pos.mp (by rw [hpos]; decide)
    exact ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2.1⟩
  have hc (t) (ht : t ∈ C) : x ∉ t :=
    (mem_insert.mp ht).elim (fun h => h ▸ hx) (fun h => (mem_filter.mp h).2)
  have hmap : (C.image (lowerTriangle n)).map (liftTriangle n) = C := by
    ext t
    constructor
    · intro ht
      obtain ⟨_, hs, rfl⟩ := mem_map.mp ht
      obtain ⟨s, hsC, rfl⟩ := mem_image.mp hs
      rwa [lift_lower (hc s hsC)]
    · intro ht
      exact mem_map.mpr ⟨_, mem_image_of_mem _ ht, lift_lower (hc t ht)⟩
  refine ⟨C.image (lowerTriangle n), hmap, ?_, ?_, ?_, hBT, hpatch⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    have hl := lift_lower (hc t ht)
    have hCt : t.card = 3 ∧ (t : Set (Vertex (n + 1))).Pairwise Adjacent :=
      (mem_insert.mp ht).elim (fun he => he ▸ ⟨boundary_card n, boundary_clique n⟩)
        (fun he => hclique t (mem_filter.mp he).1)
    refine ⟨?_, ?_⟩
    · calc
        _ = (liftTriangle n (lowerTriangle n t)).card := (card_map _).symm
        _ = 3 := hl.symm ▸ hCt.1
    · intro a ha b hb hab
      exact adjacent_oldVertex.mp (hCt.2 (mem_preimage.mp ha) (mem_preimage.mp hb)
        ((oldVertex_injective n).ne hab))
  · intro e
    have hEq := card_trianglesOn_contract hBT hsize hpatch
      (Ne.symm (newVertex_not_old (edge e).1)) (Ne.symm (newVertex_not_old (edge e).2))
      (oldVertex_injective n |>.ne (edge_endpoints_ne e))
    rw [← card_map (liftTriangle n), map_trianglesOn, hmap]
    rw [show C = contractTriangles T x B from rfl, hEq, ← edge_oldEdge]
    exact hcount (oldEdge e)
  · exact lower_dualConnected hc (dualConnected_contract hbound hsome hconn)

private def patchFace (n : ℕ) : Fin 3 → Face (n + 1) :=
  ![.inl 51, .inr (Fin.last n, 0), .inr (Fin.last n, 1)]

private theorem face_old_or_patch {n : ℕ} (p : Face (n + 1)) :
    (∃ q, q ≠ .inl 51 ∧ p = oldFace q) ∨ ∃ i, p = patchFace n i := by
  rcases p with p | ⟨j, i⟩
  · by_cases hp : p = 51
    · exact Or.inr ⟨0, by subst p; rfl⟩
    · exact Or.inl ⟨.inl p, fun h => hp (Sum.inl.inj h), rfl⟩
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
    · exact Or.inl ⟨.inr (k, i), by simp, rfl⟩
    · fin_cases i
      · exact Or.inr ⟨1, rfl⟩
      · exact Or.inr ⟨2, rfl⟩

private theorem faceTriangle_old {n : ℕ} {p : Face n} (hp : p ≠ .inl 51) :
    faceTriangle (oldFace p) = liftTriangle n (faceTriangle p) := by
  simp [faceTriangle, unchanged_faces p hp, liftTriangle, vertexEmbedding,
    map_insert, map_singleton]

private theorem patchFace_triangles (n : ℕ) :
    faceTriangle (patchFace n 0) = {.inl 20, .inl 16, newVertex n} ∧
    faceTriangle (patchFace n 1) = {.inl 20, oldVertex (tip (Fin.last n)), newVertex n} ∧
    faceTriangle (patchFace n 2) = {.inl 16, oldVertex (tip (Fin.last n)), newVertex n} := by
  simp [patchFace, faceTriangle, face, tip_last_succ, tip_oldVertex, newVertex]

private theorem centre_mem_patchFace (n : ℕ) (i : Fin 3) :
    newVertex n ∈ faceTriangle (patchFace n i) := by
  obtain ⟨h₀, h₁, h₂⟩ := patchFace_triangles n
  fin_cases i <;> simp [h₀, h₁, h₂]

/-- A vertex set belongs to the canonical triangulation precisely when it is
the set of vertices of a labelled face (X 1489–1496). -/
theorem mem_faceVertexSets {n : ℕ} {t : Finset (Vertex n)} :
    t ∈ faceVertexSets n ↔ ∃ p : Face n, faceTriangle p = t := by
  simp [faceVertexSets, faceTriangle]

private theorem mem_faceVertexSets_at_centre {n : ℕ} {t : Finset (Vertex (n + 1))}
    (htx : newVertex n ∈ t) :
    t ∈ faceVertexSets (n + 1) ↔
      t ∈ (insert (newVertex n) (boundaryTriangle n)).powersetCard 3 := by
  constructor
  · intro ht
    obtain ⟨p, rfl⟩ := mem_faceVertexSets.mp ht
    exact mem_powersetCard.mpr ⟨bound_at_centre (faceTriangle_clique p) htx, faceTriangle_card p⟩
  · intro ht
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
    have htwo : (t.erase (newVertex n)).card = 2 := by rw [card_erase_of_mem htx, hcard]
    obtain ⟨u, v, huv, hev⟩ := card_eq_two.mp htwo
    have hB : t.erase (newVertex n) ⊆ boundaryTriangle n := by
      intro w hw
      exact (mem_insert.mp (hsub (mem_erase.mp hw).2)).resolve_left (mem_erase.mp hw).1
    have hu := hB (show u ∈ t.erase (newVertex n) by simp [hev])
    have hv := hB (show v ∈ t.erase (newVertex n) by simp [hev])
    have he : insert (newVertex n) {u, v} = t := by rw [← hev, insert_erase htx]
    rw [← he]
    obtain ⟨h₀, h₁, h₂⟩ := patchFace_triangles n
    simp only [boundaryTriangle_eq, mem_insert, mem_singleton] at hu hv
    apply mem_faceVertexSets.mpr
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals try exact (huv rfl).elim
    · exact ⟨patchFace n 0, h₀.trans (by ext; simp [or_assoc, or_comm, or_left_comm])⟩
    · exact ⟨patchFace n 1, h₁.trans (by ext; simp [or_comm, or_left_comm])⟩
    · exact ⟨patchFace n 0, h₀.trans (by ext; simp [or_assoc, or_comm, or_left_comm])⟩
    · exact ⟨patchFace n 2, h₂.trans (by ext; simp [or_comm, or_left_comm])⟩
    · exact ⟨patchFace n 1, h₁.trans (by ext; simp [or_comm, or_left_comm])⟩
    · exact ⟨patchFace n 2, h₂.trans (by ext; simp [or_comm, or_left_comm])⟩

private theorem patchFace_injective (n : ℕ) :
    Function.Injective (faceTriangle ∘ patchFace n) := by
  obtain ⟨h₀, h₁, h₂⟩ := patchFace_triangles n
  have h20 : oldVertex (tip (Fin.last n)) ≠ (Sum.inl 20 : Vertex (n + 1)) := by
    simp [tip, oldVertex]
    split_ifs <;> simp
  have h16 : oldVertex (tip (Fin.last n)) ≠ (Sum.inl 16 : Vertex (n + 1)) := by
    simp [tip, oldVertex]
    split_ifs <;> simp
  have h01 : faceTriangle (patchFace n 0) ≠ faceTriangle (patchFace n 1) := by
    intro h
    have hmem : (Sum.inl 16 : Vertex (n + 1)) ∈ faceTriangle (patchFace n 0) := by simp [h₀]
    rw [h] at hmem
    simp [h₁, Ne.symm h16, newVertex] at hmem
  have h02 : faceTriangle (patchFace n 0) ≠ faceTriangle (patchFace n 2) := by
    intro h
    have hmem : (Sum.inl 20 : Vertex (n + 1)) ∈ faceTriangle (patchFace n 0) := by simp [h₀]
    rw [h] at hmem
    simp [h₂, Ne.symm h20, newVertex] at hmem
  have h12 : faceTriangle (patchFace n 1) ≠ faceTriangle (patchFace n 2) := by
    intro h
    have hmem : (Sum.inl 20 : Vertex (n + 1)) ∈ faceTriangle (patchFace n 1) := by simp [h₁]
    rw [h] at hmem
    simp [h₂, Ne.symm h20, newVertex] at hmem
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact (h01 h).elim | exact (h01 h.symm).elim |
    exact (h02 h).elim | exact (h02 h.symm).elim | exact (h12 h).elim | exact (h12 h.symm).elim

set_option maxRecDepth 16384 in
private theorem seed_faceTriangle_injective :
    Function.Injective (faceTriangle (n := 0)) := by
  let seedFace (p : Fin 52) : Finset (Fin 28) := {Seed.face p 0, Seed.face p 1, Seed.face p 2}
  have hcard : (univ.image seedFace).card = (univ : Finset (Fin 52)).card := by decide
  have hseed : Function.Injective seedFace := by
    simpa only [coe_univ, Set.injOn_univ] using card_image_iff.mp hcard
  let e : Fin 28 ↪ Vertex 0 := ⟨Sum.inl, Sum.inl_injective⟩
  have he (p : Fin 52) : faceTriangle (Sum.inl p : Face 0) = (seedFace p).map e := by
    by_cases hp : p = 51
    · subst p
      rfl
    · simp [faceTriangle, seedFace, face, hp, e, map_insert, map_singleton]
  rintro (p | ⟨j, _⟩) (q | ⟨k, _⟩) h
  · rw [he, he] at h
    exact congrArg Sum.inl (hseed (map_injective e h))
  all_goals first | exact Fin.elim0 j | exact Fin.elim0 k

/-- Distinct labels give distinct vertex sets after every stellar subdivision
(X 1489–1504). -/
theorem faceTriangle_injective (n : ℕ) : Function.Injective (faceTriangle (n := n)) := by
  induction n with
  | zero => exact seed_faceTriangle_injective
  | succ n ih =>
    intro p q hpq
    rcases face_old_or_patch p with ⟨p, hp, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases face_old_or_patch q with ⟨q, hq, rfl⟩ | ⟨j, rfl⟩
    · rw [faceTriangle_old hp, faceTriangle_old hq] at hpq
      exact congrArg oldFace (ih ((liftTriangle n).injective hpq))
    · exact (centre_notMem_lift n _ (faceTriangle_old hp ▸ hpq ▸ centre_mem_patchFace n j)).elim
    · exact (centre_notMem_lift n _ (faceTriangle_old hq ▸ hpq ▸ centre_mem_patchFace n i)).elim
    · exact congrArg (patchFace n) (patchFace_injective n hpq)

/-- A dual-connected subset of three-cliques having two faces at every edge is
the prescribed triangulation at every refinement (X 1489–1504). -/
theorem eq_faceVertexSets {n : ℕ} {T : Finset (Finset (Vertex n))}
    (hclique : ∀ t ∈ T, t.card = 3 ∧ (t : Set (Vertex n)).Pairwise Adjacent)
    (hcount : HasTwoIncidences (edge (n := n)) T) (hconn : DualConnected T) :
    T = faceVertexSets n := by
  induction n with
  | zero => exact eq_faceVertexSets_zero hclique hcount
  | succ n ih =>
    obtain ⟨S, hS, hcliques, hcounts, hconnected, hboundary, hpatch⟩ :=
      contraction_step hclique hcount hconn
    rw [ih hcliques hcounts hconnected] at hS
    ext t
    by_cases hxt : newVertex n ∈ t
    · exact (hpatch t hxt).trans (mem_faceVertexSets_at_centre hxt).symm
    · constructor
      · intro ht
        have htC : t ∈ contractTriangles T (newVertex n) (boundaryTriangle n) :=
          mem_insert_of_mem (mem_filter.mpr ⟨ht, hxt⟩)
        rw [← hS] at htC
        obtain ⟨s, hs, rfl⟩ := mem_map.mp htC
        obtain ⟨p, rfl⟩ := mem_faceVertexSets.mp hs
        have hp : p ≠ .inl 51 := by
          rintro rfl
          exact hboundary ht
        exact mem_faceVertexSets.mpr ⟨oldFace p, faceTriangle_old hp⟩
      · intro ht
        obtain ⟨p, rfl⟩ := mem_faceVertexSets.mp ht
        rcases face_old_or_patch p with ⟨q, hq, rfl⟩ | ⟨i, rfl⟩
        · rw [faceTriangle_old hq]
          have htC := mem_map_of_mem (liftTriangle n) (mem_faceVertexSets.mpr ⟨q, rfl⟩)
          rw [hS] at htC
          rcases mem_insert.mp htC with he | he
          · have hq' : faceTriangle q = faceTriangle (.inl 51) :=
              (liftTriangle n).injective he
            exact False.elim (hq (faceTriangle_injective n hq'))
          · exact (mem_filter.mp he).1
        · exact False.elim (hxt (centre_mem_patchFace n i))

private theorem pants_endpoints_mem {n : ℕ} (p : Face n) (i : Fin 3) :
    (edge (pants p i)).1 ∈ faceTriangle p ∧ (edge (pants p i)).2 ∈ faceTriangle p := by
  obtain ⟨_, _, _, h₀, h₁, h₂⟩ := face_incidence p
  have endpoints {e : Edge n} {u v : Vertex n}
      (he : s((edge e).1, (edge e).2) = s(u, v))
      (hu : u ∈ faceTriangle p) (hv : v ∈ faceTriangle p) :
      (edge e).1 ∈ faceTriangle p ∧ (edge e).2 ∈ faceTriangle p := by
    rcases Sym2.eq_iff.mp he with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact ⟨hl.symm ▸ hu, hr.symm ▸ hv⟩
    · exact ⟨hl.symm ▸ hv, hr.symm ▸ hu⟩
  fin_cases i
  · exact endpoints h₀ (by simp [faceTriangle]) (by simp [faceTriangle])
  · exact endpoints h₁ (by simp [faceTriangle]) (by simp [faceTriangle])
  · exact endpoints h₂ (by simp [faceTriangle]) (by simp [faceTriangle])

private theorem mem_pants_iff_endpoints {n : ℕ} {T : Finset (Finset (Vertex n))}
    (hT : T = faceVertexSets n) (hcount : HasTwoIncidences (edge (n := n)) T)
    (p : Face n) (e : Edge n) :
    (∃ i, pants p i = e) ↔ (edge e).1 ∈ faceTriangle p ∧ (edge e).2 ∈ faceTriangle p := by
  let F := (univ : Finset (Face n)).filter fun q => ∃ i, pants q i = e
  let G := (univ : Finset (Face n)).filter fun q =>
    (edge e).1 ∈ faceTriangle q ∧ (edge e).2 ∈ faceTriangle q
  have hsub : F ⊆ G := by
    intro q hq
    obtain ⟨i, hi⟩ := (mem_filter.mp hq).2
    exact mem_filter.mpr ⟨mem_univ _, hi ▸ pants_endpoints_mem q i⟩
  have hG : G.card = (trianglesOn (edge e) T).card := by
    apply card_nbij faceTriangle
    · intro q hq
      exact mem_filter.mpr ⟨hT.symm ▸ mem_faceVertexSets.mpr ⟨q, rfl⟩, (mem_filter.mp hq).2⟩
    · exact (faceTriangle_injective n).injOn
    · intro t ht
      have htT := (mem_filter.mp ht).1
      obtain ⟨q, rfl⟩ := mem_faceVertexSets.mp (hT ▸ htT)
      exact ⟨q, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩, rfl⟩
  have hFG : F = G := eq_of_subset_of_card_le hsub (by rw [hG, hcount e]; exact (two_faces e).ge)
  have hp : p ∈ F ↔ p ∈ G := hFG ▸ Iff.rfl
  simpa [F, G] using hp

/-- A dual-connected subset of three-cliques with double edge incidence can
be indexed by the prescribed pants. Its cuffs are exactly the edges whose
endpoints belong to the corresponding triangle (X 1489–1496). -/
theorem exists_equiv_indexedPants_of_twoIncidences {n : ℕ} {T : Finset (Finset (Vertex n))}
    (hclique : ∀ t ∈ T, t.card = 3 ∧ (t : Set (Vertex n)).Pairwise Adjacent)
    (hcount : HasTwoIncidences (edge (n := n)) T) (hconn : DualConnected T) :
    ∃ e : Fin (2 * genus n - 2) ≃ {t // t ∈ T},
      ∀ P r, (∃ i, indexedPants n P i = r) ↔
        (indexedEdge n r).1 ∈ (e P).val.map (vertexEquiv n).toEmbedding ∧
        (indexedEdge n r).2 ∈ (e P).val.map (vertexEquiv n).toEmbedding := by
  have hT := eq_faceVertexSets hclique hcount hconn
  let f (p : Face n) : {t // t ∈ T} :=
    ⟨faceTriangle p, hT.symm ▸ mem_faceVertexSets.mpr ⟨p, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => faceTriangle_injective n (congrArg Subtype.val h), ?_⟩
    intro ⟨t, ht⟩
    obtain ⟨p, hp⟩ := mem_faceVertexSets.mp (hT ▸ ht)
    exact ⟨p, Subtype.ext hp⟩
  classical
  refine ⟨(faceEquiv n).symm.trans (Equiv.ofBijective f hf), ?_⟩
  intro P r
  change (∃ i, edgeEquiv n (pants ((faceEquiv n).symm P) i) = r) ↔
    (vertexEquiv n).toEmbedding _ ∈ (faceTriangle ((faceEquiv n).symm P)).map
      (vertexEquiv n).toEmbedding ∧
    (vertexEquiv n).toEmbedding _ ∈ (faceTriangle ((faceEquiv n).symm P)).map
      (vertexEquiv n).toEmbedding
  simp only [mem_map', ← Equiv.eq_symm_apply]
  exact mem_pants_iff_endpoints hT hcount _ _

end ExoticS4.KnotBar.Pants
