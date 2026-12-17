import ExoticS4.Paper.Manifold.PlanarHandlebodyGapCutPants
import ExoticS4.Paper.Manifold.KnotBarPantsCuffSides
import ExoticS4.Paper.Manifold.KnotBarPantsRefinementUniqueness

/-! # Face incidence of the real-gap cut components

The integral boundary relation gives a triangle for each component.
Connectedness excludes repetition, and the two sides of each cuff give
double incidence. The refinement uniqueness theorem then identifies the
triangles with the prescribed faces (X 1489–1504).
-/

open Set Function
open scoped Manifold ContDiff BigOperators

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

private abbrev Side {n : ℕ} (v : ConnectedComponents (drawingGapCut n)) :=
  {s : Pants.Edge n × Bool // drawingGapCutSideComponent s.1 s.2 = v}

private structure CutTriangle {n : ℕ} (v : ConnectedComponents (drawingGapCut n)) where
  vertices : Finset (Pants.Vertex n)
  card : vertices.card = 3
  clique : (vertices : Set (Pants.Vertex n)).Pairwise Pants.Adjacent
  incidence (e : Pants.Edge n) :
    Pants.edgeVertices e ⊆ vertices ↔ ∃ s : Side v, s.val.1 = e
  sides_injective : Injective (fun s : Side v ↦ s.val.1)

private theorem pair_eq_of_mem_triple {V : Type*} [DecidableEq V] {x y z p q : V}
    (hp : p ∈ ({x, y, z} : Finset V)) (hq : q ∈ ({x, y, z} : Finset V)) (hne : p ≠ q) :
    ({p, q} : Finset V) = {x, y} ∨ ({p, q} : Finset V) = {y, z} ∨
      ({p, q} : Finset V) = {z, x} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | simp [Finset.pair_comm, or_comm]

private theorem adjacent_of_edgeVertices_eq {n : ℕ} {e : Pants.Edge n} {p q : Pants.Vertex n}
    (h : Pants.edgeVertices e = {p, q}) (hpq : p ≠ q) : Pants.Adjacent p q := by
  refine ⟨e, ?_⟩
  have h₁ : (Pants.edge e).1 = p ∨ (Pants.edge e).1 = q := by
    have hmem : (Pants.edge e).1 ∈ ({p, q} : Finset _) := h ▸ by simp [Pants.edgeVertices]
    simpa using hmem
  have h₂ : (Pants.edge e).2 = p ∨ (Pants.edge e).2 = q := by
    have hmem : (Pants.edge e).2 ∈ ({p, q} : Finset _) := h ▸ by simp [Pants.edgeVertices]
    simpa using hmem
  have hne : (Pants.edge e).1 ≠ (Pants.edge e).2 := by
    intro he
    have hc := congrArg Finset.card h
    simp [Pants.edgeVertices, he, hpq] at hc
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    first | exact (hne (h₁.trans h₂.symm)).elim | simp [h₁, h₂, Sym2.eq_swap]

private def cutTriangle_of_cyclic {n : ℕ} {v : ConnectedComponents (drawingGapCut n)}
    (k : Fin 3 ≃ Side v) {x y z : Pants.Vertex n} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (h₀ : Pants.edgeVertices (k 0).val.1 = {x, y})
    (h₁ : Pants.edgeVertices (k 1).val.1 = {y, z})
    (h₂ : Pants.edgeVertices (k 2).val.1 = {z, x}) : CutTriangle v := by
  let T : Finset (Pants.Vertex n) := {x, y, z}
  have pairwise (p q : Pants.Vertex n) (hp : p ∈ T) (hq : q ∈ T) (hn : p ≠ q) :
      ∃ i : Fin 3, Pants.edgeVertices (k i).val.1 = {p, q} := by
    rcases pair_eq_of_mem_triple hp hq hn with h | h | h
    · exact ⟨0, h₀.trans h.symm⟩
    · exact ⟨1, h₁.trans h.symm⟩
    · exact ⟨2, h₂.trans h.symm⟩
  refine ⟨T, by simp [T, hxy, hyz, hzx.symm], ?_, ?_, ?_⟩
  · intro p hp q hq hn
    obtain ⟨i, hi⟩ := pairwise p q hp hq hn
    exact adjacent_of_edgeVertices_eq hi hn
  · intro e
    constructor
    · intro h
      have hne : (Pants.edge e).1 ≠ (Pants.edge e).2 := by
        intro he
        simpa [gapEdgePair, he] using gapEdgePair_lt e
      obtain ⟨i, hi⟩ := pairwise _ _ (h (by simp [Pants.edgeVertices]))
        (h (by simp [Pants.edgeVertices])) hne
      exact ⟨k i, Pants.edgeVertices_injective n hi⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨i, rfl⟩ := k.surjective s
      fin_cases i <;> simp [h₀, h₁, h₂, T, Finset.insert_subset_iff]
  · have h01 : (k 0).val.1 ≠ (k 1).val.1 := by
      intro h
      have he := congrArg Pants.edgeVertices h
      rw [h₀, h₁] at he
      have hm := congrArg (fun p : Finset (Pants.Vertex n) ↦ x ∈ p) he
      simp [hxy, hzx.symm] at hm
    have h12 : (k 1).val.1 ≠ (k 2).val.1 := by
      intro h
      have he := congrArg Pants.edgeVertices h
      rw [h₁, h₂] at he
      have hm := congrArg (fun p : Finset (Pants.Vertex n) ↦ y ∈ p) he
      simp [hyz, hxy.symm] at hm
    have h20 : (k 2).val.1 ≠ (k 0).val.1 := by
      intro h
      have he := congrArg Pants.edgeVertices h
      rw [h₂, h₀] at he
      have hm := congrArg (fun p : Finset (Pants.Vertex n) ↦ z ∈ p) he
      simp [hzx, hyz.symm] at hm
    have hinj : Injective (fun i : Fin 3 ↦ (k i).val.1) := by
      intro i j h
      fin_cases i <;> fin_cases j
      all_goals
        first
        | rfl
        | exact (h01 h).elim
        | exact (h01 h.symm).elim
        | exact (h12 h).elim
        | exact (h12 h.symm).elim
        | exact (h20 h).elim
        | exact (h20 h.symm).elim
    intro s t h
    obtain ⟨i, rfl⟩ := k.surjective s
    obtain ⟨j, rfl⟩ := k.surjective t
    exact congrArg k (hinj h)

private def cutTriangle {n : ℕ} (v : ConnectedComponents (drawingGapCut n)) : CutTriangle v := by
  apply Classical.choice
  classical
  let _ := Fintype.ofFinite (Side v)
  have hc : Fintype.card (Side v) = 3 :=
    Nat.card_eq_fintype_card.symm.trans (drawingGapCutComponent_pants_numbers v).2
  let k := (Fintype.equivFinOfCardEq hc).symm
  let h := drawingGapCutComponent_signed_boundary_relation v
  choose a ha hsum using h
  rw [← k.sum_comp, Fin.sum_univ_three] at hsum
  obtain ⟨x, y, z, hxy, hyz, hzx, h₀, h⟩ :=
    exists_triangle_of_signed_cuff_sum (k 0).val.1 (k 1).val.1 (k 2).val.1
      _ _ _ (ha (k 0)) (ha (k 1)) (ha (k 2)) hsum
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨cutTriangle_of_cyclic k hxy hyz hzx h₀ h₁ h₂⟩
  · let j := (Equiv.swap (1 : Fin 3) 2).trans k
    exact ⟨cutTriangle_of_cyclic j hxy hyz hzx
      (by simpa [j, Equiv.swap_apply_def] using h₀)
      (by simpa [j, Equiv.swap_apply_def] using h₁)
      (by simpa [j, Equiv.swap_apply_def] using h₂)⟩

private theorem cutSides_ne {n : ℕ} (e : Pants.Edge n) :
    drawingGapCutSideComponent e false ≠ drawingGapCutSideComponent e true := by
  intro h
  let v := drawingGapCutSideComponent e true
  let a : Side v := ⟨(e, false), h⟩
  let b : Side v := ⟨(e, true), rfl⟩
  have he := (cutTriangle v).sides_injective (show a.val.1 = b.val.1 from rfl)
  exact Bool.false_ne_true (congrArg (fun s : Side v ↦ s.val.2) he)

private theorem opposite_cut_side_of_equal_triangles {n : ℕ}
    {v w : ConnectedComponents (drawingGapCut n)} (hvw : v ≠ w)
    (ht : (cutTriangle v).vertices = (cutTriangle w).vertices)
    (e : Pants.Edge n) (s : Bool) (hv : drawingGapCutSideComponent e s = v) :
    drawingGapCutSideComponent e (!s) = w := by
  have hsub := ((cutTriangle v).incidence e).2 ⟨⟨(e, s), hv⟩, rfl⟩
  rw [ht] at hsub
  obtain ⟨⟨⟨f, t⟩, hw⟩, rfl⟩ := ((cutTriangle w).incidence e).1 hsub
  have hne : s ≠ t := by
    rintro rfl
    exact hvw (hv.symm.trans hw)
  have he : (!s) = t := by cases s <;> cases t <;> simp_all
  rw [he]
  exact hw

/-- A repeated triangle would exhaust both sides of its three cuffs, giving
a connected component of the incidence graph consisting of just those two
cut components. The full cut has more than six boundary circles
(X 1489–1504). -/
private theorem cutTriangle_injective (n : ℕ) :
    Injective (fun v : ConnectedComponents (drawingGapCut n) ↦ (cutTriangle v).vertices) := by
  classical
  intro v w ht
  by_contra hne
  have hclosed (e : Pants.Edge n) (s : Bool)
      (h : drawingGapCutSideComponent e s = v ∨ drawingGapCutSideComponent e s = w) :
      drawingGapCutSideComponent e (!s) = v ∨ drawingGapCutSideComponent e (!s) = w :=
    h.elim (fun h ↦ Or.inr (opposite_cut_side_of_equal_triangles hne ht e s h))
      (fun h ↦ Or.inl (opposite_cut_side_of_equal_triangles (Ne.symm hne) ht.symm e s h))
  have hstep {a b} (h : drawingGapCutIncidence a b) :
      (a = v ∨ a = w) ↔ (b = v ∨ b = w) := by
    obtain ⟨e, rfl, rfl⟩ := h
    exact ⟨hclosed e false, hclosed e true⟩
  have hpath {a b} (h : Relation.EqvGen drawingGapCutIncidence a b) :
      (a = v ∨ a = w) ↔ (b = v ∨ b = w) := by
    induction h with
    | rel _ _ h => exact hstep h
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h g => exact h.trans g
  let _ := Fintype.ofFinite (ConnectedComponents (drawingGapCut n))
  have hall : (Finset.univ : Finset (ConnectedComponents (drawingGapCut n))) = {v, w} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (hpath (drawingGapCutIncidence_connected v q)).mp (Or.inl rfl)
  have hcount := drawingGapCutSideCount_sum n
  dsimp only at hcount
  rw [hall, Finset.sum_insert (by simpa using hne), Finset.sum_singleton,
    (drawingGapCutComponent_pants_numbers v).2,
    (drawingGapCutComponent_pants_numbers w).2] at hcount
  simp [Pants.genus] at hcount
  omega

private def cutTriangles (n : ℕ) : Finset (Finset (Pants.Vertex n)) :=
  let _ := Fintype.ofFinite (ConnectedComponents (drawingGapCut n))
  Finset.univ.map ⟨fun v ↦ (cutTriangle v).vertices, cutTriangle_injective n⟩

private theorem mem_cutTriangles {n : ℕ} {t : Finset (Pants.Vertex n)} :
    t ∈ cutTriangles n ↔
      ∃ v : ConnectedComponents (drawingGapCut n), (cutTriangle v).vertices = t := by
  let _ := Fintype.ofFinite (ConnectedComponents (drawingGapCut n))
  constructor
  · intro h
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp h
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact Finset.mem_map.mpr ⟨v, Finset.mem_univ _, hv⟩

private theorem cutTriangles_twoIncidences (n : ℕ) :
    Pants.HasTwoIncidences (Pants.edge (n := n)) (cutTriangles n) := by
  intro e
  let v := drawingGapCutSideComponent e false
  let w := drawingGapCutSideComponent e true
  have heq : Pants.trianglesOn (Pants.edge e) (cutTriangles n) =
      {(cutTriangle v).vertices, (cutTriangle w).vertices} := by
    ext t
    simp only [Pants.trianglesOn, Finset.mem_filter, mem_cutTriangles, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨q, rfl⟩, hp, hq⟩
      obtain ⟨⟨⟨f, s⟩, h⟩, rfl⟩ := ((cutTriangle q).incidence e).1
        (by simpa [Pants.edgeVertices, Finset.insert_subset_iff] using And.intro hp hq)
      cases s <;> subst q
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · have hs := ((cutTriangle v).incidence e).2 ⟨⟨(e, false), rfl⟩, rfl⟩
        exact ⟨⟨v, rfl⟩, by simpa [Pants.edgeVertices, Finset.insert_subset_iff] using hs⟩
      · have hs := ((cutTriangle w).incidence e).2 ⟨⟨(e, true), rfl⟩, rfl⟩
        exact ⟨⟨w, rfl⟩, by simpa [Pants.edgeVertices, Finset.insert_subset_iff] using hs⟩
  rw [heq, Finset.card_pair ((cutTriangle_injective n).ne (cutSides_ne e))]

private theorem cutTriangles_dualConnected (n : ℕ) : Pants.DualConnected (cutTriangles n) := by
  intro s hs t ht
  obtain ⟨v, rfl⟩ := mem_cutTriangles.mp hs
  obtain ⟨w, rfl⟩ := mem_cutTriangles.mp ht
  let T (v : ConnectedComponents (drawingGapCut n)) := (cutTriangle v).vertices
  let R := Relation.ReflTransGen (Pants.DualAdjacent (cutTriangles n))
  have hstep {v w} (h : drawingGapCutIncidence v w) : R (T v) (T w) ∧ R (T w) (T v) := by
    obtain ⟨e, hv, hw⟩ := h
    have hpv := ((cutTriangle v).incidence e).2 ⟨⟨(e, false), hv⟩, rfl⟩
    have hpw := ((cutTriangle w).incidence e).2 ⟨⟨(e, true), hw⟩, rfl⟩
    have hne : (Pants.edge e).1 ≠ (Pants.edge e).2 := by
      intro he
      simpa [gapEdgePair, he] using gapEdgePair_lt e
    have h₁ : (Pants.edge e).1 ∈ Pants.edgeVertices e := by simp [Pants.edgeVertices]
    have h₂ : (Pants.edge e).2 ∈ Pants.edgeVertices e := by simp [Pants.edgeVertices]
    have hv' : T v ∈ cutTriangles n := mem_cutTriangles.mpr ⟨v, rfl⟩
    have hw' : T w ∈ cutTriangles n := mem_cutTriangles.mpr ⟨w, rfl⟩
    exact ⟨.single ⟨hv', hw', _, hpv h₁, _, hpv h₂, hne, hpw h₁, hpw h₂⟩,
      .single ⟨hw', hv', _, hpw h₁, _, hpw h₂, hne, hpv h₁, hpv h₂⟩⟩
  have hpath {v w} (h : Relation.EqvGen drawingGapCutIncidence v w) :
      R (T v) (T w) ∧ R (T w) (T v) := by
    induction h with
    | rel _ _ h => exact hstep h
    | refl => exact ⟨.refl, .refl⟩
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h g => exact ⟨h.1.trans g.1, g.2.trans h.2⟩
  exact (hpath (drawingGapCutIncidence_connected v w)).1

/-- Task 45 identifies the actual cut components by the prescribed pants
indices. A cuff occurs at a component exactly when its prescribed edge is
a leg of the corresponding indexed pants (X 1489–1504). -/
theorem exists_equiv_drawingGapCutComponent_indexedPants (n : ℕ) :
    ∃ E : Fin (2 * Pants.genus n - 2) ≃ ConnectedComponents (drawingGapCut n),
      ∀ P (e : Pants.Edge n), (∃ i, Pants.indexedPants n P i = Pants.edgeEquiv n e) ↔
        ∃ side, drawingGapCutSideComponent e side = E P := by
  have hc t (ht : t ∈ cutTriangles n) :
      t.card = 3 ∧ (t : Set (Pants.Vertex n)).Pairwise Pants.Adjacent := by
    obtain ⟨v, rfl⟩ := mem_cutTriangles.mp ht
    exact ⟨(cutTriangle v).card, (cutTriangle v).clique⟩
  obtain ⟨k, hk⟩ := Pants.exists_equiv_indexedPants_of_twoIncidences hc
    (cutTriangles_twoIncidences n) (cutTriangles_dualConnected n)
  let q : ConnectedComponents (drawingGapCut n) ≃ {t // t ∈ cutTriangles n} :=
    Equiv.ofBijective (fun v ↦ ⟨(cutTriangle v).vertices, mem_cutTriangles.mpr ⟨v, rfl⟩⟩)
      ⟨fun _ _ h ↦ cutTriangle_injective n (congrArg Subtype.val h), by
        rintro ⟨t, ht⟩
        obtain ⟨v, rfl⟩ := mem_cutTriangles.mp ht
        exact ⟨v, rfl⟩⟩
  refine ⟨k.trans q.symm, fun P e ↦ ?_⟩
  have hq : (cutTriangle (q.symm (k P))).vertices = (k P).val :=
    congrArg Subtype.val (q.apply_symm_apply (k P))
  rw [hk, ← hq]
  simp only [Pants.indexedEdge, Equiv.symm_apply_apply]
  let t := (cutTriangle (q.symm (k P))).vertices
  have hmem (p : Pants.Vertex n) : Pants.vertexEquiv n p ∈ t.map
      (Pants.vertexEquiv n).toEmbedding ↔ p ∈ t :=
    Finset.mem_map' (Pants.vertexEquiv n).toEmbedding
  rw [hmem, hmem]
  have hsub : Pants.edgeVertices e ⊆ t ↔
      (Pants.edge e).1 ∈ t ∧ (Pants.edge e).2 ∈ t := by
    simp [Pants.edgeVertices, Finset.insert_subset_iff]
  rw [← hsub]
  exact ((cutTriangle _).incidence e).trans ⟨fun ⟨s, hs⟩ ↦
    ⟨s.val.2, hs ▸ s.property⟩, fun ⟨s, hs⟩ ↦ ⟨⟨(e, s), hs⟩, rfl⟩⟩

/-- The ordered legs of the indexed pants correspond bijectively to the actual
cut boundary circles, labelled by the cuff and the sign of its collar
coordinate (X 1491–1496). -/
theorem exists_equiv_indexedPantsLegs_drawingGapCutSides (n : ℕ) :
    ∃ E : Fin (2 * Pants.genus n - 2) ≃ ConnectedComponents (drawingGapCut n),
      ∃ L : (Fin (2 * Pants.genus n - 2) × Fin 3) ≃ (Pants.Edge n × Bool),
        (∀ p, Pants.edgeEquiv n (L p).1 = Pants.indexedPants n p.1 p.2) ∧
        ∀ p, drawingGapCutSideComponent (L p).1 (L p).2 = E p.1 :=
  match exists_equiv_drawingGapCutComponent_indexedPants n with
  | ⟨E, hE⟩ =>
    let edge (p : Fin (2 * Pants.genus n - 2) × Fin 3) :=
      (Pants.edgeEquiv n).symm (Pants.indexedPants n p.1 p.2)
    let hasSide (p : Fin (2 * Pants.genus n - 2) × Fin 3) :=
      (hE p.1 (edge p)).mp ⟨p.2, (Equiv.apply_symm_apply _ _).symm⟩
    let leg (p : Fin (2 * Pants.genus n - 2) × Fin 3) :=
      (edge p, Classical.choose (hasSide p))
    have hlabel (p : Fin (2 * Pants.genus n - 2) × Fin 3) :
        Pants.edgeEquiv n (leg p).1 = Pants.indexedPants n p.1 p.2 :=
      Equiv.apply_symm_apply _ _
    have hcomponent (p : Fin (2 * Pants.genus n - 2) × Fin 3) :
        drawingGapCutSideComponent (leg p).1 (leg p).2 = E p.1 :=
      Classical.choose_spec (hasSide p)
    have hinj : Injective leg := fun p q h ↦
      have hP := E.injective ((hcomponent p).symm.trans
        ((congrArg (fun s : Pants.Edge n × Bool ↦ drawingGapCutSideComponent s.1 s.2) h).trans
          (hcomponent q)))
      have he := (hlabel p).symm.trans
        ((congrArg (fun s : Pants.Edge n × Bool ↦ Pants.edgeEquiv n s.1) h).trans (hlabel q))
      Prod.ext hP (Pants.pants_injective ((Pants.faceEquiv n).symm q.1)
        ((Pants.edgeEquiv n).injective (by simpa only [Pants.indexedPants, hP] using he)))
    have hsurj : Surjective leg := fun (e, b) ↦
      match E.surjective (drawingGapCutSideComponent e b) with
      | ⟨P, hP⟩ =>
        match (hE P e).mpr ⟨b, hP.symm⟩ with
        | ⟨i, hi⟩ =>
          let s : Side (E P) := ⟨leg (P, i), hcomponent (P, i)⟩
          let t : Side (E P) := ⟨(e, b), hP.symm⟩
          have he : s.val.1 = t.val.1 :=
            (Pants.edgeEquiv n).injective ((hlabel (P, i)).trans hi)
          ⟨(P, i), congrArg Subtype.val ((cutTriangle (E P)).sides_injective he)⟩
    ⟨E, Equiv.ofBijective leg ⟨hinj, hsurj⟩, hlabel, hcomponent⟩

/-- Assemble the indexed compact pants from the smooth classification of
the actual genus-zero components with three boundary circles. The given
diffeomorphisms are the classification input. The cuff incidence and
Euler counts have already been proved (X 1489–1496). -/
theorem exists_indexed_drawingGapCutPants (n : ℕ)
    (charts : ChartedSpace (EuclideanHalfSpace 2) (↥StandardMarking.compactPants)) :
    let _ := charts
    (∀ v : ConnectedComponents (drawingGapCut n),
      OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic ℚ
        (drawingGapCutComponent v) (-1) →
      drawingGapCutSideCount v = 3 →
      Nonempty (↥v.opens ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ↥StandardMarking.compactPants)) →
    ∃ E : Fin (2 * Pants.genus n - 2) ≃ ConnectedComponents (drawingGapCut n),
      (∀ P, Nonempty (↥(E P).opens ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ↥StandardMarking.compactPants)) ∧
      ∀ P (e : Pants.Edge n), (∃ i, Pants.indexedPants n P i = Pants.edgeEquiv n e) ↔
        ∃ side, drawingGapCutSideComponent e side = E P := by
  dsimp only
  let _ := charts
  intro classify
  obtain ⟨E, hE⟩ := exists_equiv_drawingGapCutComponent_indexedPants n
  exact ⟨E, fun P ↦ classify (E P) (drawingGapCutComponent_pants_numbers (E P)).1
    (drawingGapCutComponent_pants_numbers (E P)).2, hE⟩

end ExoticS4.KnotBar.PlanarHandlebody
