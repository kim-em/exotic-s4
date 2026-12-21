import ExoticS4.Paper.Manifold.KnotBarCuffNontrivial

/-!
# Distinct geometric edges of the C7 triangulation

The incidence labels at X 1489–1496 are faithful to the actual unoriented
edges. This is needed to prove disjointness of their boundary meridians.
-/

open Set

namespace ExoticS4.KnotBar.Pants

private theorem Seed.edge_injective : Function.Injective Seed.edge := by
  decide +kernel

private theorem Seed.edge_order : ∀ e, (Seed.edge e).1.val < (Seed.edge e).2.val := by
  decide +kernel

private def vertexIndex {n : ℕ} : Vertex n → ℕ
  | .inl v => v.val
  | .inr v => 28 + v.val

private theorem tip_ne_fixed {n : ℕ} (j : Fin (n + 1)) :
    tip j ≠ .inl 20 ∧ tip j ≠ .inl 16 :=
  if hj : j.val = 0 then by simp [tip, hj] else by simp [tip, hj]

private theorem newFirst_injective {n : ℕ} (j : Fin n) :
    Function.Injective (![.inl 20, .inl 16, tip j.castSucc] : Fin 3 → Vertex n) := by
  apply Set.injOn_univ.mp
  simpa only [Finset.coe_univ] using
    (show Set.InjOn (![.inl 20, .inl 16, tip j.castSucc] : Fin 3 → Vertex n)
      (↑(Finset.univ : Finset (Fin 3))) from Finset.card_image_iff.mp (by
        simpa [Fin.univ_succ] using Finset.card_triple_eq_three_iff.mpr
          ⟨by simp, (tip_ne_fixed j.castSucc).1.symm, (tip_ne_fixed j.castSucc).2.symm⟩))

private theorem vertexIndex_tip {n : ℕ} (j : Fin (n + 1)) :
    vertexIndex (tip j) < 28 + j.val :=
  if hj : j.val = 0 then by simp [tip, vertexIndex, hj]
  else by simpa only [tip, hj, ↓reduceDIte, vertexIndex] using
    Nat.add_lt_add_left (Nat.sub_lt (Nat.pos_of_ne_zero hj) (by decide : 0 < 1)) 28

private theorem edge_endpoint_order {n : ℕ} (e : Edge n) :
    vertexIndex (edge e).1 < vertexIndex (edge e).2 := by
  cases e with
  | inl e => exact Seed.edge_order e
  | inr p =>
    rcases p with ⟨j, t⟩
    fin_cases t
    · exact (show 20 < 28 + j.val by omega)
    · exact (show 16 < 28 + j.val by omega)
    · exact vertexIndex_tip j.castSucc

private theorem edge_injective {n : ℕ} : Function.Injective (edge (n := n)) := by
  intro e f h
  cases e with
  | inl e =>
    cases f with
    | inl f =>
      exact congrArg Sum.inl (Seed.edge_injective
        (Prod.ext (Sum.inl_injective (congrArg Prod.fst h))
          (Sum.inl_injective (congrArg Prod.snd h))))
    | inr f => exact False.elim (Sum.inl_ne_inr
        (congrArg (fun p : Vertex n × Vertex n => p.2) h))
  | inr e =>
    cases f with
    | inl f => exact False.elim (Sum.inr_ne_inl
        (congrArg (fun p : Vertex n × Vertex n => p.2) h))
    | inr f =>
      have hj : e.1 = f.1 := Sum.inr_injective (congrArg Prod.snd h)
      exact congrArg Sum.inr (Prod.ext hj (newFirst_injective f.1
        (by simpa only [edge, hj] using congrArg Prod.fst h)))

/-- Distinct labels specify distinct geometric unoriented edges
(X 1489–1496). -/
theorem edgeVertices_injective (n : ℕ) : Function.Injective (edgeVertices (n := n)) := by
  intro e f h
  have hs : ({(edge e).1, (edge e).2} : Set (Vertex n)) = {(edge f).1, (edge f).2} := by
    simpa only [edgeVertices, Finset.coe_insert, Finset.coe_singleton] using
      congrArg (fun s : Finset (Vertex n) => (s : Set (Vertex n))) h
  exact (Set.pair_eq_pair_iff.mp hs).elim
    (fun hp => edge_injective (Prod.ext hp.1 hp.2))
    (fun hp => False.elim ((lt_asymm (edge_endpoint_order e))
      (by simpa only [← hp.1, ← hp.2] using edge_endpoint_order f)))

end ExoticS4.KnotBar.Pants
