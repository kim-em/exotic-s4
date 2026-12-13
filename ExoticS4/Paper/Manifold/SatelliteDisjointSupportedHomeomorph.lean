import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Homeomorph.Defs

/-!
# Composition of homeomorphisms with disjoint supports

For a finite family, the composition agrees with each homeomorphism on its
assigned disjoint set and fixes the complement of the union of the supports.
-/

open Set

namespace ExoticS4.KnotBar.Satellite

/-- Compose finitely many homeomorphisms that fix the complements of subsets of
pairwise disjoint sets. The composition agrees with each homeomorphism on its
corresponding disjoint set and fixes the complement of the union of the subsets.
This applies to the boundary comparison in Paper X, lines 652–656 and 864–883. -/
theorem exists_disjointSupportedHomeomorph {M ι : Type*} [TopologicalSpace M]
    [Finite ι] {U S : ι → Set M} (e : ι → M ≃ₜ M)
    (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hsub : ∀ i, S i ⊆ U i) (hfix : ∀ i, EqOn (e i) id (S i)ᶜ) :
    ∃ a : M ≃ₜ M, (∀ i, EqOn a (e i) (U i)) ∧ EqOn a id (⋃ i, S i)ᶜ := by
  classical
  have hoff {i x} (hx : x ∉ U i) : e i x = x :=
    hfix i (fun hs ↦ hx (hsub i hs))
  have hmaps {i x} (hx : x ∈ U i) : e i x ∈ U i := by
    by_contra hy
    have he : e i x = x := (e i).injective (hoff hy)
    apply hy
    rwa [he]
  have aux (s : Finset ι) :
      ∃ a : M ≃ₜ M, (∀ i ∈ s, EqOn a (e i) (U i)) ∧
        ∀ x, (∀ i ∈ s, x ∉ S i) → a x = x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl M, by simp, fun _ _ ↦ rfl⟩
    | @insert i s hi ih =>
      obtain ⟨a, ha, hafix⟩ := ih
      refine ⟨(e i).trans a, ?_, ?_⟩
      · intro j hj x hx
        rcases Finset.mem_insert.mp hj with rfl | hj
        · apply hafix
          intro k hk hsk
          exact disjoint_left.mp (hdisj (ne_of_mem_of_not_mem hk hi)) (hsub k hsk) (hmaps hx)
        · change a (e i x) = e j x
          have hxi : x ∉ U i :=
            fun h ↦ disjoint_left.mp (hdisj (ne_of_mem_of_not_mem hj hi)) hx h
          rw [hoff hxi]
          exact ha j hj hx
      · intro x hx
        change a (e i x) = x
        rw [hfix i (hx i (Finset.mem_insert_self i s))]
        exact hafix x (fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨a, ha, hafix⟩ := aux (Finset.univ : Finset ι)
  exact ⟨a, fun i ↦ ha i (Finset.mem_univ _),
    fun x hx ↦ hafix x (fun i _ hs ↦ hx (mem_iUnion_of_mem i hs))⟩

end ExoticS4.KnotBar.Satellite
