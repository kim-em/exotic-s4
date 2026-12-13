import ExoticS4.Paper.Manifold.KnotBarModelPants
import ExoticS4.Paper.Manifold.ModelPantsConnected

/-! # Connectedness of the C7 smooth model surface

An explicit spanning tree of the original dual graph and the paths through
the subdivided triangle connect all pants in every genus `27 + n`
(X 1489–1504). Thus the computed Euler characteristic is that of a connected
compact oriented smooth surface.
-/

set_option maxRecDepth 16384

open Set Topology

namespace ExoticS4.KnotBar.Pants

namespace Seed

private def dualParent : Fin 52 → Fin 52 :=
  ![0, 0, 0, 2, 3, 3, 8, 8, 0, 1,
    9, 10, 13, 7, 9, 10, 15, 12, 19, 14,
    15, 23, 23, 16, 22, 27, 27, 18, 29, 31,
    31, 20, 21, 24, 33, 28, 37, 32, 37, 34,
    41, 36, 41, 38, 43, 46, 40, 46, 49, 42,
    49, 47]

private def dualDepth : Fin 52 → ℕ :=
  ![0, 1, 1, 2, 3, 3, 2, 2, 1, 2,
    3, 4, 4, 3, 3, 4, 5, 5, 5, 4,
    5, 7, 7, 6, 8, 7, 7, 6, 8, 7,
    7, 6, 8, 9, 10, 9, 10, 9, 10, 11,
    12, 11, 12, 11, 12, 14, 13, 14, 14, 13,
    14, 15]

private def dualLegs : Fin 52 → Fin 3 × Fin 3 :=
  ![(0, 0), (2, 1), (1, 2), (0, 0), (2, 1), (1, 2), (2, 1), (1, 2), (0, 0), (2, 0),
    (0, 1), (0, 2), (2, 0), (2, 0), (2, 0), (2, 1), (0, 1), (2, 1), (2, 0), (2, 1),
    (2, 0), (2, 1), (1, 2), (0, 1), (0, 0), (2, 1), (1, 2), (0, 1), (2, 0), (2, 1),
    (1, 2), (0, 1), (2, 0), (2, 1), (0, 1), (2, 1), (2, 0), (2, 1), (0, 1), (2, 1),
    (2, 0), (2, 1), (0, 1), (2, 1), (0, 1), (1, 2), (0, 1), (2, 1), (1, 2), (0, 1),
    (2, 1), (0, 0)]

private theorem dual_spanningTree : ∀ P, P ≠ 0 →
    dualParent P ≠ 51 ∧ dualDepth (dualParent P) < dualDepth P ∧
    pants P (dualLegs P).1 = pants (dualParent P) (dualLegs P).2 := by decide

end Seed

private noncomputable def modelPantsBase (n : ℕ) (P : Face n) : ModelSurface n :=
  ModelPants.pantsBase (indexedCuffSideEquiv n) (faceEquiv n P)

private theorem modelJoined_of_edge {n : ℕ} {P Q : Face n} {r s : Fin 3}
    (h : pants P r = pants Q s) : Joined (modelPantsBase n P) (modelPantsBase n Q) := by
  apply ModelPants.joined_pants_of_edge (indexedCuffSideEquiv n) (r := r) (s := s)
  simpa only [indexedCuffSideEquiv_fst, indexedPants, Equiv.symm_apply_apply] using
    congrArg (edgeEquiv n) h

private theorem modelJoined_old (n : ℕ) (P : Fin 52) :
    Joined (modelPantsBase n (.inl P)) (modelPantsBase n (.inl 0)) := by
  suffices ∀ d, ∀ P, Seed.dualDepth P = d →
      Joined (modelPantsBase n (.inl P)) (modelPantsBase n (.inl 0)) from this _ P rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P hP
    by_cases hzero : P = 0
    · subst P; exact Joined.refl _
    obtain ⟨hne, hlt, he⟩ := Seed.dual_spanningTree P hzero
    apply Joined.trans (y := modelPantsBase n (.inl (Seed.dualParent P)))
    · apply modelJoined_of_edge (r := (Seed.dualLegs P).1) (s := (Seed.dualLegs P).2)
      by_cases hP' : P = 51
      · subst P
        simp [pants, Seed.dualLegs, Seed.dualParent, Seed.pants]
      · simpa only [pants, ite_eq_right hP', ite_eq_right hne, Sum.inl.injEq] using
          congrArg (Sum.inl : Fin 78 → Edge n) he
    · exact ih _ (hP ▸ hlt) _ rfl

private theorem modelJoined_new_zero {n : ℕ} (j : Fin n) :
    Joined (modelPantsBase n (.inr (j, 0))) (modelPantsBase n (.inl 0)) := by
  suffices ∀ d, ∀ j : Fin n, j.val = d →
      Joined (modelPantsBase n (.inr (j, 0))) (modelPantsBase n (.inl 0)) from this _ j rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro j hj
    by_cases hzero : j.val = 0
    · apply Joined.trans (y := modelPantsBase n (.inl 48))
      · apply modelJoined_of_edge (r := 0) (s := 0)
        simp [pants, side, hzero, Seed.pants]
      · exact modelJoined_old n 48
    · let k : Fin n := ⟨j.val - 1, by omega⟩
      apply Joined.trans (y := modelPantsBase n (.inr (k, 0)))
      · apply modelJoined_of_edge (r := 0) (s := 2)
        simp only [pants, Matrix.cons_val_zero, Matrix.cons_val_two, side,
          Fin.val_castSucc, hzero]
        rfl
      · exact ih k.val (by dsimp [k]; omega) k rfl

/-- The smooth C7 model surface is path connected for every genus `27+n`
(X 1489–1504). -/
instance (n : ℕ) : PathConnectedSpace (ModelSurface n) := by
  apply ModelPants.pathConnectedSpace_of_joined (indexedCuffSideEquiv n) (faceEquiv n (.inl 0))
  intro i
  obtain ⟨P, rfl⟩ := (faceEquiv n).surjective i
  cases P with
  | inl P => exact modelJoined_old n P
  | inr p =>
    obtain ⟨j, t⟩ := p
    apply Joined.trans (y := modelPantsBase n (.inr (j, 0)))
    · exact modelJoined_of_edge (r := 1) (s := 1) (by simp [pants])
    · exact modelJoined_new_zero j

end ExoticS4.KnotBar.Pants
