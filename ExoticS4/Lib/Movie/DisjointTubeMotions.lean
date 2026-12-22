/- Simultaneous smooth motions in disjoint tubes (F l.596–598, 1272–1283). -/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic

/-!
# Simultaneous supported smooth motions

A finite family of diffeotopies supported in pairwise disjoint sets has one
simultaneous composite agreeing with each motion on its whole supporting set.
The agreement holds at every time, including on normal neighbourhoods.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function TauCeti
open scoped Manifold ContDiff Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- A diffeotopy fixing a set's complement preserves that set at every time
(F l.596–598). -/
theorem diffeotopy_mapsTo_of_fix_compl (Φ : Diffeotopy (𝓡 3) ∞ E3) {U : Set E3}
    (hfix : ∀ t y, y ∉ U → Φ (t, y) = y) (t : unitInterval) :
    MapsTo (fun y => Φ (t, y)) U U := by
  intro x hx
  by_contra hn
  have heq : Φ (t, x) = x := (Φ.timeSlice t).injective
    (by simpa only [Diffeomorph.coe_toEquiv, Diffeotopy.timeSlice_apply] using hfix t _ hn)
  exact hn (heq.symm ▸ hx)

/-- Finitely many compactly supported smooth motions in disjoint sets combine
into one motion agreeing with each on its whole set at every time. In particular,
agreement on a normal disc is retained (F l.596–598, 1272–1283). -/
theorem exists_simultaneous_diffeotopy {n : ℕ} (U : Fin n → Set E3)
    (hU : Pairwise (fun i j => Disjoint (U i) (U j)))
    (Ψ : Fin n → Diffeotopy (𝓡 3) ∞ E3)
    (hcompact : ∀ i, ∃ K : Set E3, IsCompact K ∧ ∀ t y, y ∉ K → Ψ i (t, y) = y)
    (hfix : ∀ i t y, y ∉ U i → Ψ i (t, y) = y) :
    ∃ Φ : Diffeotopy (𝓡 3) ∞ E3, ∃ K : Set E3, IsCompact K ∧
      (∀ t y, y ∉ K → Φ (t, y) = y) ∧
      (∀ i t y, y ∈ U i → Φ (t, y) = Ψ i (t, y)) ∧
      ∀ t y, (∀ i, y ∉ U i) → Φ (t, y) = y := by
  have stage (k : ℕ) (hk : k ≤ n) :
      ∃ Φ : Diffeotopy (𝓡 3) ∞ E3, ∃ K : Set E3, IsCompact K ∧
        (∀ t y, y ∉ K → Φ (t, y) = y) ∧
        (∀ i : Fin n, i.val < k → ∀ t y, y ∈ U i → Φ (t, y) = Ψ i (t, y)) ∧
        ∀ t y, (∀ i : Fin n, i.val < k → y ∉ U i) → Φ (t, y) = y := by
    induction k with
    | zero => exact ⟨Diffeotopy.refl _ _ _, ∅, isCompact_empty,
        fun t y _ => Diffeotopy.refl_apply (t, y),
        fun i hi => (Nat.not_lt_zero _ hi).elim,
        fun t y _ => Diffeotopy.refl_apply (t, y)⟩
    | succ k ih =>
      obtain ⟨Φ, K, hK, hout, hΦ, hΦfix⟩ := ih (by omega)
      let a : Fin n := ⟨k, by omega⟩
      obtain ⟨Ka, hKa, hKaout⟩ := hcompact a
      refine ⟨Φ.trans (Ψ a), K ∪ Ka, hK.union hKa,
        fun t y hy => (Diffeotopy.trans_apply Φ (Ψ a) (t, y)).trans
          ((congrArg (fun x => Ψ a (t, x)) (hout t y (fun h => hy (Or.inl h)))).trans
            (hKaout t y (fun h => hy (Or.inr h)))), ?_,
        fun t y hy => (Diffeotopy.trans_apply Φ (Ψ a) (t, y)).trans
          ((congrArg (fun x => Ψ a (t, x))
            (hΦfix t y (fun i hi => hy i (Nat.lt_succ_of_lt hi)))).trans
              (hfix a t y (hy a (Nat.lt_succ_self k))))⟩
      intro i hi t y hy
      rcases eq_or_ne i a with rfl | hia
      · exact (Diffeotopy.trans_apply Φ (Ψ a) (t, y)).trans
          (congrArg (fun x => Ψ a (t, x)) (hΦfix t y (fun j hj hjy =>
            Set.disjoint_left.mp
              (hU (show j ≠ a from fun hja => hj.ne (congrArg Fin.val hja))) hjy hy)))
      · have hik : i.val < k := lt_of_le_of_ne (Nat.le_of_lt_succ hi)
          (fun hv => hia (Fin.ext hv))
        exact (Diffeotopy.trans_apply Φ (Ψ a) (t, y)).trans
          ((congrArg (fun x => Ψ a (t, x)) (hΦ i hik t y hy)).trans
            (hfix a t _ (fun h => Set.disjoint_left.mp (hU hia)
              (diffeotopy_mapsTo_of_fix_compl (Ψ i) (hfix i) t hy) h)))
  exact (stage n le_rfl).elim fun Φ ⟨K, hK, hout, hΦ, hΦfix⟩ =>
    ⟨Φ, K, hK, hout, fun i => hΦ i i.isLt,
      fun t y hy => hΦfix t y (fun i _ => hy i)⟩

end ExoticS4.Movie
