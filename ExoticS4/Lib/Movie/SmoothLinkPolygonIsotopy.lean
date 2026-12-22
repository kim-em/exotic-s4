/- Simultaneous relative polygonal comparisons of links (F l.582–586, 1189–1195). -/
module

public import ExoticS4.Lib.Movie.SupportedInscribed
public import Mathlib.Order.Filter.Bases.Finite

/-!
# One ambient isotopy for the whole inscribed link

The component isotopies have disjoint prescribed supports. Their finite composite
therefore carries every original component to its own polygon simultaneously.
This preserves the entire link type, including linking between components.
Smooth normal germs and oriented diagram realization require further constructions.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function TauCeti Topology
open scoped Manifold ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
private theorem simultaneous_of_supported {n : ℕ} (A B U : Fin n → Set V)
    (hU : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hA : ∀ i, A i ⊆ U i)
    (h : ∀ i, ∃ Φ : AmbientIsotopy V, Φ.final '' A i = B i ∧
      ∀ t x, x ∉ U i → Φ.toContinuousMap (t, x) = x) :
    ∃ Φ : AmbientIsotopy V, (∀ i, Φ.final '' A i = B i) ∧
      ∀ t x, (∀ i, x ∉ U i) → Φ.toContinuousMap (t, x) = x := by
  have hB (i : Fin n) : B i ⊆ U i := by
    obtain ⟨Φ, hΦ, hfix⟩ := h i
    exact hΦ ▸ (image_subset_iff.mpr ((AmbientIsotopy.mapsTo_final_of_forall_notMem (Φ := Φ)
      (Subset.refl (U i))
      fun x hx => by rw [AmbientIsotopy.final_apply]; exact hfix 1 x hx).mono_left (hA i)))
  have stage (k : ℕ) (hk : k ≤ n) : ∃ Φ : AmbientIsotopy V,
      (∀ i : Fin n, i.val < k → Φ.final '' A i = B i) ∧
      ∀ t x, (∀ i : Fin n, i.val < k → x ∉ U i) → Φ.toContinuousMap (t, x) = x := by
    induction k with
    | zero => exact ⟨AmbientIsotopy.refl V, fun i hi => (Nat.not_lt_zero i.val hi).elim,
        fun t x _ => AmbientIsotopy.refl_apply (t, x)⟩
    | succ k ih =>
      obtain ⟨Φ, hΦ, hΦfix⟩ := ih (by omega)
      let a : Fin n := ⟨k, by omega⟩
      obtain ⟨Ψ, hΨ, hΨfix⟩ := h a
      have hfixA : Φ.final '' A a = A a := Set.EqOn.image_eq_self fun x hx => by
        simpa only [AmbientIsotopy.final_apply, id_eq] using hΦfix 1 x
          (fun i hi hxi => Set.disjoint_left.mp
            (hU (show i ≠ a from fun hia => hi.ne (congrArg Fin.val hia))) hxi (hA a hx))
      refine ⟨Φ.trans Ψ, ?_, ?_⟩
      · intro i hi
        rw [Set.image_congr (fun x _ => AmbientIsotopy.final_trans Φ Ψ x), ← image_image]
        by_cases hia : i = a
        · simpa only [hia, hfixA] using hΨ
        · have hik : i.val < k := lt_of_le_of_ne (Nat.le_of_lt_succ hi)
            (fun hv => hia (Fin.ext hv))
          simpa only [hΦ i hik] using (show Ψ.final '' B i = B i from
            Set.EqOn.image_eq_self fun x hx => by
              simpa only [AmbientIsotopy.final_apply, id_eq] using
                hΨfix 1 x (fun hxa => Set.disjoint_left.mp (hU hia) (hB i hx) hxa))
      · exact fun t x hx => (AmbientIsotopy.trans_apply Φ Ψ (t, x)).trans
          ((congrArg (fun y => Ψ.toContinuousMap (t, y))
            (hΦfix t x (fun i hi => hx i (Nat.lt_succ_of_lt hi)))).trans
              (hΨfix t x (hx a (Nat.lt_succ_self k))))
  exact (stage n le_rfl).elim fun Φ ⟨hΦ, hfix⟩ =>
    ⟨Φ, fun i => hΦ i i.isLt, fun t x hx => hfix t x (fun i _ => hx i)⟩

namespace SmoothLinkPolygons

variable {n : ℕ} (K : SmoothLinkEmbedding 𝓘(ℝ, V) V n)

/-- Pairwise disjoint open neighbourhoods of every original component exist,
including for an empty link. F l.582–586, 1189–1195. -/
theorem exists_disjoint_open : ∃ U : Fin n → Set V,
    (∀ i, IsOpen (U i) ∧ Set.range (K i) ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  have hdisj : Pairwise (fun i j =>
      Disjoint (𝓝ˢ (Set.range (K i))) (𝓝ˢ (Set.range (K j)))) := fun i j hij =>
    disjoint_nhdsSet_nhdsSet (isCompact_range (K i).contMDiff.continuous).isClosed
      (isCompact_range (K j).contMDiff.continuous).isClosed (K.pairwiseDisjoint_range hij)
  exact hdisj.exists_mem_filter_basis_of_disjoint (fun i => hasBasis_nhdsSet (Set.range (K i)))

/-- Every sufficiently fine common mesh admits one ambient isotopy sending all
original component images to their own polygons simultaneously, and fixing the
complement of their prescribed disjoint neighbourhoods at every time.
F l.582–586, 1189–1195. -/
theorem eventually_exists_simultaneous_in_open (U : Fin n → Set V)
    (hU : ∀ i, IsOpen (U i)) (hKU : ∀ i, Set.range (K i) ⊆ U i)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) :
    ∀ᶠ m in atTop, ∃ Φ : AmbientIsotopy V,
      (∀ i, Φ.final '' Set.range (K i) =
        (Polygon.inscribed (K i ∘ Circle.exp) (2 * Real.pi) m).boundary ℝ) ∧
        ∀ t x, (∀ i, x ∉ U i) → Φ.toContinuousMap (t, x) = x := by
  exact (Filter.eventually_all.mpr fun i =>
    SupportedInscribed.eventually_exists_circle_in_open (K i) (hU i) (hKU i)).mono
    fun m hΦ => simultaneous_of_supported (fun i => Set.range (K i))
      (fun i => (Polygon.inscribed (K i ∘ Circle.exp) (2 * Real.pi) m).boundary ℝ)
      U hdisj hKU hΦ

/-- The simultaneous polygonal comparison is relative to arbitrary prescribed
component neighbourhoods, which need not themselves be disjoint. Disjoint
subneighbourhoods are constructed from the original compact component images.
F l.582–586, 1189–1195. -/
theorem eventually_exists_simultaneous (U : Fin n → Set V)
    (hU : ∀ i, IsOpen (U i)) (hKU : ∀ i, Set.range (K i) ⊆ U i) :
    ∀ᶠ m in atTop, ∃ Φ : AmbientIsotopy V,
      (∀ i, Φ.final '' Set.range (K i) =
        (Polygon.inscribed (K i ∘ Circle.exp) (2 * Real.pi) m).boundary ℝ) ∧
        ∀ t x, (∀ i, x ∉ U i) → Φ.toContinuousMap (t, x) = x := by
  obtain ⟨W, hW, hdisj⟩ := exists_disjoint_open K
  exact (eventually_exists_simultaneous_in_open K (fun i => W i ∩ U i)
    (fun i => (hW i).1.inter (hU i))
    (fun i x hx => ⟨(hW i).2 hx, hKU i hx⟩)
    (fun i j hij => (hdisj hij).mono inter_subset_left inter_subset_left)).mono
    fun _ ⟨Φ, hΦ, hfix⟩ => ⟨Φ, hΦ, fun t x hx => hfix t x (fun i hxi => hx i hxi.2)⟩

end SmoothLinkPolygons

end ExoticS4.Movie
