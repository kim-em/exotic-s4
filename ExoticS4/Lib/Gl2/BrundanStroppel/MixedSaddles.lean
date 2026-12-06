module

public import ExoticS4.Lib.Gl2.BrundanStroppel.CornerBasis
public import ExoticS4.Lib.Gl2.BrundanStroppel.WeightOrder
public import ExoticS4.Lib.Gl2.Saddle

/-!
# The product of two different undotted saddles

For distinct transpositions, the second saddle merges two circles of the first
saddle closure. Their product is the undotted basis generator, with coefficient
one. This is the reduced matching product in X 3987–3996 before reading its
oriented middle label.
-/

public section

namespace ExoticS4.Gl2

open CategoryTheory Equiv

private theorem not_sameCycle_of_swap_ne {O : Type*} [DecidableEq O] {p q u v : O}
    (huv : u ≠ v) (h : swap p q ≠ swap u v) : ¬ (swap p q).SameCycle u v := by
  intro hc
  have hv := (eq_or_eq_swap_of_sameCycle hc).resolve_left huv.symm
  by_cases hup : u = p
  · subst u
    rw [swap_apply_left] at hv
    exact h (hv ▸ rfl)
  by_cases huq : u = q
  · subst u
    rw [swap_apply_right] at hv
    exact h (hv ▸ swap_comm p q)
  rw [swap_apply_of_ne_of_ne hup huq] at hv
  exact huv hv.symm

namespace Arc₀

variable {O : Type*} [Fintype O] [DecidableEq O]
  {R k : Type*} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal)

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- The undotted saddle has quantum degree one since its transposition identifies
exactly two otherwise separate circles (X 3987–3996). -/
theorem degree_empty_of_swap {a b : Arc P k O} {p q : O}
    (h : b.perm⁻¹ * a.perm = swap p q) (hpq : p ≠ q) :
    degree a b ∅ = 1 := by
  classical
  unfold degree circles
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
  have hc : Fintype.card (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) =
      Fintype.card {i : O // i ≠ q} := by
    rw [h]
    exact (Fintype.card_congr (swapCycleEquiv hpq)).symm
  have hsize := Fintype.card_subtype_compl (fun i : O => i = q)
  have hone : Fintype.card {i : O // i = q} = 1 := Fintype.card_unique
  rw [hone] at hsize
  rw [hc]
  have hsub : Nat.card {i : O // i ≠ q} = Fintype.card {i : O // i ≠ q} :=
    Nat.card_eq_fintype_card
  rw [← hsub]
  simp only [← Nat.card_eq_fintype_card] at hsize ⊢
  change Nat.card {i : O // i ≠ q} = Nat.card O - 1 at hsize
  let : Nonempty O := ⟨q⟩
  have hpos : 1 ≤ Nat.card O := Nat.card_pos
  rw [hsize, Int.ofNat_sub hpos]
  simp
/-- Two distinct consecutive undotted saddles multiply to the undotted matching
basis vector. The formula holds when their supports overlap in a sheet and when
they are disjoint (X 3987–3996). -/
theorem dotted₀_empty_comp_of_swap_ne {a b c : Arc P k O} {p q u v : O}
    (h₁ : b.perm⁻¹ * a.perm = swap p q)
    (h₂ : c.perm⁻¹ * b.perm = swap u v)
    (huv : u ≠ v) (hne : swap p q ≠ swap u v) :
    dotted₀ hT a b ∅ ≫ dotted₀ hT b c ∅ = dotted₀ hT a c ∅ := by
  unfold dotted₀
  change (reduce P k O).map (homBasis hT a b (0, ∅)) ≫
    (reduce P k O).map (homBasis hT b c (0, ∅)) = (reduce P k O).map (homBasis hT a c (0, ∅))
  rw [← Functor.map_comp]
  apply congrArg (reduce P k O).map
  apply Subtype.ext
  rw [Arc.comp_val, P.homBasis_apply, P.homBasis_apply, P.homBasis_apply]
  simp only [pow_zero, one_mul, Pigments.dotted, Finset.prod_empty, mul_one]
  have hc : ¬ (b.perm⁻¹ * a.perm).SameCycle u v := h₁.symm ▸ not_sameCycle_of_swap_ne huv hne
  rw [h₂, P.lam_mul_lam_swap_mul_theta_of_not_sameCycle _ huv hc, ← h₂]
  congr 1
  group

end Arc₀

namespace BrundanStroppel


variable {m : ℕ}

/-- A degree-one diagram has a degree-zero side, which determines its middle
weight (Brundan–Stroppel I, §2; X 4001–4007). -/
theorem weight_eq_end_of_degree_one {a b : Weight m} (d : ExtendedHomDiagram a b)
    (hd : d.degree = 1) : d.val = a ∨ d.val = b := by
  change (cups a).degree d.val + (cups b).degree d.val = 1 at hd
  by_cases ha : (cups a).degree d.val = 0
  · exact Or.inl ((cups a).weight_eq_of_degree_zero d.property.1 (cups_oriented a)
      ha (cups_degree_zero a))
  · have hb : (cups b).degree d.val = 0 := by omega
    exact Or.inr ((cups b).weight_eq_of_degree_zero d.property.2 (cups_oriented b)
      hb (cups_degree_zero b))

/-- A degree-one bar slot has at most one oriented basis label. If both outer
weights oriented each other's cups, the strict rank inequalities would contradict
one another (Brundan–Stroppel I, §2; X 4001–4007). -/
theorem degree_one_hom_subsingleton (a b : Weight m) :
    Subsingleton {d : ExtendedHomDiagram a b // d.degree = 1} := by
  have he (ha : (cups a).Oriented b) (hb : (cups b).Oriented a) : a = b := by
    by_contra hn
    exact (CupDiagram.rank_lt_of_oriented_ne a b ha hn).not_gt
      (CupDiagram.rank_lt_of_oriented_ne b a hb (Ne.symm hn))
  constructor
  intro x y
  apply Subtype.ext
  apply Subtype.ext
  have h₁ := weight_eq_end_of_degree_one x.val x.property
  have h₂ := weight_eq_end_of_degree_one y.val y.property
  rcases h₁ with ha | hb <;> rcases h₂ with ha' | hb'
  · exact ha.trans ha'.symm
  · exact ha.trans ((he (hb' ▸ y.val.property.1) (ha ▸ x.val.property.2)).trans hb'.symm)
  · exact hb.trans ((he (hb ▸ x.val.property.1) (ha' ▸ y.val.property.2)).symm.trans ha'.symm)
  · exact hb.trans hb'.symm

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) (r : Matching m)

/-- The product of distinct undotted saddles in the oriented coordinates of the
actual reduced matching Hom (X 3987–3996). -/
theorem cornerBasis_undotted_comp_of_swap_ne {a b c : Matching m}
    {p q u v : Matching.Evens m} (h₁ : a.evenPerm b = swap p q)
    (h₂ : b.evenPerm c = swap u v) (huv : u ≠ v) (hne : swap p q ≠ swap u v) :
    cornerBasis r a b hT (cornerDiagramEquiv (P := P) (k := k) r a b ∅) ≫
      cornerBasis r b c hT (cornerDiagramEquiv (P := P) (k := k) r b c ∅) =
        cornerBasis r a c hT (cornerDiagramEquiv (P := P) (k := k) r a c ∅) := by
  simp only [cornerBasis_apply_diagramEquiv]
  exact Arc₀.dotted₀_empty_comp_of_swap_ne hT
      ((Matching.toArc_perm a b P k r).trans h₁)
      ((Matching.toArc_perm b c P k r).trans h₂) huv hne

end BrundanStroppel

end ExoticS4.Gl2
