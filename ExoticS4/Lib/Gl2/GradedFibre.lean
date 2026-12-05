/-
The quantum grading of Khovanov's arc category: the graded pieces form an internal direct sum and
composition is additive in the degree (paper F, l.1196-1197, 1229-1231).
-/
module

public import ExoticS4.Lib.Gl2.Rank
public import ExoticS4.Lib.Gl2.Grading

/-!
# The quantum grading of `Arc₀`

* `Arc₀.isInternal_homDeg`: `Hom₀(a, b) = ⨁_q homDeg q`.
* `Arc₀.comp_mem_homDeg`: `homDeg q₁ ≫ homDeg q₂ ⊆ homDeg (q₁ + q₂)`.
* `Arc₀.id_mem_homDeg`: identities have degree `0`.

So `Arc₀ P k O` is a `ℤ`-graded `k`-linear category, with graded ranks given by
`Arc₀.finrank_homDeg`.
-/

@[expose] public section

namespace ExoticS4.Gl2

open Equiv CategoryTheory

variable {O : Type*} [Fintype O] {R : Type*} [CommRing R] [Invertible (2 : R)]
  {k : Type*} [CommRing k] [Algebra k R]

namespace Arc₀

variable {P : Pigments R} (hT : Transcendental k P.teeVal)

theorem homDeg_eq_span_image (a b : Arc P k O) (q : ℤ) :
    homDeg hT a b q = Submodule.span k (dotted₀ hT a b '' {S | degree a b S = q}) := by
  rw [homDeg]
  congr 1
  ext f
  simp

/-- **The grading is a direct sum decomposition.** -/
theorem isInternal_homDeg (a b : Arc P k O) : DirectSum.IsInternal (homDeg hT a b) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun q => ?_) ?_
  · have hdisj : Disjoint {S | degree a b S = q} {S | degree a b S ≠ q} :=
      Set.disjoint_left.2 fun S h h' => h' h
    rw [homDeg_eq_span_image]
    refine ((linearIndependent_dotted₀ hT a b).disjoint_span_image hdisj).mono_right
      (iSup₂_le fun j hj => ?_)
    rw [homDeg_eq_span_image]
    exact Submodule.span_mono (Set.image_mono fun S hS => by
      rw [Set.mem_setOf_eq] at hS ⊢
      rw [hS]
      exact hj)
  · rw [eq_top_iff, ← span_dotted₀ hT a b, Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    exact Submodule.mem_iSup_of_mem (degree a b S) (Submodule.subset_span ⟨⟨S, rfl⟩, rfl⟩)

/-- The reduction of a morphism spanned by the generators `T^j b_S` with `|S| + 2 j = n` has
quantum degree `m - c + 2 n`. -/
theorem reduceHom_mem_homDeg (a b : Arc P k O) (n : ℕ) (f : a ⟶ b)
    (hf : f.val ∈ P.dottedSpanDeg k (b.perm⁻¹ * a.perm) n) :
    reduceHom a b f ∈ homDeg hT a b ((Fintype.card O : ℤ) - circles a b + 2 * n) := by
  suffices h : ∀ x (_ : x ∈ P.dottedSpanDeg k (b.perm⁻¹ * a.perm) n)
      (hx' : x ∈ P.homSub k (b.perm⁻¹ * a.perm)),
      reduceHom a b ⟨x, hx'⟩ ∈ homDeg hT a b ((Fintype.card O : ℤ) - circles a b + 2 * n) from
    h f.val hf f.property
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, S, rfl, rfl⟩ := hx
    intro hx'
    cases j with
    | zero =>
      have : (⟨P.tee ^ 0 * P.dotted (b.perm⁻¹ * a.perm) S, hx'⟩ : a ⟶ b) =
          homBasis hT a b (0, S) := Subtype.ext (P.homBasis_apply hT _ (0, S)).symm
      rw [this]
      exact Submodule.subset_span ⟨⟨S, by simp [degree]⟩, rfl⟩
    | succ j =>
      have : (⟨P.tee ^ (j + 1) * P.dotted (b.perm⁻¹ * a.perm) S, hx'⟩ : a ⟶ b) =
          teeMul a b (homBasis hT a b (j, S)) := by
        refine Subtype.ext ?_
        change P.tee ^ (j + 1) * P.dotted (b.perm⁻¹ * a.perm) S = _
        rw [teeMul_val, P.homBasis_apply, pow_succ]
        ring
      rw [this, reduceHom_teeMul]
      exact zero_mem _
  | zero =>
    intro hx'
    have : (⟨0, hx'⟩ : a ⟶ b) = 0 := rfl
    rw [this, map_zero]
    exact zero_mem _
  | add x y hx hy ihx ihy =>
    intro hx'
    have hx0 := P.dottedSpanDeg_le_homSub _ _ hx
    have hy0 := P.dottedSpanDeg_le_homSub _ _ hy
    have : (⟨x + y, hx'⟩ : a ⟶ b) = (⟨x, hx0⟩ : a ⟶ b) + ⟨y, hy0⟩ := rfl
    rw [this, map_add]
    exact add_mem (ihx hx0) (ihy hy0)
  | smul r x hx ihx =>
    intro hx'
    have hx0 := P.dottedSpanDeg_le_homSub _ _ hx
    have : (⟨r • x, hx'⟩ : a ⟶ b) = r • (⟨x, hx0⟩ : a ⟶ b) := rfl
    rw [this, map_smul]
    exact Submodule.smul_mem _ r (ihx hx0)

theorem circles_eq_natCard (a b : Arc P k O) :
    circles a b = Nat.card (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) := by
  classical
  rw [circles, Nat.card_eq_fintype_card]

theorem circles_self (a : Arc P k O) : circles a a = Fintype.card O := by
  rw [circles_eq_natCard, inv_mul_cancel, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective (Quotient.mk _) ⟨fun p q h => ?_,
    Quotient.mk_surjective⟩)).symm
  obtain ⟨i, hi⟩ := Quotient.exact (s := Perm.SameCycle.setoid (1 : Perm O)) h
  simpa using hi

/-- **Identities have quantum degree `0`.** -/
theorem id_mem_homDeg (a : Arc P k O) :
    𝟙 ((reduce P k O).obj a) ∈ homDeg hT a a 0 := by
  have h := reduceHom_mem_homDeg hT a a 0 (𝟙 a) (by
    rw [Arc.id_val, inv_mul_cancel]
    exact Submodule.subset_span ⟨0, ∅, rfl, by simp [Pigments.dotted]⟩)
  rw [circles_self] at h
  have h0 : ((Fintype.card O : ℤ) - (Fintype.card O : ℕ) + 2 * ((0 : ℕ) : ℤ)) = 0 := by simp
  rw [h0] at h
  change (reduce P k O).map (𝟙 a) ∈ _ at h
  rwa [CategoryTheory.Functor.map_id] at h

/-- The composite of two dotted generators has the sum of their degrees. -/
theorem dotted₀_comp_mem (a b c : Arc P k O)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))))
    (S' : Finset (Quotient (Perm.SameCycle.setoid (c.perm⁻¹ * b.perm)))) :
    dotted₀ hT a b S ≫ dotted₀ hT b c S' ∈
      homDeg hT a c (degree a b S + degree b c S') := by
  have hmem := P.mul_mul_theta_mem_gradedHom (k := k) (b.perm⁻¹ * a.perm) (c.perm⁻¹ * b.perm)
    (P.dotted_mem_gradedHom _ S) (P.dotted_mem_gradedHom _ S')
  have hW := two_mul_compWeight (b.perm⁻¹ * a.perm) (c.perm⁻¹ * b.perm)
  simp only [← Nat.card_eq_fintype_card] at hW
  rw [mul_assoc, mul_inv_cancel_left] at hmem hW
  rw [← circles_eq_natCard, ← circles_eq_natCard, ← circles_eq_natCard,
    Nat.card_eq_fintype_card] at hW
  have h := reduceHom_mem_homDeg hT a c _ (homBasis hT a b (0, S) ≫ homBasis hT b c (0, S')) (by
    rw [Arc.comp_val, P.homBasis_apply, P.homBasis_apply, pow_zero, one_mul, one_mul]
    exact P.gradedHom_le_dottedSpanDeg _ _ hmem)
  have hq : ((Fintype.card O : ℤ) - circles a c + 2 * ((S.card + S'.card +
      compWeight (b.perm⁻¹ * a.perm) (c.perm⁻¹ * b.perm) : ℕ) : ℤ)) =
      degree a b S + degree b c S' := by
    rw [degree, degree]
    push_cast
    omega
  rw [hq] at h
  change (reduce P k O).map (_ ≫ _) ∈ _ at h
  rwa [CategoryTheory.Functor.map_comp] at h

/-- **Composition is additive in the quantum degree.** -/
theorem comp_mem_homDeg (a b c : Arc P k O) {q₁ q₂ : ℤ}
    {f : (reduce P k O).obj a ⟶ (reduce P k O).obj b}
    {g : (reduce P k O).obj b ⟶ (reduce P k O).obj c}
    (hf : f ∈ homDeg hT a b q₁) (hg : g ∈ homDeg hT b c q₂) :
    f ≫ g ∈ homDeg hT a c (q₁ + q₂) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨S, rfl⟩, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨⟨S', rfl⟩, rfl⟩ := hg
      exact dotted₀_comp_mem hT a b c S S'
    | zero => rw [Limits.comp_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [Preadditive.comp_add]; exact add_mem hx hy
    | smul r x _ hx => rw [Linear.comp_smul]; exact Submodule.smul_mem _ r hx
  | zero => rw [Limits.zero_comp]; exact zero_mem _
  | add x y _ _ hx hy => rw [Preadditive.add_comp]; exact add_mem hx hy
  | smul r x _ hx => rw [Linear.smul_comp]; exact Submodule.smul_mem _ r hx

end Arc₀

end ExoticS4.Gl2
