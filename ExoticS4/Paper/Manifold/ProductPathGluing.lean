import Mathlib.Topology.Path

/-! # Concatenating embedded products

Join two products along precisely their common end face. This is used
for the connecting handle of X l.1445–1451, 3421–3425.
-/

open Set Topology unitInterval
open scoped unitInterval

noncomputable section

namespace ExoticS4

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
  (f g : C(A × I, B)) (h : ∀ z, f (z, 1) = g (z, 0))

private def firstProductPath (z : A) : Path (f (z, 0)) (g (z, 0)) where
  toFun t := f (z, t)
  continuous_toFun := f.continuous.comp (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := h z

private def secondProductPath (z : A) : Path (g (z, 0)) (g (z, 1)) where
  toFun t := g (z, t)
  continuous_toFun := g.continuous.comp (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := rfl

/-- Concatenate the full interval products, retaining their common disk
parameter (X l.1445–1451, 3421–3425). -/
def concatenateProducts : C(A × I, B) where
  toFun q := ((firstProductPath f g h q.1).trans (secondProductPath g q.1)) q.2
  continuous_toFun := Path.trans_continuous_family _ f.continuous _ g.continuous

/-- The initial face is retained pointwise (X l.3421–3425). -/
@[simp] theorem concatenateProducts_zero (z : A) :
    concatenateProducts f g h (z, 0) = f (z, 0) :=
  Path.source ((firstProductPath f g h z).trans (secondProductPath g z))

/-- The final face is retained pointwise (X l.3421–3425). -/
@[simp] theorem concatenateProducts_one (z : A) :
    concatenateProducts f g h (z, 1) = g (z, 1) :=
  Path.target ((firstProductPath f g h z).trans (secondProductPath g z))

/-- Explicit interval coordinates on both halves of the joined product
(X l.1445–1451). -/
theorem concatenateProducts_apply (q : A × I) :
    concatenateProducts f g h q =
      if ht : q.2.val ≤ 1 / 2 then
        f (q.1, ⟨2 * q.2, (mul_pos_mem_iff zero_lt_two).2 ⟨q.2.property.1, ht⟩⟩)
      else g (q.1, ⟨2 * q.2 - 1,
        two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, q.2.property.2⟩⟩) :=
  Path.trans_apply _ _ _

/-- Joining two embeddings whose only common points are corresponding
endpoints is an embedding of the full product (X l.1445–1451). -/
theorem concatenateProducts_injective (hf : Function.Injective f)
    (hg : Function.Injective g)
    (hm : ∀ q r, f q = g r → q.1 = r.1 ∧ q.2 = 1 ∧ r.2 = 0) :
    Function.Injective (concatenateProducts f g h) := by
  intro q r he
  rw [concatenateProducts_apply, concatenateProducts_apply] at he
  split_ifs at he with hq hr hr
  · have heq := hf he
    have hfst := congrArg (Prod.fst : A × I → A) heq
    exact Prod.ext hfst (Subtype.ext (by
      linarith [congrArg (fun x : A × I ↦ x.2.val) heq]))
  · have heq : 2 * r.2.val - 1 = 0 := congrArg Subtype.val (hm _ _ he).2.2
    exact False.elim (hr (by linarith))
  · have heq : 2 * q.2.val - 1 = 0 := congrArg Subtype.val (hm _ _ he.symm).2.2
    exact False.elim (hq (by linarith))
  · have heq := hg he
    have hfst := congrArg (Prod.fst : A × I → A) heq
    exact Prod.ext hfst (Subtype.ext (by
      linarith [congrArg (fun x : A × I ↦ x.2.val) heq]))

/-- The joined product retains both full pieces (X l.1445–1451). -/
theorem concatenateProducts_range :
    range (concatenateProducts f g h) = range f ∪ range g := by
  exact subset_antisymm
    (fun _ ⟨q, hq⟩ ↦
      have hm := (Path.trans_range (firstProductPath f g h q.1)
        (secondProductPath g q.1)).subset ⟨q.2, hq⟩
      hm.elim (fun ⟨t, ht⟩ ↦ Or.inl ⟨(q.1, t), ht⟩)
        (fun ⟨t, ht⟩ ↦ Or.inr ⟨(q.1, t), ht⟩))
    (fun _ hx ↦ hx.elim
      (fun ⟨q, hq⟩ ↦
        have hm : _ ∈ range ((firstProductPath f g h q.1).trans
            (secondProductPath g q.1)) :=
          (Path.trans_range (firstProductPath f g h q.1)
            (secondProductPath g q.1)).symm ▸ Or.inl ⟨q.2, hq⟩
        hm.elim fun t ht ↦ ⟨(q.1, t), ht⟩)
      (fun ⟨q, hq⟩ ↦
        have hm : _ ∈ range ((firstProductPath f g h q.1).trans
            (secondProductPath g q.1)) :=
          (Path.trans_range (firstProductPath f g h q.1)
            (secondProductPath g q.1)).symm ▸ Or.inr ⟨q.2, hq⟩
        hm.elim fun t ht ↦ ⟨(q.1, t), ht⟩))

/-- For a compact parameter space these joined products are closed
embedded (X l.1445–1451). -/
theorem concatenateProducts_closed [CompactSpace A] [T2Space B]
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hm : ∀ q r, f q = g r → q.1 = r.1 ∧ q.2 = 1 ∧ r.2 = 0) :
    IsClosedEmbedding (concatenateProducts f g h) :=
  (concatenateProducts f g h).continuous.isClosedEmbedding
    (concatenateProducts_injective f g h hf hg hm)

end ExoticS4
