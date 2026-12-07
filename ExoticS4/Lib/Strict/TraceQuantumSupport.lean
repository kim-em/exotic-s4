module

public import ExoticS4.Lib.Strict.TraceLayerUpperBound

/-!
# Quantum support of the cyclic trace

With scalar identities removed, all cyclic words built from quantum-degree-zero
Hom cohomology still have quantum degree zero (X 4342–4343). Suspension of
a bar letter only changes its homological degree.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.Trace

open DGCat GComplex

variable {k : Type} [Field k] {C : DGCat k}

/-- Quantum support of the full diagonal trace on a specified small presentation.
The identity quotient, suspensions and finite words all preserve quantum degree zero
(X 4342–4343). -/
theorem diagonal_quantum_zero (support : ∀ a b h q, q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥)
    (h q : ℤ) (hq : q ≠ 0) : (complex (Bimodule.diagonal C)).Hdeg h q = ⊥ := by
  let P := Bimodule.diagonal C
  have red (a b : C.Obj) (i j : ℤ) (hj : j ≠ 0) : (reducedComplex C a b).Hdeg i j = ⊥ := by
    apply quotient_hdeg_eq_bot _ (support a b i j hj)
    rw [eq_bot_iff]
    intro x hx
    have ids : identities C a b ≤ (C.Hom a b).deg 0 0 := Submodule.span_le.mpr (by
      rintro f ⟨rfl, rfl⟩
      exact C.id_deg a)
    have hz := (C.Hom a b).proj_of_mem_ne (p := (i + 1, j)) (r := (0, 0))
      (fun e => hj (congrArg Prod.snd e).symm) (ids x.property)
    exact (Submodule.mem_bot k).mpr (Subtype.ext (((C.Hom a b).proj_of_mem _ hx).symm.trans hz))
  have tail (a : C.Obj) (n : ℕ) (c : C.Obj) (i j : ℤ) (hj : j ≠ 0) :
      (tailComplex P a n c).Hdeg i j = ⊥ := by
    induction n generalizing c i j with
    | zero => exact support _ _ i j hj
    | succ n ih =>
      apply sum_hdeg_eq_bot
      intro b
      apply tensor_hdeg_eq_bot
      intro i' j'
      by_cases hj' : j' = 0
      · exact Or.inr (ih b _ _ (by omega))
      · exact Or.inl (shift_hdeg_eq_bot (red b c _ j' hj'))
  apply hdeg_eq_bot_of_layers
  intro n
  apply sum_hdeg_eq_bot
  intro a
  let e := tailEquiv P a n a
  let f := transportInv (tailComplex P a n a) e
  exact hdeg_eq_bot_of_injective f (f.quasiIso_of_bijective e.symm.bijective).1
    (tail a n a h q hq)

end ExoticS4.Strict.Trace
