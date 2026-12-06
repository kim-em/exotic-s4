module

public import ExoticS4.Lib.Strict.DGBicat

/-!
# Signed independent disk restorations

F l.205–206, 2712–2717. The two caps retain their respective slots in the
tensor category. Reversing their insertion time crosses homogeneous arrows
exactly once. A joint sewing dg functor carries the corrected equality to
its chosen target, with any fixed exterior included in that functor.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k] {A B P : DGCat k}

/-- Restore the second slot and then the first, reading the result in first-slot,
second-slot tensor order (F l.2713–2714). -/
theorem fill_second_then_first (F : DGFunctor (A.tensor B) P)
    {a a' : A.Obj} {b b' : B.Obj}
    (f : (A.Hom a a').V) (g : (B.Hom b b').V) :
    (P.comp (F.obj (a, b)) (F.obj (a, b')) (F.obj (a', b'))).f
        ((F.map (a, b') (a', b')).f (f ⊗ₜ[k] B.id b') ⊗ₜ[k]
          (F.map (a, b) (a, b')).f (A.id a ⊗ₜ[k] g)) =
      (F.map (a, b) (a', b')).f (f ⊗ₜ[k] g) := by
  refine (F.map_comp (a, b) (a, b') (a', b')
    (A.id a ⊗ₜ[k] g) (f ⊗ₜ[k] B.id b')).symm.trans ?_
  simpa only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, A.comp_id, B.id_comp]
    using congrArg (F.map (a, b) (a', b')).f
      (tensor_comp_tmul A B (a, b) (a, b') (a', b') f g (B.id_deg b') (A.id_deg a))

/-- Restore the first slot and then the second. The homological degrees of
the two cap arrows determine the sign (F l.205–206, 2713–2714). -/
theorem fill_first_then_second (F : DGFunctor (A.tensor B) P)
    {a a' : A.Obj} {b b' : B.Obj}
    {f : (A.Hom a a').V} {g : (B.Hom b b').V} {h₁ q₁ h₂ q₂ : ℤ}
    (hf : f ∈ (A.Hom a a').deg h₁ q₁) (hg : g ∈ (B.Hom b b').deg h₂ q₂) :
    (P.comp (F.obj (a, b)) (F.obj (a', b)) (F.obj (a', b'))).f
        ((F.map (a', b) (a', b')).f (A.id a' ⊗ₜ[k] g) ⊗ₜ[k]
          (F.map (a, b) (a', b)).f (f ⊗ₜ[k] B.id b)) =
      (Int.negOnePow (h₂ * h₁) : ℤ) • (F.map (a, b) (a', b')).f (f ⊗ₜ[k] g) := by
  refine (F.map_comp (a, b) (a', b) (a', b')
    (f ⊗ₜ[k] B.id b) (A.id a' ⊗ₜ[k] g)).symm.trans ?_
  let m : ((A.Hom a a').tensor (B.Hom b b')).V →ₗ[k] _ := (F.map (a, b) (a', b')).f
  have he := tensor_comp_tmul A B (a, b) (a', b) (a', b') (A.id a') (B.id b) hg hf
  rw [A.id_comp, B.comp_id] at he
  exact (congrArg m he).trans (map_zsmul m _ (f ⊗ₜ[k] g))

/-- The two readings agree after putting both in the same order of homogeneous
inputs. In particular a degree-zero vacuum insertion gives strict agreement
without a sign (F l.2713–2714). -/
theorem fill_orders_agree (F : DGFunctor (A.tensor B) P)
    {a a' : A.Obj} {b b' : B.Obj}
    {f : (A.Hom a a').V} {g : (B.Hom b b').V} {h₁ q₁ h₂ q₂ : ℤ}
    (hf : f ∈ (A.Hom a a').deg h₁ q₁) (hg : g ∈ (B.Hom b b').deg h₂ q₂) :
    (Int.negOnePow (h₂ * h₁) : ℤ) •
      (P.comp (F.obj (a, b)) (F.obj (a', b)) (F.obj (a', b'))).f
        ((F.map (a', b) (a', b')).f (A.id a' ⊗ₜ[k] g) ⊗ₜ[k]
          (F.map (a, b) (a', b)).f (f ⊗ₜ[k] B.id b)) =
    (P.comp (F.obj (a, b)) (F.obj (a, b')) (F.obj (a', b'))).f
        ((F.map (a, b') (a', b')).f (f ⊗ₜ[k] B.id b') ⊗ₜ[k]
          (F.map (a, b) (a, b')).f (A.id a ⊗ₜ[k] g)) := by
  rw [fill_first_then_second F hf hg, fill_second_then_first F f g,
    GComplex.negOnePow_smul_smul]

end ExoticS4.DGCat
