module

public import ExoticS4.Lib.Strict.BarShuffleCore
public import ExoticS4.Lib.Homological.DGCat.MarkedTranslation
public import ExoticS4.Lib.Homological.Kunneth

/-! # Placing an even page coefficient in an external product Hom

F 2748–2755, 3163–3169. Both the active component and the spectator may
change between the two tuples. Use the joint dg functor to place the
tensor, and the field Künneth map before placement.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.DGCat

open GComplex TensorProduct

variable {k : Type} [Field k] {C D E : DGCat k} (J : DGFunctor (C.tensor D) E)
  (p q : C.Obj × D.Obj)

local notation "A" => C.Hom (Prod.fst p) (Prod.fst q)
local notation "B" => D.Hom (Prod.snd p) (Prod.snd q)

/-- The joint tensor placement on all ordinary Hom classes of the two
varying entries (F 3163–3169). -/
def DGFunctor.placeTensorHom :
    (A).H ⊗[k] (B).H →ₗ[k] (E.Hom (J.obj p) (J.obj q)).H :=
  (J.map p q).mapH ∘ₗ kunnethMap A B

/-- The only spanning condition for a specified joint placement is that
it is full on this cohomology Hom (F 3163–3169). -/
theorem DGFunctor.placeTensorHom_surjective_iff :
    Function.Surjective (J.placeTensorHom p q) ↔ Function.Surjective (J.map p q).mapH :=
  (kunnethMap_bijective A B).surjective.of_comp_iff _

private theorem tensor_target (v : (C.Hom q.1 q.1).V) :
    (C.tensor D).compL p q q (v ⊗ₜ[k] D.id q.2) =
      TensorProduct.map (C.compL p.1 q.1 q.1 v) LinearMap.id := by
  apply GComplex.tensor_hom_ext A B
  intro h q₁ h' q₂ y z hy _
  refine Eq.trans ?_ (TensorProduct.map_tmul _ LinearMap.id y z).symm
  change ((C.tensor D).comp p q q).f ((v ⊗ₜ[k] D.id q.2) ⊗ₜ[k] (y ⊗ₜ[k] z)) =
    (C.comp p.1 q.1 q.1).f (v ⊗ₜ[k] y) ⊗ₜ[k] z
  simpa only [zero_mul,
    Int.negOnePow_zero, Units.val_one, one_zsmul, D.id_comp] using
    tensor_comp_tmul C D p q q v z (D.id_deg q.2) hy

private theorem tensor_source {u : (C.Hom p.1 p.1).V} {h j : ℤ}
    (hu : u ∈ (C.Hom p.1 p.1).deg h j) (even : Even h) :
    ((C.tensor D).compL p p q).flip (u ⊗ₜ[k] D.id p.2) =
      TensorProduct.map ((C.compL p.1 p.1 q.1).flip u) LinearMap.id := by
  apply GComplex.tensor_hom_ext A B
  intro h₁ q₁ h₂ q₂ y z _ hz
  refine Eq.trans ?_ (TensorProduct.map_tmul _ LinearMap.id y z).symm
  change ((C.tensor D).comp p p q).f ((y ⊗ₜ[k] z) ⊗ₜ[k] (u ⊗ₜ[k] D.id p.2)) =
    (C.comp p.1 p.1 q.1).f (y ⊗ₜ[k] u) ⊗ₜ[k] z
  simpa only [Int.negOnePow_even _ (even.mul_left h₂), Units.val_one, one_zsmul, D.comp_id] using
    tensor_comp_tmul C D p p q y (D.id p.2) hz hu

/-- Target composition in the active page commutes with the joint placement,
including arbitrary degree in the spectator (F 3163–3169). -/
theorem DGFunctor.placeTensorHom_target (v : (C.Hom q.1 q.1).H) (y : (A).H) (z : (B).H) :
    J.placeTensorHom p q ((C.comp p.1 q.1 q.1).mapH₂ v y ⊗ₜ[k] z) =
      (E.comp _ _ _).mapH₂ ((J.map q q).mapH ((inrIdHom C D _ _ q.2).mapH v))
        (J.placeTensorHom p q (y ⊗ₜ[k] z)) := by
  simp only [placeTensorHom, LinearMap.comp_apply, ← J.mapH_compL]
  apply congrArg (J.map p q).mapH
  obtain ⟨v, hv, rfl⟩ := exists_cls v
  obtain ⟨y, hy, rfl⟩ := exists_cls y
  obtain ⟨z, hz, rfl⟩ := exists_cls z
  simp only [Hom.mapH_cls, Hom.mapH₂_cls]
  erw [kunnethMap_cls A B _ hz, kunnethMap_cls A B hy hz, Hom.mapH₂_cls]
  apply GComplex.cls_congr
  exact ((LinearMap.congr_fun (tensor_target p q v) (y ⊗ₜ[k] z)).trans
    (TensorProduct.map_tmul _ LinearMap.id y z)).symm

/-- Source composition crosses the spectator. Every Laurent coefficient
has even homological degree, so the interchange sign is positive in all
spectator degrees (F 2750–2754, 2763–2769). -/
theorem DGFunctor.placeTensorHom_source {u : (C.Hom p.1 p.1).H} {h j : ℤ}
    (hu : u ∈ (C.Hom p.1 p.1).Hdeg h j) (even : Even h) (y : (A).H) (z : (B).H) :
    J.placeTensorHom p q ((C.comp p.1 p.1 q.1).mapH₂ y u ⊗ₜ[k] z) =
      (E.comp _ _ _).mapH₂ (J.placeTensorHom p q (y ⊗ₜ[k] z))
        ((J.map p p).mapH ((inrIdHom C D _ _ p.2).mapH u)) := by
  simp only [placeTensorHom, LinearMap.comp_apply, ← J.mapH_compL]
  apply congrArg (J.map p q).mapH
  obtain ⟨u, du, deg, rfl⟩ := (C.Hom p.1 p.1).exists_cls_of_mem_Hdeg hu
  obtain ⟨y, hy, rfl⟩ := exists_cls y
  obtain ⟨z, hz, rfl⟩ := exists_cls z
  simp only [Hom.mapH_cls, Hom.mapH₂_cls]
  erw [kunnethMap_cls A B _ hz, kunnethMap_cls A B hy hz, Hom.mapH₂_cls]
  apply GComplex.cls_congr
  exact ((LinearMap.congr_fun (tensor_source p q deg even) (y ⊗ₜ[k] z)).trans
    (TensorProduct.map_tmul _ LinearMap.id y z)).symm

/-- The actual end differences on the jointly placed Hom inherit local
nilpotence from the active face if the joint placement is full on this Hom.
The exponent may depend on all summands of the input (F 2753–2756, 2779–2786,
3163–3169). -/
theorem DGFunctor.placed_end_nilpotent {u : (C.Hom p.1 p.1).H} {h j : ℤ}
    (hu : u ∈ (C.Hom p.1 p.1).Hdeg h j) (even : Even h) (v : (C.Hom q.1 q.1).H)
    (covers : Function.Surjective (J.map p q).mapH)
    (nilp : ∀ y, ∃ n : ℕ, (((C.comp p.1 q.1 q.1).mapH₂ v -
      (C.comp p.1 p.1 q.1).mapH₂.flip u) ^ n) y = 0) :
    let U := (J.map p p).mapH ((inrIdHom C D _ _ p.2).mapH u)
    let V := (J.map q q).mapH ((inrIdHom C D _ _ q.2).mapH v)
    ∀ x, ∃ n : ℕ, (((E.comp (J.obj p) (J.obj q) (J.obj q)).mapH₂ V -
      (E.comp (J.obj p) (J.obj p) (J.obj q)).mapH₂.flip U) ^ n) x = 0 := by
  let f := (C.comp p.1 q.1 q.1).mapH₂ v - (C.comp p.1 p.1 q.1).mapH₂.flip u
  let U := (J.map p p).mapH ((inrIdHom C D _ _ p.2).mapH u)
  let V := (J.map q q).mapH ((inrIdHom C D _ _ q.2).mapH v)
  let g := (E.comp (J.obj p) (J.obj q) (J.obj q)).mapH₂ V -
    (E.comp (J.obj p) (J.obj p) (J.obj q)).mapH₂.flip U
  let place := J.placeTensorHom p q
  have intertwine (z : (B).H) : Function.Semiconj (fun y => place (y ⊗ₜ[k] z)) f g :=
    fun y => by
      simp only [place, f, g, U, V, LinearMap.sub_apply, LinearMap.flip_apply,
        TensorProduct.sub_tmul, map_sub, J.placeTensorHom_target,
        J.placeTensorHom_source p q hu even]
  change ∀ x, ∃ n : ℕ, (g ^ n) x = 0
  intro x
  obtain ⟨w, rfl⟩ := (J.placeTensorHom_surjective_iff p q).mpr covers x
  change ∃ n : ℕ, (g ^ n) (place w) = 0
  refine TensorProduct.inductionOn w ?_ ?_
  · intro y z
    obtain ⟨n, hn⟩ := nilp y
    have e : place ((f ^ n) y ⊗ₜ[k] z) = (g ^ n) (place (y ⊗ₜ[k] z)) := by
      simpa only [FunLike.coe_pow_eq_iterate] using ((intertwine z).iterate_right n y)
    exact ⟨n, e.symm.trans (by rw [show (f ^ n) y = 0 from hn, zero_tmul, map_zero])⟩
  · rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, by simp only [map_add, Module.End.pow_map_zero_of_le (le_max_left m n) hm,
      Module.End.pow_map_zero_of_le (le_max_right m n) hn, add_zero]⟩

end ExoticS4.DGCat
