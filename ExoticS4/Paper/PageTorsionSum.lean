/-
Proposition 5.2, page part: the three connected pages contribute `(Z/2)^3`.
-/
module

public import ExoticS4.Paper.PageChargeTorsion

/-!
# The three-page sum in Proposition 5.2 (X l.2703-2705, 2797-2803)

`ExoticS4.PageChargeTorsion` proves that for one connected page `G` the torsion of the page
quotient `G.B` is `ZMod 2` (`G.torsionEquiv`, `G.card_torsion`). Paper X l.2703-2705 says
`B_Σ` is the direct sum over the three connected Heegaard pages. This file records that
assembly: the torsion subgroup of the product of the three page quotients is the product of
the three factors' torsion subgroups, hence has `2 ^ 3 = 8` elements, and is equivariant to
`ZMod 2 × ZMod 2 × ZMod 2`.

This is a product argument only. It does not construct the three Heegaard pages, does not
identify `B_Σ` with the cuff quotient of a page, and does not identify `Γ = B_Σ + B_YM`; the
summand split and the single-recipient statement `torsion Γ ≃ ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2`
require the definitions that are not yet in the repository.
-/

@[expose] public section

namespace ExoticS4.PageTorsionSum

open ExoticS4.PageCharge

variable {ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ : Type*}
variable [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- **Proposition 5.2, page part** (X l.2797-2803; the three pages are l.2703-2705): the product
of the three connected page quotients `B_Σ = B₁ × B₂ × B₃`. -/
abbrev PageSum (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂) (G₃ : Page ι₃ P₃ E₃) : Type _ :=
  G₁.B × G₂.B × G₃.B

/-- The torsion subgroup of a product of additive abelian groups is the product of the torsion
subgroups. Mathlib states `CommGroup.torsion_prod` multiplicatively; this is the additive
instance, proved directly. (Algebraic input to Proposition 5.2, X l.2797-2803.) -/
theorem torsion_prod {G H : Type*} [AddCommGroup G] [AddCommGroup H] :
    AddCommGroup.torsion (G × H) = (AddCommGroup.torsion G).prod (AddCommGroup.torsion H) := by
  ext x
  simp only [AddCommGroup.mem_torsion, IsOfFinAddOrder.prod_iff, AddSubgroup.mem_prod]

/-- The product of the torsion subgroups, as an equivalence with the torsion of the product.
Input to Proposition 5.2 (X l.2797-2803). The forward map is the inclusion induced on subtypes
by the equality of subgroups `torsion (G × H) = (torsion G).prod (torsion H)`. -/
private noncomputable def torsionProdEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H] :
    AddCommGroup.torsion (G × H) ≃+ (AddCommGroup.torsion G × AddCommGroup.torsion H) where
  toFun x :=
    (⟨x.1.1, by
      have h : x.1 ∈ (AddCommGroup.torsion G).prod (AddCommGroup.torsion H) := by
        rw [← torsion_prod]; exact x.2
      exact (AddSubgroup.mem_prod.mp h).1⟩,
     ⟨x.1.2, by
      have h : x.1 ∈ (AddCommGroup.torsion G).prod (AddCommGroup.torsion H) := by
        rw [← torsion_prod]; exact x.2
      exact (AddSubgroup.mem_prod.mp h).2⟩)
  invFun y := ⟨(y.1.1, y.2.1), by
    rw [torsion_prod]
    exact AddSubgroup.mem_prod.mpr ⟨y.1.2, y.2.2⟩⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv y := by
    ext <;> rfl
  map_add' x y := by
    ext <;> rfl

omit [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃] in
/-- **Proposition 5.2, page part** (X l.2797-2803): the torsion subgroup of the product of the
three page quotients is the product of the three torsion subgroups, as a subtype equality. -/
theorem torsion_pageSum (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂) (G₃ : Page ι₃ P₃ E₃) :
    AddCommGroup.torsion (PageSum G₁ G₂ G₃) =
      ((AddCommGroup.torsion G₁.B).prod ((AddCommGroup.torsion G₂.B).prod (AddCommGroup.torsion G₃.B))) := by
  rw [torsion_prod (G := G₁.B) (H := G₂.B × G₃.B), torsion_prod (G := G₂.B) (H := G₃.B)]

/-- **Proposition 5.2, page part** (X l.2797-2803): the three-page torsion subgroup, packaged
as an equivalence to the product of the three single-page torsion subgroups. -/
noncomputable def pageTorsionProdEquiv (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂)
    (G₃ : Page ι₃ P₃ E₃) :
    AddCommGroup.torsion (PageSum G₁ G₂ G₃) ≃+
      (AddCommGroup.torsion G₁.B × AddCommGroup.torsion G₂.B × AddCommGroup.torsion G₃.B) where
  toFun x :=
    (⟨x.1.1, by
      have hx : x.1 ∈ ((AddCommGroup.torsion G₁.B).prod
          ((AddCommGroup.torsion G₂.B).prod (AddCommGroup.torsion G₃.B))) := by
        rw [← torsion_pageSum G₁ G₂ G₃]; exact x.2
      exact (AddSubgroup.mem_prod.mp hx).1⟩,
     ⟨x.1.2.1, by
      have hx : x.1 ∈ ((AddCommGroup.torsion G₁.B).prod
          ((AddCommGroup.torsion G₂.B).prod (AddCommGroup.torsion G₃.B))) := by
        rw [← torsion_pageSum G₁ G₂ G₃]; exact x.2
      exact (AddSubgroup.mem_prod.mp (AddSubgroup.mem_prod.mp hx).2).1⟩,
     ⟨x.1.2.2, by
      have hx : x.1 ∈ ((AddCommGroup.torsion G₁.B).prod
          ((AddCommGroup.torsion G₂.B).prod (AddCommGroup.torsion G₃.B))) := by
        rw [← torsion_pageSum G₁ G₂ G₃]; exact x.2
      exact (AddSubgroup.mem_prod.mp (AddSubgroup.mem_prod.mp hx).2).2⟩)
  invFun y := ⟨(y.1.1, (y.2.1, y.2.2)), by
    rw [torsion_pageSum G₁ G₂ G₃]
    exact AddSubgroup.mem_prod.mpr ⟨y.1.2, AddSubgroup.mem_prod.mpr ⟨y.2.1.2, y.2.2.2⟩⟩⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv y := by
    ext <;> rfl
  map_add' x y := by
    ext <;> rfl

/-- **Proposition 5.2, page part** (X l.2797-2803, l.2703-2705): the three-page torsion,
packaged as an equivalence to `ZMod 2 × ZMod 2 × ZMod 2`. -/
noncomputable def pageTorsionEquiv (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂)
    (G₃ : Page ι₃ P₃ E₃) :
    AddCommGroup.torsion (PageSum G₁ G₂ G₃) ≃+ (ZMod 2 × ZMod 2 × ZMod 2) :=
  (pageTorsionProdEquiv G₁ G₂ G₃).trans
    (AddEquiv.prodCongr G₁.torsionEquiv
      (AddEquiv.prodCongr G₂.torsionEquiv G₃.torsionEquiv))

/-- **Proposition 5.2, page part** (X l.2797-2803): the three-page torsion has order eight,
the factor `2 ^ 3 = 8` of the `2 ^ 5 = 32` in Proposition 5.2 (X l.2795-2796). -/
theorem card_pageTorsion (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂) (G₃ : Page ι₃ P₃ E₃) :
    Nat.card (AddCommGroup.torsion (PageSum G₁ G₂ G₃)) = 8 := by
  rw [Nat.card_congr (pageTorsionEquiv G₁ G₂ G₃).toEquiv]
  simp

end ExoticS4.PageTorsionSum
