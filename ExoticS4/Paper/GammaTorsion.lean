/-
Proposition 5.2: the torsion of the charge group Γ (the assembly).
-/
module

public import ExoticS4.Paper.ChargeTorsion
public import ExoticS4.Paper.PageTorsionSum

/-!
# The charge group Γ and the torsion in Proposition 5.2 (X l.2790, 2795-2844)

Paper X sets `Γ = B_Σ ⊕ B_YM` (X l.2790) and proves that, for one recipient, the torsion
subgroup of `Γ` is `(Z/2)^5`: `(Z/2)^3` from the three connected Heegaard pages and `(Z/2)^2`
from `B_YM` (X l.2795-2803 for the pages, l.2804-2844 for the match part).

The two halves are formalized in the repository:

* `ExoticS4.PageTorsionSum.pageTorsionEquiv`: the torsion of the product of the three page
  quotients `B₁ × B₂ × B₃` is `ZMod 2 × ZMod 2 × ZMod 2` (`PageChargeTorsion` for one page).
* `ExoticS4.ChargeTorsion.slotChargeTorsionEquivZMod`: the torsion of the slot presentation
  of `B_YM` is `ZMod 2 × ZMod 2` (X l.2805-2812, 2817-2844).

This file records the assembly: for the *models* `B_Σ := B₁ × B₂ × B₃` and `B_YM :=
SlotChargeGroup`, the torsion of their direct sum is `(Z/2)^5`. Since both summands are
independent summands of `Γ` by definition (X l.2790), the torsion of `Γ` is the product of the
torsion subgroups; see `gammaTorsionEquiv` and `card_torsion_gamma`.

**Scope.** This is a product argument only, like the page part. It does not construct
`B_Σ` or `B_YM` from `C₀`, the match lattices and the incidence functionals `o_l` (X l.2684,
2763-2773); the identification of the slot presentation of X l.2805-2812 with that concrete
presentation (PI-058) is formalized as the comparison of the two presentations of the match part
in `ExoticS4.Paper.ChargeTorsion` (`slotChargeTorsionEquiv`, `slotChargeTorsionEquivZMod`), but
the concrete `B_YM` itself is not. Consequently the statement here is about the formal product of
the two formalized models. The sign group action on `Γ` (X l.2791-2792) and the characteristic
zero clause of Proposition 5.4 are not treated here.
-/

@[expose] public section

namespace ExoticS4.GammaTorsion

open ExoticS4.PageCharge ExoticS4.PageTorsionSum ExoticS4.ChargeTorsion

variable {ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ : Type*}
variable [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- The charge group `Γ = B_Σ ⊕ B_YM` of X l.2790, for the formalized models: the product of the
three page quotients (`B_Σ`, X l.2703-2705) and the slot presentation of the match part
(`B_YM`, X l.2805-2812). -/
abbrev Gamma (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂) (G₃ : Page ι₃ P₃ E₃) : Type _ :=
  PageSum G₁ G₂ G₃ × SlotChargeGroup

/-- **Proposition 5.2, assembly** (X l.2790, l.2795-2796): the torsion subgroup of
`Γ = B_Σ ⊕ B_YM` is `ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2`, the `(Z/2)^5` of the paper. -/
noncomputable def gammaTorsionEquiv (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂)
    (G₃ : Page ι₃ P₃ E₃) :
    AddCommGroup.torsion (Gamma G₁ G₂ G₃) ≃+
      (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :=
  (torsionProdEquiv.trans
      (AddEquiv.prodCongr (pageTorsionEquiv G₁ G₂ G₃) slotChargeTorsionEquivZMod)).trans
    (AddEquiv.prodAssoc.trans
      (AddEquiv.prodCongr (AddEquiv.refl (ZMod 2)) AddEquiv.prodAssoc))

/-- **Proposition 5.2, assembly** (X l.2790, l.2795-2796): the torsion subgroup of
`Γ = B_Σ ⊕ B_YM` has order `2 ^ 5 = 32`, for one recipient. -/
theorem card_torsion_gamma (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂) (G₃ : Page ι₃ P₃ E₃) :
    Nat.card (AddCommGroup.torsion (Gamma G₁ G₂ G₃)) = 32 := by
  rw [Nat.card_congr (gammaTorsionEquiv G₁ G₂ G₃).toEquiv]
  simp [ZMod.card]

/-- **Proposition 5.2, exponent clause** (X l.2795-2796): every element of the torsion subgroup
of `Γ` is killed by `2` — the group is elementary abelian. -/
theorem two_nsmul_torsion_gamma (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂) (G₃ : Page ι₃ P₃ E₃)
    (x : AddCommGroup.torsion (Gamma G₁ G₂ G₃)) : 2 • x = 0 := by
  apply (gammaTorsionEquiv G₁ G₂ G₃).injective
  rw [map_nsmul, map_zero]
  ext <;> simp [show (2 : ZMod 2) = 0 from rfl]

/-- Negation fixes every torsion element of the formal charge group of X l.2790,
by the exponent clause of Proposition 5.2 (X l.2795-2796). -/
theorem neg_torsion {G₁ : Page ι₁ P₁ E₁} {G₂ : Page ι₂ P₂ E₂} {G₃ : Page ι₃ P₃ E₃}
    (x : AddCommGroup.torsion (Gamma G₁ G₂ G₃)) : -x = x := by
  apply Eq.symm
  exact eq_neg_iff_add_eq_zero.mpr (by simpa [two_nsmul] using two_nsmul_torsion_gamma G₁ G₂ G₃ x)

/-- The torsion of the one-color charge group `Γ`, as a function of `Fin 5 → ZMod 2`. This is
`gammaTorsionEquiv` followed by the equivalence between the five-fold product and `Fin 5 → ZMod 2`,
the indexing used in `Paper/ChargeRecipients` for the `m`-recipient statement. -/
noncomputable def gammaTorsionEquivPi {ι₁ P₁ E₁ ι₂ P₂ E₂ ι₃ P₃ E₃ : Type*}
    [Finite E₁] [Nonempty E₁] [Finite E₂] [Nonempty E₂] [Finite E₃] [Nonempty E₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (G₁ : Page ι₁ P₁ E₁) (G₂ : Page ι₂ P₂ E₂) (G₃ : Page ι₃ P₃ E₃) :
    AddCommGroup.torsion (Gamma G₁ G₂ G₃) ≃+ (Fin 5 → ZMod 2) :=
  (gammaTorsionEquiv G₁ G₂ G₃).trans
    { toFun := fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2]
      invFun := fun f => (f 0, (f 1, (f 2, (f 3, f 4))))
      left_inv := fun x => by simp
      right_inv := fun f => by funext i; fin_cases i <;> rfl
      map_add' := fun x y => by
        ext i; fin_cases i <;> rfl }

end ExoticS4.GammaTorsion
