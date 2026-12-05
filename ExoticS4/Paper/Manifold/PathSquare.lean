/-
Path homotopies from maps of the square.
-/
module

public import Mathlib

/-!
# Path homotopies from maps of the square

The relations (2.4)-(2.5) of paper X (l.738-740) come from maps of a square into the bundle:
one side of the square is a loop in the fiber and the other a path in the base. This file has
the two general facts used for that, in an arbitrary topological space.

## Main declarations

* `ExoticS4.KnotBar.pathOn`: the image of a path under a function that is continuous on a set
  containing the path.
* `ExoticS4.KnotBar.homotopic_of_square`: for a continuous map `H` of the square, going along
  the bottom and up the right side is homotopic to going up the left side and along the top.
* `ExoticS4.KnotBar.conj_of_three_squares`: three such squares placed side by side.
-/

@[expose] public section

open scoped unitInterval

namespace ExoticS4.KnotBar

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of a path under a function that is continuous on a set containing the path. -/
def pathOn {x y : X} (γ : Path x y) {j : X → Y} {S : Set X} (hj : ContinuousOn j S)
    (h : ∀ t, γ t ∈ S) : Path (j x) (j y) where
  toFun t := j (γ t)
  continuous_toFun := hj.comp_continuous γ.continuous h
  source' := by simp
  target' := by simp

@[simp]
theorem pathOn_apply {x y : X} (γ : Path x y) {j : X → Y} {S : Set X} (hj : ContinuousOn j S)
    (h : ∀ t, γ t ∈ S) (t : I) : pathOn γ hj h t = j (γ t) := rfl

/-- For a continuous map `H` of the square, the path along the bottom and up the right side is
homotopic to the path up the left side and along the top. The four sides are arbitrary paths
that agree pointwise with the restrictions of `H`, so that no casts of endpoints are needed. -/
theorem homotopic_of_square (H : C(I × I, X)) {a b c d : X} (bot : Path a b) (right : Path b d)
    (left : Path a c) (top : Path c d) (hb : ∀ s, bot s = H (s, 0)) (hr : ∀ t, right t = H (1, t))
    (hl : ∀ t, left t = H (0, t)) (ht : ∀ s, top s = H (s, 1)) :
    (bot.trans right).Homotopic (left.trans top) := by
  have ha : a = H (0, 0) := by rw [← hb 0, bot.source]
  have hd : d = H (1, 1) := by rw [← hr 1, right.target]
  subst ha hd
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let P₁ : Path ((0 : I), (0 : I)) (1, 1) :=
    (Path.id.prod (Path.refl 0)).trans ((Path.refl 1).prod Path.id)
  let P₂ : Path ((0 : I), (0 : I)) (1, 1) :=
    ((Path.refl 0).prod Path.id).trans (Path.id.prod (Path.refl 1))
  have h : (P₁.map H.continuous).Homotopic (P₂.map H.continuous) :=
    (SimplyConnectedSpace.paths_homotopic P₁ P₂).map H
  have e₁ : bot.trans right = P₁.map H.continuous := by
    ext t
    simp only [Path.trans_apply, Path.map_coe, Function.comp_apply, P₁, Path.prod_coe]
    split_ifs <;> simp [hb, hr]
  have e₂ : left.trans top = P₂.map H.continuous := by
    ext t
    simp only [Path.trans_apply, Path.map_coe, Function.comp_apply, P₂, Path.prod_coe]
    split_ifs <;> simp [hl, ht]
  rw [e₁, e₂]
  exact h

/-- Three squares side by side: if `g₀ u₁ ≃ u₁ g₁`, `g₁ u₂ ≃ u₂ g₂` and `g₂ u₃ ≃ u₃ g₃`, then
`g₀ (u₁ u₂ u₃) ≃ (u₁ u₂ u₃) g₃`. -/
theorem conj_of_three_squares {x₀ x₁ x₂ x₃ : X} {g₀ : Path x₀ x₀} {g₁ : Path x₁ x₁}
    {g₂ : Path x₂ x₂} {g₃ : Path x₃ x₃} {u₁ : Path x₀ x₁} {u₂ : Path x₁ x₂} {u₃ : Path x₂ x₃}
    (h₁ : (g₀.trans u₁).Homotopic (u₁.trans g₁)) (h₂ : (g₁.trans u₂).Homotopic (u₂.trans g₂))
    (h₃ : (g₂.trans u₃).Homotopic (u₃.trans g₃)) :
    (g₀.trans ((u₁.trans u₂).trans u₃)).Homotopic (((u₁.trans u₂).trans u₃).trans g₃) := by
  rw [← Path.Homotopic.Quotient.eq] at h₁ h₂ h₃ ⊢
  simp only [Path.Homotopic.Quotient.mk_trans] at h₁ h₂ h₃ ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc, h₁,
    Path.Homotopic.Quotient.trans_assoc _ (.mk g₁), h₂,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc _ (.mk g₂), h₃,
    ← Path.Homotopic.Quotient.trans_assoc]

end ExoticS4.KnotBar
