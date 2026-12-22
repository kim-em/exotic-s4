module

public import ExoticS4.Lib.Strict.CompletedVerdier
public import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Comparing the end actions before taking Verdier fractions

F 3161–3177 uses local nilpotence on ordinary morphisms. The two adjacent
terms in the exact Hom sequence of the cone are its kernel and cokernel
tests. Powers may depend on the individual morphism in either test.
-/

@[expose] public noncomputable section

namespace ExoticS4.Strict.LowerWidth

open CategoryTheory Pretriangulated Limits
open Category Preadditive

variable {C : Type*} [Category* C] [Preadditive C] {A B : C}

/-- Difference between the target and source actions on an ordinary Hom
(F 3163–3171). -/
def endDifference (u : End A) (v : End B) (x : A ⟶ B) : A ⟶ B :=
  x ≫ v.asHom - u.asHom ≫ x

/-- The end comparison in F 3163–3171 is elementwise local nilpotence. -/
def NilpotentEndDifference (u : End A) (v : End B) : Prop :=
  ∀ x, ∃ n : ℕ, (endDifference u v)^[n] x = 0

private theorem kernel_power (u : End A) (v : End B) (n : ℕ) (x : A ⟶ B)
    (h : (endDifference u v)^[n] x = 0) (hx : u.asHom ≫ x = 0) :
    x ≫ (v ^ n).asHom = 0 :=
  match n with
  | 0 => by simpa using h
  | n + 1 =>
    have hδ : endDifference u v x = x ≫ v.asHom := by simp [endDifference, hx]
    have ih :=  kernel_power u v n (endDifference u v x) (Function.iterate_succ_apply _ n x ▸ h)
      (by simp [hδ, ← assoc, hx])
    by simpa [hδ, pow_succ, assoc] using ih

private theorem cokernel_power (u : End A) (v : End B) (n : ℕ) (x : A ⟶ B)
    (h : (endDifference u v)^[n] x = 0) :
    ∃ y : A ⟶ B, x ≫ (v ^ n).asHom = u.asHom ≫ y :=
  match n with
  | 0 => ⟨0, by simpa using h⟩
  | n + 1 =>
    let ⟨y, hy⟩ := cokernel_power u v n (endDifference u v x)
      (Function.iterate_succ_apply _ n x ▸ h)
    have eqn : x ≫ (v ^ (n + 1)).asHom - u.asHom ≫ x ≫ (v ^ n).asHom = u.asHom ≫ y := by
      simpa only [endDifference, sub_comp, pow_succ, End.mul_asHom, assoc] using hy
    ⟨y + x ≫ (v ^ n).asHom, by rw [comp_add, ← eqn, sub_add_cancel]⟩

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

private theorem cone_torsion {Z : C} (u : End A) (i : A ⟶ Z) (p : Z ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk u.asHom i p ∈ distTriang C) (v : End B)
    (h₀ : NilpotentEndDifference u v)
    (h₁ : NilpotentEndDifference (End.of (u.asHom⟦1⟧')) v) (x : Z ⟶ B) :
    ∃ n : ℕ, x ≫ (v ^ n).asHom = 0 :=
  let T := Triangle.mk u.asHom i p
  let ⟨m, hm⟩ := h₀ (i ≫ x)
  have hui : u.asHom ≫ i = 0 := comp_distTriang_mor_zero₁₂ T hT
  have hix := kernel_power u v m (i ≫ x) hm (by simp [← assoc, hui])
  let ⟨z, hz⟩ := T.yoneda_exact₃ hT (x ≫ (v ^ m).asHom) (by simpa [T, assoc] using hix)
  (h₁ z).elim fun n hn =>
  (cokernel_power (End.of (u.asHom⟦1⟧')) v n z hn).elim fun y hy =>
  have hp : p ≫ u.asHom⟦1⟧' = 0 := comp_distTriang_mor_zero₃₁ T hT
  ⟨n + m, calc
    x ≫ (v ^ (n + m)).asHom = (x ≫ (v ^ m).asHom) ≫ (v ^ n).asHom := by
      simp [pow_add, assoc]
    _ = p ≫ (z ≫ (v ^ n).asHom) := by rw [hz, assoc]; rfl
    _ = 0 := by simp only [hy, ← assoc, hp, zero_comp]
  ⟩

/-- A geometric cone passes the roof-refinement test in all degrees if
the ordinary end differences are locally nilpotent on the two adjacent
Hom groups. Only powers of the matching target denominator are used
(F 3161–3177). -/
theorem shiftedTargetTorsion_of_endDifference (D : Submonoid (End B)) (v : D)
    {Z : C} (u : End A) (i : A ⟶ Z) (p : Z ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk u.asHom i p ∈ distTriang C)
    (h : ∀ j : ℤ, let w := (shiftFunctor C j).mapEnd B v.val
      NilpotentEndDifference u w ∧ NilpotentEndDifference (End.of (u.asHom⟦1⟧')) w) :
    shiftedTargetTorsion D Z := fun j x =>
  letI : (shiftEquiv C j).functor.Additive := inferInstanceAs (shiftFunctor C j).Additive
  let adj := (shiftEquiv C j).toAdjunction
  let w := (shiftFunctor C (-j)).mapEnd B v.val
  let ⟨n, hn⟩ := cone_torsion u i p hT w (h (-j)).1 (h (-j)).2 (adj.homEquiv Z B x)
  have eqn : adj.homEquiv Z B x ≫ (shiftEquiv C j).inverse.map (v ^ n).val.asHom = 0 :=
    show adj.homEquiv Z B x ≫ ((v.val ^ n).asHom⟦-j⟧') = 0 from
      by simpa only [w, ← map_pow, Functor.mapEnd_apply_asHom] using hn
  ⟨v ^ n, (adj.homEquiv Z B).injective (by
    simpa only [adj.homEquiv_naturality_right, adj.homAddEquiv_zero] using eqn)⟩

end ExoticS4.Strict.LowerWidth
