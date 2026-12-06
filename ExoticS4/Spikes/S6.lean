module

public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.CategoryTheory.Iso

/-!
# The two Hom tests for the extreme line

For the positive crossing in X l.2535–2541 the later resolution gives a map from the
shifted extreme through line to the split stack. Work in the degree-zero category of
graded Homs after adjoining the root and splitting the projectors.
-/

@[expose] public section

namespace ExoticS4.Spikes.S6

open CategoryTheory

/-- For either extreme test object mapping to the turnback, the ratio of squared
translations is the inverse of `a ^ 2`. Local unipotence annihilates each class
by a power of the displayed scalar difference (X l.2414–2417, 2500–2504, 2514–2520). -/
theorem eq_zero_of_turnback_rotation {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {a : k} (ha : a ^ 2 ≠ 1) (x : V)
    (hnil : ∃ n : ℕ, ((a ^ 2)⁻¹ - 1) ^ n • x = 0) : x = 0 := by
  obtain ⟨n, hn⟩ := hnil
  exact (smul_eq_zero.mp hn).resolve_left (pow_ne_zero n (sub_ne_zero.mpr (by simpa using ha)))

/-- X l.2535–2541. To identify the two summands it suffices to test postcomposition
at the source and target of the *same* projected triangle map. -/
theorem isIso_of_extreme_hom_tests {C : Type*} [Category* C] {T P : C} (f : T ⟶ P)
    (hT : Function.Injective (fun g : T ⟶ T => g ≫ f))
    (hP : Function.Surjective (fun g : P ⟶ T => g ≫ f)) : IsIso f := by
  obtain ⟨g, hg : g ≫ f = 𝟙 P⟩ := hP (𝟙 P)
  exact ⟨g, hT (by simp [Category.assoc, hg]), hg⟩

end ExoticS4.Spikes.S6
