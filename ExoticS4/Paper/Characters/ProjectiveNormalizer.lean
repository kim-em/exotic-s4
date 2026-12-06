module

public import Mathlib.FieldTheory.Finite.Basic
public import ExoticS4.Paper.Characters.ProjectiveLineStabilizer
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The field automorphism of a normalized projective permutation

In the affine chart of the projective line, a permutation normalizing the projective
special linear group and fixing infinity conjugates square-slope affine maps to affine
maps. After fixing zero and one it is a field automorphism (X 1553–1555).
-/

public section

namespace ExoticS4.Characters.ProjectiveNormalizer

variable {F : Type*} [Field F]

/-- The restriction to the affine chart of the conjugation action on the stabilizer
of infinity. The target slope is allowed to be any element of the field. -/
def PreservesSquareAffine (σ : F → F) : Prop :=
  ∀ s : F, s ≠ 0 → ∀ t : F, ∃ a b : F, ∀ x : F, σ (s ^ 2 * x + t) = a * σ x + b

/-- Translations have no fixed points unless they are the identity; this singles them
out among affine maps with no restriction on the slope. -/
theorem map_add (σ : Equiv.Perm F) (h0 : σ 0 = 0) (h : PreservesSquareAffine σ)
    (x t : F) : σ (x + t) = σ x + σ t := by
  by_cases ht : t = 0
  · simp [ht, h0]
  obtain ⟨a, b, hab⟩ := h 1 one_ne_zero t
  have H (y : F) : σ (y + t) = a * σ y + b := by simpa using hab y
  have ha : a = 1 := by
    by_contra hn
    obtain ⟨y, hy⟩ := σ.surjective (b / (1 - a))
    have hfix : σ (y + t) = σ y := by
      rw [H, hy]
      field_simp [sub_ne_zero.mpr (Ne.symm hn)]
      ring
    exact ht (by simpa using σ.injective hfix)
  have hb : b = σ t := by simpa [h0] using (H 0).symm
  simpa [ha, hb] using H x

/-- A square dilation fixes zero. Its image under a permutation fixing zero
and one is multiplication by the image of its slope. -/
theorem map_square_mul (σ : Equiv.Perm F) (h0 : σ 0 = 0) (h1 : σ 1 = 1)
    (h : PreservesSquareAffine σ) (s x : F) : σ (s ^ 2 * x) = σ (s ^ 2) * σ x := by
  by_cases hs : s = 0
  · simp [hs, h0]
  obtain ⟨a, b, hab⟩ := h s hs 0
  have hb : b = 0 := by simpa [h0] using (hab 0).symm
  have ha : σ (s ^ 2) = a := by simpa [hb, h1] using hab 1
  simpa [ha, hb] using hab x

/-- A normalized permutation preserving square-slope affine maps is a field automorphism
over a finite field, in characteristic two as well as in odd characteristic. -/
def fieldEquiv [Finite F] (σ : Equiv.Perm F) (h0 : σ 0 = 0) (h1 : σ 1 = 1)
    (h : PreservesSquareAffine σ) : F ≃+* F where
  __ := σ
  map_add' := map_add σ h0 h
  map_mul' x y := by
    let f : F →+ F := { toFun := σ, map_zero' := h0, map_add' := map_add σ h0 h }
    have H := map_square_mul σ h0 h1 h
    by_cases h2 : (2 : F) = 0
    · have hsurj : Function.Surjective (fun z : F ↦ z ^ 2) := by
        apply Finite.surjective_of_injective
        intro a b hab
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab with e | e
        · exact e
        · linear_combination e - b * h2
      obtain ⟨s, rfl⟩ := hsurj x
      exact H s y
    · let u := (x + 1) / 2
      let v := (x - 1) / 2
      have hx : x = u ^ 2 - v ^ 2 := by dsimp [u, v]; field_simp; ring
      rw [hx, sub_mul]
      change f (u ^ 2 * y - v ^ 2 * y) = f (u ^ 2 - v ^ 2) * σ y
      rw [f.map_sub, f.map_sub]
      change σ (u ^ 2 * y) - σ (v ^ 2 * y) = _
      rw [H, H, sub_mul]
      rfl

/-- An automorphism of a finite field is one power of absolute Frobenius, uniformly
on every argument. -/
theorem exists_frobenius_power [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (e : F ≃+* F) : ∃ n : ℕ, ∀ x : F, e x = x ^ (p ^ n) := by
  let := Fintype.ofFinite F
  let := ZMod.algebra F p
  let f : F ≃ₐ[ZMod p] F := { e with
    map_smul' := fun c x ↦ by
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective c
      simp [Algebra.smul_def] }
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) F).2 f
  refine ⟨n, fun x ↦ ?_⟩
  have hx := DFunLike.congr_fun hn x
  simpa [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card, f]
    using hx.symm

open Matrix
open scoped LinearAlgebra.Projectivization

/-- The projective point with homogeneous coordinates `[x:1]`. -/
abbrev affinePoint (x : F) : ℙ F (Fin 2 → F) := ProjectiveLine.affine x

/-- The point at infinity, with homogeneous coordinates `[1:0]`. -/
abbrev infinity (F : Type*) [Field F] : ℙ F (Fin 2 → F) := ProjectiveLine.infinity F

/-- Equality in the affine chart recovers equality of field elements. -/
theorem affinePoint_injective : Function.Injective (affinePoint (F := F)) :=
  ProjectiveLine.affine_injective

/-- No affine point is the point at infinity. -/
theorem affinePoint_ne_infinity (x : F) : affinePoint x ≠ infinity F :=
  ProjectiveLine.affine_ne_infinity x

/-- The affine chart covers the complement of the point at infinity. -/
theorem exists_affinePoint {P : ℙ F (Fin 2 → F)} (hP : P ≠ infinity F) :
    ∃ x : F, P = affinePoint x :=
  (ProjectiveLine.eq_infinity_or_exists_affine P).resolve_left hP

private theorem exists_chartPerm (τ : Equiv.Perm (ℙ F (Fin 2 → F)))
    (hInf : τ (infinity F) = infinity F) :
    ∃ σ : Equiv.Perm F, ∀ x : F, τ (affinePoint x) = affinePoint (σ x) := by
  have H (x : F) : ∃ y, τ (affinePoint x) = affinePoint y :=
    exists_affinePoint (by rw [← hInf]; exact τ.injective.ne (affinePoint_ne_infinity x))
  choose f hf using H
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro x y h
    apply affinePoint_injective
    apply τ.injective
    rw [hf, hf, h]
  · intro y
    have hne : τ.symm (affinePoint y) ≠ infinity F := by
      intro he
      exact affinePoint_ne_infinity y ((τ.symm_apply_eq.mp he).trans hInf)
    obtain ⟨x, hx⟩ := exists_affinePoint hne
    refine ⟨x, affinePoint_injective ?_⟩
    rw [← hf, ← hx, τ.apply_symm_apply]

private theorem exists_square_affine_action (s : F) (hs : s ≠ 0) (t : F) :
    ∃ g : ProjectiveSpecialLinearGroup (Fin 2) F, g • infinity F = infinity F ∧
      ∀ x : F, g • affinePoint x = affinePoint (s ^ 2 * x + t) := by
  let g : SpecialLinearGroup (Fin 2) F := ⟨!![s, t / s; 0, s⁻¹], by simp [det_fin_two, hs]⟩
  have hg : g 1 0 = 0 := rfl
  refine ⟨projectiveQuotient F g, (ProjectiveLine.smul_infinity_eq_iff g).2 hg, fun x ↦ ?_⟩
  rw [affinePoint, ProjectiveLine.upper_smul_affine g hg]
  congr 1
  change (s * x + t / s) / s⁻¹ = s ^ 2 * x + t
  field_simp

/-- A projective permutation that normalizes the action of `PSL₂` and fixes infinity
induces an affine-chart permutation conjugating every square-slope affine map to an
affine map. Forward conjugation containment already suffices. -/
theorem exists_chartPerm_preservesSquareAffine (τ : Equiv.Perm (ℙ F (Fin 2 → F)))
    (hInf : τ (infinity F) = infinity F)
    (hn : ∀ g : ProjectiveSpecialLinearGroup (Fin 2) F,
      ∃ g' : ProjectiveSpecialLinearGroup (Fin 2) F, ∀ P : ℙ F (Fin 2 → F), τ (g • P) = g' • τ P) :
    ∃ σ : Equiv.Perm F, (∀ x : F, τ (affinePoint x) = affinePoint (σ x)) ∧
      PreservesSquareAffine σ := by
  obtain ⟨σ, hσ⟩ := exists_chartPerm τ hInf
  refine ⟨σ, hσ, fun s hs t ↦ ?_⟩
  obtain ⟨g, hi, hx⟩ := exists_square_affine_action s hs t
  obtain ⟨g', hg'⟩ := hn g
  have hi' : g' • infinity F = infinity F := by simpa [hi, hInf] using (hg' (infinity F)).symm
  obtain ⟨a, b, hab⟩ := ProjectiveLine.exists_affine_action ⟨g', hi'⟩
  refine ⟨a, b, fun x ↦ affinePoint_injective ?_⟩
  calc
    affinePoint (σ (s ^ 2 * x + t)) = τ (g • affinePoint x) := by rw [hx, hσ]
    _ = g' • affinePoint (σ x) := by rw [hg', hσ]
    _ = _ := hab _

/-- A permutation of the projective line which normalizes the projective special linear
action and fixes zero, one and infinity acts by a single field automorphism. -/
theorem exists_fieldEquiv [Finite F] (τ : Equiv.Perm (ℙ F (Fin 2 → F)))
    (hInf : τ (infinity F) = infinity F) (h0 : τ (affinePoint 0) = affinePoint 0)
    (h1 : τ (affinePoint 1) = affinePoint 1)
    (hn : ∀ g : ProjectiveSpecialLinearGroup (Fin 2) F,
      ∃ g' : ProjectiveSpecialLinearGroup (Fin 2) F, ∀ P : ℙ F (Fin 2 → F), τ (g • P) = g' • τ P) :
    ∃ e : F ≃+* F, ∀ x : F, τ (affinePoint x) = affinePoint (e x) := by
  obtain ⟨σ, hσ, ha⟩ := exists_chartPerm_preservesSquareAffine τ hInf hn
  exact ⟨fieldEquiv σ (affinePoint_injective ((hσ 0).symm.trans h0))
    (affinePoint_injective ((hσ 1).symm.trans h1)) ha, hσ⟩

/-- The normalized permutation is a common power of Frobenius on the whole affine chart. -/
theorem exists_projective_frobenius_power [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (τ : Equiv.Perm (ℙ F (Fin 2 → F))) (hInf : τ (infinity F) = infinity F)
    (h0 : τ (affinePoint 0) = affinePoint 0) (h1 : τ (affinePoint 1) = affinePoint 1)
    (hn : ∀ g : ProjectiveSpecialLinearGroup (Fin 2) F,
      ∃ g' : ProjectiveSpecialLinearGroup (Fin 2) F, ∀ P : ℙ F (Fin 2 → F), τ (g • P) = g' • τ P) :
    ∃ n : ℕ, ∀ x : F, τ (affinePoint x) = affinePoint (x ^ (p ^ n)) := by
  obtain ⟨e, he⟩ := exists_fieldEquiv τ hInf h0 h1 hn
  obtain ⟨n, hn⟩ := exists_frobenius_power p e
  exact ⟨n, fun x ↦ (he x).trans (congrArg affinePoint (hn x))⟩

end ExoticS4.Characters.ProjectiveNormalizer
