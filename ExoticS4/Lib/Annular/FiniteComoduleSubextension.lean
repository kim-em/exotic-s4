module

public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite subextensions of rational comodules

For the rational comodule model in X l.4345–4353, a short exact sequence with finite-dimensional
quotient contains a finite-dimensional short exact sequence over the same quotient.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace ExoticS4.Annular

universe u v w

variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- Given a short exact sequence `0 → U → M → V → 0` of comodules over a field with
finite-dimensional `V`, there is a finite-dimensional subcomodule `M₀` surjecting to `V`.
Its inverse image `U₀` in `U` is finite-dimensional, and the restricted sequence is short
exact. The two inclusions and the identity on `V` give a morphism of short complexes to
the original sequence. This supplies a finite-dimensional approximation of short exact
sequences for the rational comodule comparison in X l.4345–4353. -/
theorem exists_finite_comodule_subextension
    (S : ShortComplex (ComoduleCat.{u, v, w} k C)) (hS : S.ShortExact)
    [Module.Finite k S.X₃] :
    ∃ M₀ : Subcomodule k C S.X₂,
      let U₀ := M₀.comap S.f
      let j : ComoduleCat.of k C M₀ ⟶ S.X₂ := ComoduleCat.ofHom k C M₀.subtype
      let i : ComoduleCat.of k C U₀ ⟶ S.X₁ := ComoduleCat.ofHom k C U₀.subtype
      ∃ (f₀ : ComoduleCat.of k C U₀ ⟶ ComoduleCat.of k C M₀)
        (zero : f₀ ≫ (j ≫ S.g) = 0),
        let T := ShortComplex.mk f₀ (j ≫ S.g) zero
        Module.Finite k M₀ ∧ Module.Finite k U₀ ∧ T.ShortExact ∧
          ∃ φ : T ⟶ S, φ.τ₁ = i ∧ φ.τ₂ = j ∧ φ.τ₃ = 𝟙 S.X₃ := by
  obtain ⟨s, hs⟩ := S.g.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hS.comoduleCat_surjective_g)
  obtain ⟨M₀, hM₀, hsM₀⟩ := Subcomodule.exists_finite_subcomodule_of_fg (C := C) s.range
    (Module.Finite.iff_fg.mp (Module.Finite.range s))
  let U₀ := M₀.comap S.f
  let j : ComoduleCat.of k C M₀ ⟶ S.X₂ := ComoduleCat.ofHom k C M₀.subtype
  let i : ComoduleCat.of k C U₀ ⟶ S.X₁ := ComoduleCat.ofHom k C U₀.subtype
  let f₀ : ComoduleCat.of k C U₀ ⟶ ComoduleCat.of k C M₀ :=
    ComoduleCat.ofHom k C ((S.f.comp U₀.subtype).codRestrict M₀ fun x ↦ by
      simpa only [Comodule.Hom.comp_apply, Subcomodule.subtype_apply]
        using Subcomodule.mem_comap.mp x.property)
  have hf₀ (x : U₀) : (f₀ x : S.X₂) = S.f (x : S.X₁) := by
    simp only [f₀, ComoduleCat.hom_ofHom, Comodule.Hom.codRestrict_apply,
      Comodule.Hom.comp_apply, Subcomodule.subtype_apply]
  have hg (x : M₀) : (j ≫ S.g) x = S.g (x : S.X₂) := by
    rw [ComoduleCat.comp_apply k C]
    simp only [j, ComoduleCat.hom_ofHom, Subcomodule.subtype_apply]
  have hleft : i ≫ S.f = f₀ ≫ j := by
    apply ComoduleCat.hom_ext k C
    intro x
    rw [ComoduleCat.comp_apply k C, ComoduleCat.comp_apply k C]
    simpa only [i, j, ComoduleCat.hom_ofHom, Subcomodule.subtype_apply]
      using (hf₀ x).symm
  have hzero : f₀ ≫ (j ≫ S.g) = 0 := by
    rw [← Category.assoc, ← hleft, Category.assoc, S.zero, comp_zero]
  let T := ShortComplex.mk f₀ (j ≫ S.g) hzero
  have hinj : Function.Injective f₀ := by
    intro x y hxy
    apply Subtype.ext
    apply hS.comoduleCat_injective_f
    rw [← hf₀ x, ← hf₀ y, hxy]
  have hsurj : Function.Surjective T.g := by
    intro y
    refine ⟨⟨s y, hsM₀ ⟨y, rfl⟩⟩, ?_⟩
    change (j ≫ S.g) _ = y
    rw [hg]
    exact LinearMap.congr_fun hs y
  have hex : Function.Exact T.f T.g := by
    have h := S.comoduleCat_exact_iff_function_exact.mp hS.exact
    intro m
    constructor
    · intro hm
      change (j ≫ S.g) m = 0 at hm
      rw [hg] at hm
      obtain ⟨x, hx⟩ := (h (m : S.X₂)).mp hm
      have hx₀ : x ∈ U₀ := Subcomodule.mem_comap.mpr (hx.symm ▸ m.property)
      exact ⟨⟨x, hx₀⟩, Subtype.ext ((hf₀ _).trans hx)⟩
    · rintro ⟨x, rfl⟩
      exact congrArg (fun f : T.X₁ ⟶ T.X₃ ↦ f x) hzero
  let : Module.Finite k M₀ := hM₀
  have hU₀ : Module.Finite k U₀ := Module.Finite.of_injective f₀.toLinearMap hinj
  refine ⟨M₀, f₀, hzero, hM₀, hU₀, ComoduleCat.shortComplex_shortExact T hex hinj hsurj, ?_⟩
  exact ⟨{ τ₁ := i, τ₂ := j, τ₃ := 𝟙 _, comm₁₂ := hleft, comm₂₃ := (Category.comp_id _).symm },
    rfl, rfl, rfl⟩

end ExoticS4.Annular
