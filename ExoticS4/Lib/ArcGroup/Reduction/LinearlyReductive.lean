/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.Induced
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive

/-!
# Induction from linearly reductive subgroups is acyclic

For step A of the characteristic-zero route to X Lemma 7.9 (lines 4830–4913),
the homogeneous resolution has terms induced from the constant group. This
file proves their required acyclicity without assuming a Shapiro theorem:
every comodule over a linearly reductive coalgebra is injective, induction
preserves injectives, and injective coefficients are Hochschild acyclic.

The subgroup, its homogeneous resolution, and the comparison with the actual
arc Hochschild complex are not constructed here.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace ExoticS4.ArcGroup.Reduction

universe u

variable {k : Type u} [Field k] {C : Type u} [Ring C] [Bialgebra k C]

/-- An embedding into a completely reducible comodule splits equivariantly. -/
theorem exists_retraction_of_completelyReducible
    {X Y : ComoduleCat.{u, u, u} k C} (f : Comodule.Hom k C X Y) (hf : Function.Injective f)
    (hY : Comodule.IsCompletelyReducible k C Y) :
    ∃ r : Comodule.Hom k C Y X, r.comp f = Comodule.Hom.id k C X := by
  obtain ⟨Q, hQ⟩ := hY.exists_isCompl f.range
  let fW := f.codRestrict f.range (Comodule.Hom.mem_range_self f)
  have hb : Function.Bijective fW := by
    constructor
    · intro x y h
      apply hf
      simpa only [fW, Comodule.Hom.codRestrict_apply] using congrArg Subtype.val h
    · intro y
      obtain ⟨x, hx⟩ := Comodule.Hom.mem_range.mp y.property
      exact ⟨x, Subtype.ext (by simpa only [fW, Comodule.Hom.codRestrict_apply] using hx)⟩
  let p := (Subcomodule.projection f.range Q hQ).codRestrict f.range
    (Subcomodule.projection_apply_mem hQ)
  have hp : p.comp f = fW := by
    apply Comodule.Hom.ext
    intro x
    apply Subtype.ext
    simpa only [p, fW, Comodule.Hom.comp_apply, Comodule.Hom.codRestrict_apply] using
      (Subcomodule.projection_apply_of_mem_left hQ (Comodule.Hom.mem_range_self f x))
  refine ⟨(fW.inverse hb).comp p, ?_⟩
  rw [Comodule.Hom.comp_assoc, hp, Comodule.Hom.inverse_comp_self]

/-- Every comodule over a linearly reductive coalgebra is injective, without a
finite-dimensionality assumption on the coefficient. -/
theorem injective_of_linearlyReductive (hC : Coalgebra.IsLinearlyReductive.{u, u, u} k C)
    (M : ComoduleCat.{u, u, u} k C) : Injective M where
  factors := by
    intro X Y g f hf
    have hfi : Function.Injective (f : Comodule.Hom k C X Y) :=
      (ModuleCat.mono_iff_injective ((forget₂ (ComoduleCat k C) (ModuleCat k)).map f)).mp
        (inferInstance)
    obtain ⟨r, hr⟩ := exists_retraction_of_completelyReducible
      (f : Comodule.Hom k C X Y) hfi (hC.isCompletelyReducible_same_universe k Y)
    exact ⟨g.comp r, (Comodule.Hom.comp_assoc g r f).trans
      ((congrArg (Comodule.Hom.comp g) hr).trans (Comodule.Hom.comp_id g))⟩

/-- All coefficients induced from a linearly reductive coalgebra have zero positive
Hochschild cohomology. For coordinate Hopf algebras this is the induced-term acyclicity
needed in step A of X Lemma 7.9 (X lines 4830–4913). -/
theorem isZero_cohomology_induced_of_linearlyReductive
    {D : Type u} [Ring D] [Bialgebra k D] (f : C →ₗc[k] D)
    (hD : Coalgebra.IsLinearlyReductive.{u, u, u} k D)
    (M : ComoduleCat.{u, u, u} k D) (n : ℕ) :
    Limits.IsZero (Comodule.Cohomology.cohomology k C
      ((ComoduleCat.inducedFunctor f).obj M) (n + 1)) := by
  let _ := injective_of_linearlyReductive hD M
  exact isZero_cohomology_induced_of_injective f M n

end ExoticS4.ArcGroup.Reduction
