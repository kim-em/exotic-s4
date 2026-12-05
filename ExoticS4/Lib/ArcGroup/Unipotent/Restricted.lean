/-
The restricted relative current complex for X Lemma 7.9.
-/
module

public import ExoticS4.Lib.ArcGroup.Unipotent.Weights
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Exact.Basic

/-!
# Restricted relative current cohomology

X lines 4892–4901 require a direct sum of weight spaces, not a completed product.
The full-dual Step C proof now yields exactness of this actual restricted complex:
weight projectors choose primitives without introducing new weights, and direct sums
preserve exactness. This is a Lie-side theorem; no rational/unipotent comparison is
assumed here.
-/

@[expose] public section

noncomputable section

open scoped DirectSum
open CategoryTheory TauCeti.LieModule.Cohomology

namespace ExoticS4.ArcGroup.Unipotent

variable (k : Type) [Field k]

/-- The restricted relative cochains: finite sums of fixed-weight relative forms. -/
abbrev RestrictedRelativeCochains (n : ℕ) := ⨁ w : ℕ, weightRelativeCochains k w n

/-- The differential acts weight by weight, preserving finite weight support. -/
def restrictedRelativeD (n : ℕ) :
    RestrictedRelativeCochains k n →ₗ[k] RestrictedRelativeCochains k (n + 1) :=
  DirectSum.lmap fun w ↦ cochainSubcomplexD (weightRelativeCochains k w)
    (fun _ _ ↦ d_mem_weightRelativeCochains k) n

theorem restrictedRelativeD_sq (n : ℕ) :
    restrictedRelativeD k (n + 1) ∘ₗ restrictedRelativeD k n = 0 := by
  refine LinearMap.ext fun ω ↦ DFinsupp.ext fun w ↦ ?_
  simp only [LinearMap.comp_apply, restrictedRelativeD, DirectSum.lmap_apply,
    LinearMap.zero_apply, DFinsupp.zero_apply]
  exact DFunLike.congr_fun (cochainSubcomplexD_comp_cochainSubcomplexD
    (weightRelativeCochains k w) (fun _ _ ↦ d_mem_weightRelativeCochains k) n) (ω w)

/-- The restricted CE complex, retaining only finite sums of rotation weights. -/
def restrictedRelativeComplex : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of k (RestrictedRelativeCochains k n))
    (fun n ↦ ModuleCat.ofHom (restrictedRelativeD k n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, restrictedRelativeD_sq, ModuleCat.ofHom_zero]

theorem restrictedRelativeComplex_d_succ (n : ℕ) :
    (restrictedRelativeComplex k).d n (n + 1) = ModuleCat.ofHom (restrictedRelativeD k n) :=
  by simp [restrictedRelativeComplex]

variable [CharZero k]

/-- Exactness of each fixed-weight relative complex as a pair of module maps. -/
theorem weightRelativeD_exact (w n : ℕ) :
    Function.Exact
      (cochainSubcomplexD (weightRelativeCochains k w)
        (fun _ _ ↦ d_mem_weightRelativeCochains k) n)
      (cochainSubcomplexD (weightRelativeCochains k w)
        (fun _ _ ↦ d_mem_weightRelativeCochains k) (n + 1)) := by
  intro ω
  constructor
  · intro hω
    have hd : d k (PolyCurrents k) (Coeff k) (n + 1) ω.val = 0 := by
      rw [← coe_cochainSubcomplexD (weightRelativeCochains k w)
        (fun _ _ ↦ d_mem_weightRelativeCochains k) ω]
      exact congrArg Subtype.val hω
    obtain ⟨θ, hθ, hθd⟩ := exists_weightRelativeCochain_d_eq k w n ω.val ω.property hd
    exact ⟨⟨θ, hθ⟩, Subtype.ext ((coe_cochainSubcomplexD (weightRelativeCochains k w)
      (fun _ _ ↦ d_mem_weightRelativeCochains k) ⟨θ, hθ⟩).trans hθd)⟩
  · rintro ⟨θ, rfl⟩
    exact DFunLike.congr_fun (cochainSubcomplexD_comp_cochainSubcomplexD
      (weightRelativeCochains k w) (fun _ _ ↦ d_mem_weightRelativeCochains k) n) θ

/-- Finite sums of weights admit finite sums of primitives. -/
theorem restrictedRelativeD_exact (n : ℕ) :
    Function.Exact (restrictedRelativeD k n) (restrictedRelativeD k (n + 1)) :=
  LinearMap.exact_iff.mpr (by
    simp_rw [restrictedRelativeD, DirectSum.ker_lmap, DirectSum.range_lmap,
      fun w ↦ LinearMap.exact_iff.mp (weightRelativeD_exact k w n)])

/-- Every restricted relative cocycle has a restricted relative primitive. -/
theorem exists_restrictedRelativeCochain_d_eq (n : ℕ)
    (ω : RestrictedRelativeCochains k (n + 1)) (hω : restrictedRelativeD k (n + 1) ω = 0) :
    ∃ θ : RestrictedRelativeCochains k n, restrictedRelativeD k n θ = ω :=
  (restrictedRelativeD_exact k n ω).mp hω

/-- The actual restricted relative CE complex is acyclic in positive degrees.
This closes the full-dual/restricted-dual issue on the Lie side of X Lemma 7.9. -/
theorem restrictedRelativeCohomologyVanishes (n : ℕ) :
    CategoryTheory.Limits.IsZero ((restrictedRelativeComplex k).homology (n + 1)) := by
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ?_
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    CategoryTheory.ShortComplex.moduleCat_exact_iff]
  intro ω hω
  change ((restrictedRelativeComplex k).d (n + 1) (n + 2)) ω = 0 at hω
  rw [restrictedRelativeComplex_d_succ k (n + 1)] at hω
  obtain ⟨θ, hθ⟩ := exists_restrictedRelativeCochain_d_eq k n ω hω
  refine ⟨θ, ?_⟩
  change ((restrictedRelativeComplex k).d n (n + 1)) θ = ω
  rw [restrictedRelativeComplex_d_succ k n]
  exact hθ

end ExoticS4.ArcGroup.Unipotent
