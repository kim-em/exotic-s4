/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.Lie.Cohomology.Relative.Map

/-!
# Relative cochains for split Lie algebras

For the positive-current comparison in X Lemma 7.9 (lines 4830–4913), relative
cochains for the constant subalgebra are invariant cochains on its complementary
Lie ideal. Extension uses the projection onto the ideal.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti AlternatingMap
open TauCeti.LieModule.Cohomology

namespace ExoticS4.ArcGroup.Reduction.SplitRelative

variable {k L M : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
  [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]

variable (H : LieSubalgebra k L) (I : LieIdeal k L)

/-- Projection to the complementary ideal, along the relative subalgebra. -/
structure Projection where
  /-- The projection is equivariant for the action of the relative subalgebra. -/
  proj : L →ₗ⁅k, H⁆ I
  proj_ideal (x : I) : proj x.val = x
  proj_subalgebra (x : H) : proj x.val = 0
  sub_proj_mem (x : L) : x - (proj x).val ∈ H

variable (p : Projection H I)

private theorem lie_extend (n : ℕ) (y : H) (ω : I [⋀^Fin n]→ₗ[k] M) :
    ⁅(y : L), ω.compLinearMap p.proj.toLinearMap⁆ =
      ⁅y, ω⁆.compLinearMap p.proj.toLinearMap := by
  rw [LieSubalgebra.coe_bracket_of_module]
  ext v
  simp only [lie_apply, AlternatingMap.compLinearMap_apply]
  congr 2
  refine funext fun i ↦ congrArg ω (funext fun j ↦ ?_)
  rcases eq_or_ne j i with rfl | hij
  · simpa using p.proj.map_lie y (v j)
  · simp [Function.update_of_ne hij]

private theorem lie_restrict (n : ℕ) (y : H) (ω : L [⋀^Fin n]→ₗ[k] M) :
    ⁅y, ω.compLinearMap I.incl.toLinearMap⁆ =
      ⁅(y : L), ω⁆.compLinearMap I.incl.toLinearMap := by
  rw [LieSubalgebra.coe_bracket_of_module]
  ext v
  simp only [lie_apply, AlternatingMap.compLinearMap_apply]
  congr 2
  refine funext fun i ↦ congrArg ω (funext fun j ↦ ?_)
  rcases eq_or_ne j i with rfl | hij
  · simp only [Function.update_self]
    rfl
  · simp [Function.update_of_ne hij]

/-- A relative cochain restricts to an invariant cochain on the complementary ideal. -/
def restrict (n : ℕ) : relativeCochains k M H n →ₗ[k]
    LieModule.maxTrivSubmodule k H (I [⋀^Fin n]→ₗ[k] M) where
  toFun ω := ⟨ω.val.compLinearMap I.incl.toLinearMap,
    (LieModule.mem_maxTrivSubmodule k H _ _).mpr fun y ↦ by
      rw [lie_restrict, (mem_relativeCochains_iff.mp ω.property).2 y y.property,
        AlternatingMap.zero_compLinearMap]⟩
  map_add' _ _ := Subtype.ext (AlternatingMap.ext fun _ ↦ by simp)
  map_smul' _ _ := Subtype.ext (AlternatingMap.ext fun _ ↦ by simp)

/-- Extension along the projection turns an invariant cochain on the
complementary ideal into a relative cochain. -/
def extend (n : ℕ) :
    LieModule.maxTrivSubmodule k H (I [⋀^Fin n]→ₗ[k] M) →ₗ[k] relativeCochains k M H n where
  toFun ω := ⟨ω.val.compLinearMap p.proj.toLinearMap,
    mem_relativeCochains_iff.mpr ⟨
      fun v j hj ↦ ω.val.map_coord_zero j (p.proj_subalgebra ⟨v j, hj⟩),
      fun y hy ↦ by
        let Y : H := ⟨y, hy⟩
        rw [show y = (Y : L) from rfl, lie_extend,
          (LieModule.mem_maxTrivSubmodule k H _ _).mp ω.property Y,
          AlternatingMap.zero_compLinearMap]⟩⟩
  map_add' _ _ := Subtype.ext (AlternatingMap.ext fun _ ↦ by simp)
  map_smul' _ _ := Subtype.ext (AlternatingMap.ext fun _ ↦ by simp)

/-- Relative cochains are exactly the invariant cochains on the complementary ideal. -/
def cochainEquiv (n : ℕ) :
    relativeCochains k M H n ≃ₗ[k] LieModule.maxTrivSubmodule k H (I [⋀^Fin n]→ₗ[k] M) where
  __ := restrict H I n
  invFun := extend H I p n
  left_inv ω := Subtype.ext <| AlternatingMap.ext fun v ↦ by
    change ω.val (fun j ↦ (p.proj (v j)).val) = ω.val v
    apply Submodule.conormalForms_apply_eq_of_sub_mem (W := H.toSubmodule)
      (Submodule.mem_conormalForms.mpr (mem_relativeCochains_iff.mp ω.property).1)
    intro j
    have hm := p.sub_proj_mem (v j)
    simpa only [neg_sub] using H.neg_mem hm
  right_inv ω := Subtype.ext <| AlternatingMap.ext fun v ↦ by
    change ω.val (fun j ↦ p.proj (v j).val) = ω.val v
    simp only [p.proj_ideal]

/-- Restricting a relative differential to the ideal gives the actual
Chevalley–Eilenberg differential of the restricted cochain. -/
theorem restrict_d (n : ℕ) (ω : relativeCochains k M H n) :
    (restrict H I (n + 1)
      ((relativeCochainComplex k M H).d n (n + 1) ω)).val =
      d k I M n (restrict H I n ω).val := by
  have hω : ((relativeCochainComplex k M H).d n (n + 1) ω).val = d k L M n ω.val := by
    rw [cochainSubcomplex_d_succ]
    exact coe_cochainSubcomplexD _ _ ω
  change (((relativeCochainComplex k M H).d n (n + 1) ω).val).compLinearMap
    I.incl.toLinearMap = d k I M n (ω.val.compLinearMap I.incl.toLinearMap)
  rw [hω]
  have h (m : ℕ) (η : L [⋀^Fin m]→ₗ[k] M) :
      cochainMap LinearMap.id I.incl m η = η.compLinearMap I.incl.toLinearMap :=
    AlternatingMap.ext fun v ↦ by simp only [cochainMap_apply, LinearMap.id_apply,
      AlternatingMap.compLinearMap_apply, LieHom.coe_toLinearMap]
  simpa only [h] using cochainMap_d LinearMap.id I.incl (fun _ _ ↦ rfl) n ω.val

include p in
/-- Invariant cochains of the complementary ideal form a subcomplex. -/
theorem d_mem_invariantIdeal (n : ℕ) {ω : I [⋀^Fin n]→ₗ[k] M}
    (hω : ω ∈ LieModule.maxTrivSubmodule k H (I [⋀^Fin n]→ₗ[k] M)) :
    d k I M n ω ∈ LieModule.maxTrivSubmodule k H (I [⋀^Fin (n + 1)]→ₗ[k] M) := by
  let α := (cochainEquiv H I p n).symm ⟨ω, hω⟩
  have hv : (restrict H I n α).val = ω :=
    congrArg Subtype.val ((cochainEquiv H I p n).apply_symm_apply ⟨ω, hω⟩)
  rw [← hv, ← restrict_d]
  exact (restrict H I (n + 1) ((relativeCochainComplex k M H).d n (n + 1) α)).property

/-- The actual Chevalley–Eilenberg subcomplex of invariant ideal cochains. -/
def invariantIdealComplex : CochainComplex (ModuleCat k) ℕ :=
  cochainSubcomplex
    (fun n ↦ (LieModule.maxTrivSubmodule k H (I [⋀^Fin n]→ₗ[k] M)).toSubmodule)
    (fun n _ hω ↦ d_mem_invariantIdeal H I p n hω)

/-- The invariant ideal and relative cochain complexes are isomorphic. -/
def relativeComplexIso : relativeCochainComplex k M H ≅ invariantIdealComplex (M := M) H I p :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (cochainEquiv (M := M) H I p n).toModuleIso)
    (by
      rintro n _ rfl
      refine ModuleCat.hom_ext (LinearMap.ext fun ω ↦ Subtype.ext ?_)
      change _ = (restrict H I (n + 1) ((relativeCochainComplex k M H).d n (n + 1) ω)).val
      erw [cochainSubcomplex_d_succ]
      exact (coe_cochainSubcomplexD
        (fun n ↦ (LieModule.maxTrivSubmodule k H (I [⋀^Fin n]→ₗ[k] M)).toSubmodule)
        (fun n _ hω ↦ d_mem_invariantIdeal H I p n hω) (restrict H I n ω)).trans
        (restrict_d H I n ω).symm)

section Split

variable {S : Type*} [LieRing S] [LieAlgebra k S]

/-- A section of a Lie quotient supplies the projection along its image. -/
def Projection.ofSplit (r : L →ₗ⁅k⁆ S) (s : S →ₗ⁅k⁆ L) (hs : r.comp s = LieHom.id) :
    Projection s.range r.ker := by
  have h (y : S) : r (s y) = y := DFunLike.congr_fun hs y
  let q : L →ₗ[k] r.ker :=
    (LinearMap.id - s.toLinearMap.comp r.toLinearMap).codRestrict r.ker
      (fun x ↦ LieHom.mem_ker.mpr (by
        change r (x - s (r x)) = 0
        rw [map_sub, h, sub_self]))
  refine ⟨⟨q, ?_⟩, ?_, ?_, ?_⟩
  · intro y x
    rcases y with ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := (s.mem_range y).mp hy
    apply Subtype.ext
    change ⁅s a, x⁆ - s (r ⁅s a, x⁆) = ⁅s a, x - s (r x)⁆
    rw [lie_sub, r.map_lie, h, s.map_lie]
  · intro x
    apply Subtype.ext
    change x.val - s (r x.val) = x.val
    rw [LieHom.mem_ker.mp x.property, _root_.map_zero, sub_zero]
  · rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := (s.mem_range y).mp hy
    apply Subtype.ext
    change s a - s (r (s a)) = 0
    rw [h, sub_self]
  · intro x
    change x - (x - s (r x)) ∈ s.range
    rw [sub_sub_cancel]
    exact LieHom.mem_range_self s (r x)

end Split

end ExoticS4.ArcGroup.Reduction.SplitRelative
