/-
Passage from the fixed rotation weights to a rational cochain complex.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.RotationWeights
public import ExoticS4.Lib.ArcGroup.Reduction.KernelCochains
public import ExoticS4.Lib.ArcGroup.Unipotent.Weights
public import Mathlib.Algebra.Exact.Basic

/-!
# Cohomology of a direct sum of weights

For X Lemma 7.9 (lines 4898–4909), an endomorphism of the cochain complex gives
weight subcomplexes. When their terms span the complex, positive cohomology
vanishes as soon as it vanishes in each weight. In the characteristic-zero
comparison, Step C supplies that vanishing on the relative Lie side.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped DirectSum

namespace ExoticS4.ArcGroup.Reduction

variable {k : Type} [Field k]
variable {C : CochainComplex (ModuleCat k) ℕ} (T : C ⟶ C)

theorem d_mem_rotationWeight (w n : ℕ) {x : C.X n}
    (hx : x ∈ rotationWeight (T.f n).hom w) :
    C.d n (n + 1) x ∈ rotationWeight (T.f (n + 1)).hom w := by
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  change T.f (n + 1) (C.d n (n + 1) x) = _
  rw [← ModuleCat.comp_apply, ← T.comm, ModuleCat.comp_apply]
  exact (congrArg (C.d n (n + 1)) hx).trans (map_smul _ _ _)

/-- The restriction of the differential to a single rotation weight. -/
def rotationWeightD (w n : ℕ) :
    rotationWeight (T.f n).hom w →ₗ[k] rotationWeight (T.f (n + 1)).hom w :=
  (C.d n (n + 1)).hom.restrict (fun _ hx => d_mem_rotationWeight T w n hx)

/-- The subcomplex of cochains of weight w. -/
def rotationWeightComplex (w : ℕ) : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of k (rotationWeight (T.f n).hom w))
    (fun n => ModuleCat.ofHom (rotationWeightD T w n)) fun n => by
      apply ModuleCat.hom_ext
      ext x
      change C.d (n + 1) (n + 2) (C.d n (n + 1) x.val) = 0
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
        (C.d_comp_d n (n + 1) (n + 2))) x.val

@[simp]
theorem rotationWeightComplex_d (w n : ℕ) :
    (rotationWeightComplex T w).d n (n + 1) = ModuleCat.ofHom (rotationWeightD T w n) :=
  CochainComplex.of_d (fun j => ModuleCat.of k (rotationWeight (T.f j).hom w))
    (fun j => ModuleCat.ofHom (rotationWeightD T w j)) n

/-- Inclusion of one rotation weight into the whole complex. -/
def rotationWeightInclusion (w : ℕ) : rotationWeightComplex T w ⟶ C :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (rotationWeight (T.f n).hom w).subtype)
    fun n => by
      rw [rotationWeightComplex_d]
      rfl

@[simp]
theorem rotationWeightInclusion_f_apply (w n : ℕ) (x : (rotationWeightComplex T w).X n) :
    (rotationWeightInclusion T w).f n x = x.val := rfl

variable [CharZero k]

set_option backward.isDefEq.respectTransparency false in
/-- A rational cochain complex with a spanning family of rotation weights has
zero cohomology in a positive degree whenever each of its weight pieces does. -/
theorem isZero_homology_of_rotationWeights
    (hspan : ∀ n, ⨆ w, rotationWeight (T.f n).hom w = ⊤) (n : ℕ)
    (hexact : ∀ w, Limits.IsZero ((rotationWeightComplex T w).homology (n + 1))) :
    Limits.IsZero (C.homology (n + 1)) := by
  let V (n w : ℕ) := rotationWeight (T.f n).hom w
  let (n : ℕ) : DirectSum.Decomposition (V n) :=
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (rotationWeights_independent (T.f n).hom) (hspan n)).chooseDecomposition
  let e (n : ℕ) := DirectSum.decomposeLinearEquiv (V n)
  let δ (n : ℕ) : (⨁ w, V n w) →ₗ[k] ⨁ w, V (n + 1) w :=
    DirectSum.lmap (fun w => rotationWeightD T w n)
  have hd (n : ℕ) :
      (e (n + 1)).toLinearMap ∘ₗ (C.d n (n + 1)).hom = δ n ∘ₗ (e n).toLinearMap := by
    apply DirectSum.decompose_lhom_ext (V n)
    intro w
    apply LinearMap.ext
    intro x
    change e (n + 1) ((rotationWeightD T w n x).val) = δ n (e n x.val)
    simp only [e, δ, DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lmap_lof]
    rfl
  have hw (w : ℕ) : Function.Exact (rotationWeightD T w n) (rotationWeightD T w (n + 1)) := by
    have he := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (hexact w)
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at he
    intro x
    constructor
    · intro hx
      have hx' : (rotationWeightComplex T w).d (n + 1) (n + 2) x = 0 := by
        rw [rotationWeightComplex_d]
        exact hx
      obtain ⟨y, hy⟩ := he x hx'
      change (rotationWeightComplex T w).d n (n + 1) y = x at hy
      rw [rotationWeightComplex_d] at hy
      exact ⟨y, hy⟩
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      change C.d (n + 1) (n + 2) (C.d n (n + 1) y.val) = 0
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
        (C.d_comp_d n (n + 1) (n + 2))) y.val
  have hδ : Function.Exact (δ n) (δ (n + 1)) :=
    LinearMap.exact_iff.mpr (by simp_rw [δ, DirectSum.ker_lmap, DirectSum.range_lmap,
      fun w => LinearMap.exact_iff.mp (hw w)])
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hx' : δ (n + 1) (e (n + 1) x) = 0 := by
    change (δ (n + 1) ∘ₗ (e (n + 1)).toLinearMap) x = 0
    rw [← hd, LinearMap.comp_apply]
    exact (congrArg (e (n + 2)) hx).trans (map_zero _)
  obtain ⟨y, hy⟩ := (hδ _).mp hx'
  refine ⟨(e n).symm y, (e (n + 1)).injective ?_⟩
  change ((e (n + 1)).toLinearMap ∘ₗ (C.d n (n + 1)).hom) ((e n).symm y) = e (n + 1) x
  rw [hd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  exact hy

end ExoticS4.ArcGroup.Reduction
