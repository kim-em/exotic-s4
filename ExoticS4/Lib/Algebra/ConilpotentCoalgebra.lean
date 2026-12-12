/-
Coradical filtration, primitive detection, Heyneman–Radford injectivity, and
the `Hom(Spec H, 𝔾_a) ≃ Prim(H)` correspondence for conilpotent bialgebras.
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.Flat.Basic

/-!
# Conilpotent bialgebras, primitives, and Heyneman–Radford injectivity

This pure-Mathlib module develops the algebraic core behind Paper X §7.5 (l. 4810–4826) and
`blueprint/notes-B-sec6-7.md` §C.6(d): a pro-unipotent affine group scheme with
`Hom(K, 𝔾_a) = 0` is trivial, expressed dual-algebraically as the triviality of a
connected-filtered / conilpotent bialgebra with no nonzero primitives.

## Main definitions and results

1. **Primitives and reduced comultiplication** (`kerCounit`, `primitives`, `reducedComul`):
   * `primitives k C` is the submodule `{x : C | Δ(x) = x ⊗ 1 + 1 ⊗ x}` (realized via Mathlib's
     `Coalgebra.skewPrimitive k 1 1`), contained in `kerCounit k C`, excluding `1` over nontrivial
     rings (`one_not_mem_primitives`), and closed under commutator (`primitives_lie_closed`).
   * `reducedComul k C x = Δ(x) - x ⊗ 1 - 1 ⊗ x + ε(x) • (1 ⊗ 1)` vanishes on `1`, agrees with
     `Δ(x) - x ⊗ 1 - 1 ⊗ x` on `kerCounit k C`, satisfies
     `LinearMap.ker (reducedComul k C) ⊓ kerCounit k C = primitives k C`, lands in
     `submoduleTensor (kerCounit k C) (kerCounit k C)`, is coassociative (`reducedComul_coassoc`),
     and is natural for all `BialgHom k C D`.
2. **Connected filtrations, coradical filtration, and iterated reduced comultiplication**:
   * `ConnectedFiltration k C` packages an ascending exhaustive filtration with
     `fil 0 = LinearMap.range (Algebra.linearMap k C)` such that `reducedComul` maps `fil (n + 1)`
     into `(fil n ⊓ kerCounit) ⊗ (fil n ⊓ kerCounit)`.
   * `coradFil k C` defines the canonical coradical filtration inductively, satisfying
     `coradFil k C 1 ⊓ kerCounit k C = primitives k C`; `IsConilpotent k C` (`⨆ n, coradFil = ⊤`)
     holds if and only if `Nonempty (ConnectedFiltration k C)`.
   * `iterReducedComul k C n` defines the iterated reduced comultiplication; over a field `k`,
     `IsConilpotent k C ↔ ⨆ n, LinearMap.ker (iterReducedComul k C n) = ⊤`.
3. **Minimal-degree primitive detection and triviality** (`blueprint/notes-B-sec6-7.md` §C.6(d)):
   * `exists_dual_reducedComul_ne_zero_mem_fil`: over a field `k`, contracting `reducedComul x`
     with a dual functional strictly drops filtration degree.
   * `exists_nonzero_primitive_of_kerCounit_ne_bot`: any nontrivial connected-filtered bialgebra
     has a nonzero primitive.
   * `bialgEquivOfPrimitivesEqBot` and `algEquivOfPrimitivesEqBot`: if `primitives k C = ⊥`, then
     `C ≃ₐc[k] k` and `C ≃ₐ[k] k`.
4. **Heyneman–Radford injectivity** (`injective_of_injective_on_primitives`):
   * Over a field `k`, a `BialgHom k C D` from a connected-filtered / conilpotent bialgebra `C`
     is injective whenever its restriction to `primitives k C` is injective.
5. **Additive group scheme `𝔾_a = Spec k[X]`**:
   * The canonical additive `Bialgebra k k[X]` (`Δ(X) = X ⊗ 1 + 1 ⊗ X`, `ε(X) = 0`),
     the natural equivalence `bialgHomPolynomialEquivPrimitives : (k[X] →ₐc[k] C) ≃ primitives k C`,
     and the Paper X §7.5 corollary (`algEquivOfTrivialAdditiveMaps`,
     `bialgEquivOfTrivialAdditiveMaps`).
-/

@[expose] public noncomputable section

namespace ExoticS4.ConilpotentCoalgebra

open TensorProduct Coalgebra Bialgebra
open scoped Polynomial

/-! ### Section 1: Augmentation ideal, primitives, and reduced comultiplication -/

section BasicBialgebra

variable (k C : Type*) [CommSemiring k] [Semiring C] [Bialgebra k C]

/-- The augmentation ideal (kernel of the counit) of a `k`-bialgebra `C`. -/
abbrev kerCounit : Submodule k C :=
  LinearMap.ker (Coalgebra.counit (R := k) (A := C))

/-- The submodule of primitive elements of a `k`-bialgebra `C`:
`{x : C | ε(x) = 0 ∧ Δ(x) = 1 ⊗ₜ x + x ⊗ₜ 1}`. -/
abbrev primitives : Submodule k C :=
  Coalgebra.skewPrimitive k (1 : C) (1 : C)

variable {k C}

theorem mem_kerCounit_iff {x : C} :
    x ∈ kerCounit k C ↔ Coalgebra.counit (R := k) x = 0 :=
  Iff.rfl

theorem kerCounit_eq_ker_counitAlgHom :
    kerCounit k C = LinearMap.ker (Bialgebra.counitAlgHom k C).toLinearMap :=
  rfl

theorem range_algebraMap_eq_span_one :
    LinearMap.range (Algebra.linearMap k C) = Submodule.span k {(1 : C)} := by
  ext x
  simp only [LinearMap.mem_range, Algebra.linearMap_apply, Submodule.mem_span_singleton,
    Algebra.algebraMap_eq_smul_one]

theorem range_algebraMap_inf_kerCounit_eq_bot :
    LinearMap.range (Algebra.linearMap k C) ⊓ kerCounit k C = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨⟨r, rfl⟩, hx⟩
  have hε : Coalgebra.counit (R := k) (Algebra.linearMap k C r) = 0 := hx
  rw [Algebra.linearMap_apply, Bialgebra.counit_algebraMap] at hε
  simp [hε]

theorem mem_primitives_iff_isPrimitiveElem {x : C} :
    x ∈ primitives k C ↔ Bialgebra.IsPrimitiveElem k x :=
  Iff.rfl

theorem counit_eq_zero_of_mem_primitives {x : C} (hx : x ∈ primitives k C) :
    Coalgebra.counit (R := k) x = 0 :=
  hx.counit_eq_zero

theorem primitives_le_kerCounit :
    primitives k C ≤ kerCounit k C :=
  fun _ hx => counit_eq_zero_of_mem_primitives hx

theorem one_not_mem_primitives [Nontrivial k] :
    (1 : C) ∉ primitives k C :=
  fun h => Bialgebra.IsPrimitiveElem.ne_one h rfl

end BasicBialgebra

section SubmoduleTensor

variable {k V W : Type*} [CommSemiring k]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- The image of `M ⊗[k] N` inside `V ⊗[k] W` under `TensorProduct.map M.subtype N.subtype`. -/
def submoduleTensor (M : Submodule k V) (N : Submodule k W) : Submodule k (V ⊗[k] W) :=
  LinearMap.range (TensorProduct.map M.subtype N.subtype)

theorem tmul_mem_submoduleTensor {M : Submodule k V} {N : Submodule k W}
    {v : V} {w : W} (hv : v ∈ M) (hw : w ∈ N) :
    v ⊗ₜ[k] w ∈ submoduleTensor M N :=
  ⟨⟨v, hv⟩ ⊗ₜ[k] ⟨w, hw⟩, rfl⟩

theorem submoduleTensor_mono {M₁ M₂ : Submodule k V} {N₁ N₂ : Submodule k W}
    (hM : M₁ ≤ M₂) (hN : N₁ ≤ N₂) :
    submoduleTensor M₁ N₁ ≤ submoduleTensor M₂ N₂ := by
  rintro _ ⟨t, rfl⟩
  refine ⟨TensorProduct.map (Submodule.inclusion hM) (Submodule.inclusion hN) t, ?_⟩
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  rfl

@[simp]
theorem submoduleTensor_bot_left (N : Submodule k W) :
    submoduleTensor (⊥ : Submodule k V) N = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨t, rfl⟩
  induction t with
  | tmul x y =>
    have hx : x.val = 0 := x.property
    simp [hx]
  | add x y hx hy =>
    simp only [map_add]
    exact Submodule.add_mem _ hx hy

@[simp]
theorem submoduleTensor_bot_right (M : Submodule k V) :
    submoduleTensor M (⊥ : Submodule k W) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨t, rfl⟩
  induction t with
  | tmul x y =>
    have hy : y.val = 0 := y.property
    simp [hy]
  | add x y hx hy =>
    simp only [map_add]
    exact Submodule.add_mem _ hx hy

theorem submoduleTensor_eq_span (M : Submodule k V) (N : Submodule k W) :
    submoduleTensor M N = Submodule.span k {z | ∃ v ∈ M, ∃ w ∈ N, z = v ⊗ₜ[k] w} := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    induction t with
    | tmul x y =>
      exact Submodule.subset_span ⟨x.val, x.property, y.val, y.property, rfl⟩
    | add x y hx hy =>
      simp only [map_add]
      exact Submodule.add_mem _ hx hy
  · rw [Submodule.span_le]
    rintro z ⟨v, hv, w, hw, rfl⟩
    exact tmul_mem_submoduleTensor hv hw

end SubmoduleTensor

section ReducedComul

variable {k C D : Type*} [CommRing k] [Ring C] [Bialgebra k C] [Ring D] [Bialgebra k D]

/-- Characterization of primitives in a ring bialgebra: `Δ(x) = x ⊗ 1 + 1 ⊗ x`. -/
theorem mem_primitives_iff {x : C} :
    x ∈ primitives k C ↔ Coalgebra.comul (R := k) x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x := by
  rw [mem_primitives_iff_isPrimitiveElem, Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul,
    add_comm]

/-- Primitive elements are closed under the commutator bracket `[x, y] = x * y - y * x`. -/
theorem primitives_lie_closed {x y : C} (hx : x ∈ primitives k C) (hy : y ∈ primitives k C) :
    x * y - y * x ∈ primitives k C :=
  Bialgebra.IsPrimitiveElem.commutator hx hy

variable (k C)

/-- The canonical projection `x ↦ x - ε(x) • 1` from `C` onto the augmentation ideal
`kerCounit k C`. -/
def augProj : C →ₗ[k] kerCounit k C where
  toFun x := ⟨x - Coalgebra.counit (R := k) x • 1, by simp⟩
  map_add' x y := by
    ext
    simp [add_smul]
    abel
  map_smul' r x := by
    ext
    simp [smul_sub, mul_smul]

/-- The augmentation projection `x ↦ x - ε(x) • 1` viewed as an endomorphism of `C`. -/
def augProjEnd : C →ₗ[k] C :=
  (kerCounit k C).subtype.comp (augProj k C)

/-- The reduced comultiplication `Δ̄(x) = Δ(x) - x ⊗ 1 - 1 ⊗ x + ε(x) • (1 ⊗ 1)` on `C`.
On `kerCounit k C` this equals `Δ(x) - x ⊗ 1 - 1 ⊗ x`; extending by `+ ε(x) • (1 ⊗ 1)`
ensures `Δ̄(1) = 0`, `Δ̄(C) ⊆ kerCounit ⊗ kerCounit`, and global coassociativity. -/
def reducedComul : C →ₗ[k] C ⊗[k] C :=
  Coalgebra.comul - (TensorProduct.mk k C C).flip 1 - TensorProduct.mk k C C 1 +
    (Coalgebra.counit (R := k)).smulRight (1 ⊗ₜ[k] 1)

variable {k C}

@[simp]
theorem augProjEnd_apply (x : C) :
    augProjEnd k C x = x - Coalgebra.counit (R := k) x • 1 :=
  rfl

theorem augProjEnd_one : augProjEnd k C 1 = 0 := by
  simp

theorem augProjEnd_algebraMap (r : k) : augProjEnd k C (algebraMap k C r) = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]

theorem augProjEnd_eq_self_of_mem_kerCounit {x : C} (hx : x ∈ kerCounit k C) :
    augProjEnd k C x = x := by
  simp [mem_kerCounit_iff.mp hx]

@[simp]
theorem counit_comp_augProjEnd :
    (Coalgebra.counit (R := k) (A := C)).comp (augProjEnd k C) = 0 := by
  ext x
  simp

@[simp]
theorem augProjEnd_comp_augProjEnd :
    (augProjEnd k C).comp (augProjEnd k C) = augProjEnd k C := by
  ext x
  simp

theorem ker_augProjEnd :
    LinearMap.ker (augProjEnd k C) = LinearMap.range (Algebra.linearMap k C) := by
  ext x
  simp only [LinearMap.mem_ker, augProjEnd_apply, sub_eq_zero, LinearMap.mem_range,
    Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  refine ⟨fun h => ⟨Coalgebra.counit (R := k) x, h.symm⟩, ?_⟩
  rintro ⟨r, rfl⟩
  simp

theorem reducedComul_apply (x : C) :
    reducedComul k C x =
      Coalgebra.comul (R := k) x - x ⊗ₜ[k] 1 - 1 ⊗ₜ[k] x +
        Coalgebra.counit (R := k) x • (1 ⊗ₜ[k] 1) :=
  rfl

theorem reducedComul_apply_of_counit_eq_zero {x : C}
    (hx : Coalgebra.counit (R := k) x = 0) :
    reducedComul k C x = Coalgebra.comul (R := k) x - x ⊗ₜ[k] 1 - 1 ⊗ₜ[k] x := by
  simp [reducedComul_apply, hx]

@[simp]
theorem reducedComul_one : reducedComul k C 1 = 0 := by
  simp [reducedComul_apply, Algebra.TensorProduct.one_def]

@[simp]
theorem reducedComul_algebraMap (r : k) :
    reducedComul k C (algebraMap k C r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, reducedComul_one, smul_zero]

@[simp]
theorem reducedComul_comp_augProjEnd :
    (reducedComul k C).comp (augProjEnd k C) = reducedComul k C := by
  ext x
  simp [map_sub, map_smul]

/-- Key structural identity: `reducedComul = (augProjEnd ⊗ augProjEnd) ∘ comul`. -/
theorem reducedComul_eq_map_augProjEnd_comp_comul :
    reducedComul k C =
      (TensorProduct.map (augProjEnd k C) (augProjEnd k C)).comp Coalgebra.comul := by
  let uε : C →ₗ[k] C := (Coalgebra.counit (R := k) (A := C)).smulRight (1 : C)
  have hp : augProjEnd k C = LinearMap.id - uε := by
    ext x
    simp [uε]
  have h1 : (TensorProduct.map LinearMap.id uε).comp Coalgebra.comul =
      (TensorProduct.mk k C C).flip 1 := by
    ext x
    have hcomp :
        (TensorProduct.map LinearMap.id (Algebra.linearMap k C)).comp
          (LinearMap.lTensor C (Coalgebra.counit (R := k) (A := C))) =
        TensorProduct.map LinearMap.id uε := by
      ext a b
      simp [uε, Algebra.algebraMap_eq_smul_one]
    have h := congr_arg (TensorProduct.map LinearMap.id (Algebra.linearMap k C))
      (Coalgebra.lTensor_counit_comul (R := k) x)
    have happly := LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) x)
    rw [LinearMap.comp_apply] at happly
    rw [LinearMap.comp_apply, ← happly, h]
    simp
  have h2 : (TensorProduct.map uε LinearMap.id).comp Coalgebra.comul =
      TensorProduct.mk k C C 1 := by
    ext x
    have hcomp :
        (TensorProduct.map (Algebra.linearMap k C) LinearMap.id).comp
          (LinearMap.rTensor C (Coalgebra.counit (R := k) (A := C))) =
        TensorProduct.map uε LinearMap.id := by
      ext a b
      simp [uε, Algebra.algebraMap_eq_smul_one]
    have h := congr_arg (TensorProduct.map (Algebra.linearMap k C) LinearMap.id)
      (Coalgebra.rTensor_counit_comul (R := k) x)
    have happly := LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) x)
    rw [LinearMap.comp_apply] at happly
    rw [LinearMap.comp_apply, ← happly, h]
    simp
  have h3 : (TensorProduct.map uε uε).comp Coalgebra.comul =
      (Coalgebra.counit (R := k) (A := C)).smulRight (1 ⊗ₜ[k] 1) := by
    have hfac : TensorProduct.map uε uε =
        (TensorProduct.map uε LinearMap.id).comp (TensorProduct.map LinearMap.id uε) := by
      rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
    rw [hfac, LinearMap.comp_assoc, h1]
    ext x
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.smulRight_apply, uε]
    rw [TensorProduct.smul_tmul']
  rw [hp]
  have hexpand :
      TensorProduct.map (LinearMap.id - uε) (LinearMap.id - uε) =
      LinearMap.id - TensorProduct.map LinearMap.id uε -
        TensorProduct.map uε LinearMap.id + TensorProduct.map uε uε := by
    apply TensorProduct.ext'
    intro a b
    simp only [TensorProduct.map_tmul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.id_apply, sub_tmul, tmul_sub]
    abel
  rw [hexpand]
  ext x
  have e1 := LinearMap.congr_fun h1 x
  have e2 := LinearMap.congr_fun h2 x
  have e3 := LinearMap.congr_fun h3 x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.smulRight_apply, TensorProduct.mk_apply,
    LinearMap.flip_apply] at e1 e2 e3 ⊢
  rw [e1, e2, e3, reducedComul_apply]

theorem mem_primitives_iff_reducedComul_eq_zero {x : C} :
    x ∈ primitives k C ↔
      reducedComul k C x = 0 ∧ Coalgebra.counit (R := k) x = 0 := by
  constructor
  · intro hx
    have hε : Coalgebra.counit (R := k) x = 0 := counit_eq_zero_of_mem_primitives hx
    refine ⟨?_, hε⟩
    rw [reducedComul_apply_of_counit_eq_zero hε, mem_primitives_iff.mp hx]
    abel
  · rintro ⟨hΔ, hε⟩
    rw [reducedComul_apply_of_counit_eq_zero hε] at hΔ
    rw [mem_primitives_iff]
    have hsub : Coalgebra.comul (R := k) x - (x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x) = 0 := by
      rw [sub_add_eq_sub_sub]
      exact hΔ
    exact sub_eq_zero.mp hsub

theorem ker_reducedComul_inf_kerCounit_eq_primitives :
    LinearMap.ker (reducedComul k C) ⊓ kerCounit k C = primitives k C := by
  ext x
  exact mem_primitives_iff_reducedComul_eq_zero.symm

/-- For every `x : C`, `reducedComul k C x` lies in `(kerCounit k C) ⊗ (kerCounit k C)`. -/
theorem reducedComul_mem_ker_tensor_ker (x : C) :
    reducedComul k C x ∈ submoduleTensor (kerCounit k C) (kerCounit k C) := by
  rw [reducedComul_eq_map_augProjEnd_comp_comul]
  refine ⟨TensorProduct.map (augProj k C) (augProj k C) (Coalgebra.comul (R := k) x), ?_⟩
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  rfl

/-- Coassociativity of the reduced comultiplication `reducedComul` on all of `C`
(and hence on `kerCounit k C`). -/
theorem reducedComul_coassoc :
    (TensorProduct.assoc k C C C).toLinearMap.comp
        (((reducedComul k C).rTensor C).comp (reducedComul k C)) =
      ((reducedComul k C).lTensor C).comp (reducedComul k C) := by
  have hlhs :
      ((reducedComul k C).rTensor C).comp (reducedComul k C) =
        (TensorProduct.map
          (TensorProduct.map (augProjEnd k C) (augProjEnd k C))
          (augProjEnd k C)).comp
          (((Coalgebra.comul (R := k) (A := C)).rTensor C).comp Coalgebra.comul) := by
    calc
      ((reducedComul k C).rTensor C).comp (reducedComul k C)
          = ((reducedComul k C).rTensor C).comp
              ((TensorProduct.map (augProjEnd k C) (augProjEnd k C)).comp
                Coalgebra.comul) := by
            rw [← reducedComul_eq_map_augProjEnd_comp_comul]
      _ = (TensorProduct.map ((reducedComul k C).comp (augProjEnd k C))
              (augProjEnd k C)).comp Coalgebra.comul := by
            rw [← LinearMap.comp_assoc, LinearMap.rTensor_def, ← TensorProduct.map_comp,
              LinearMap.id_comp]
      _ = (TensorProduct.map (reducedComul k C) (augProjEnd k C)).comp Coalgebra.comul := by
            rw [reducedComul_comp_augProjEnd]
      _ = (TensorProduct.map
            ((TensorProduct.map (augProjEnd k C) (augProjEnd k C)).comp Coalgebra.comul)
            ((augProjEnd k C).comp LinearMap.id)).comp Coalgebra.comul := by
            rw [← reducedComul_eq_map_augProjEnd_comp_comul, LinearMap.comp_id]
      _ = (TensorProduct.map
            (TensorProduct.map (augProjEnd k C) (augProjEnd k C))
            (augProjEnd k C)).comp
            (((Coalgebra.comul (R := k) (A := C)).rTensor C).comp Coalgebra.comul) := by
            rw [TensorProduct.map_comp, LinearMap.comp_assoc, LinearMap.rTensor_def]
  have hrhs :
      ((reducedComul k C).lTensor C).comp (reducedComul k C) =
        (TensorProduct.map
          (augProjEnd k C)
          (TensorProduct.map (augProjEnd k C) (augProjEnd k C))).comp
          (((Coalgebra.comul (R := k) (A := C)).lTensor C).comp Coalgebra.comul) := by
    calc
      ((reducedComul k C).lTensor C).comp (reducedComul k C)
          = ((reducedComul k C).lTensor C).comp
              ((TensorProduct.map (augProjEnd k C) (augProjEnd k C)).comp
                Coalgebra.comul) := by
            rw [← reducedComul_eq_map_augProjEnd_comp_comul]
      _ = (TensorProduct.map (augProjEnd k C)
              ((reducedComul k C).comp (augProjEnd k C))).comp Coalgebra.comul := by
            rw [← LinearMap.comp_assoc, LinearMap.lTensor_def, ← TensorProduct.map_comp,
              LinearMap.id_comp]
      _ = (TensorProduct.map (augProjEnd k C) (reducedComul k C)).comp Coalgebra.comul := by
            rw [reducedComul_comp_augProjEnd]
      _ = (TensorProduct.map
            ((augProjEnd k C).comp LinearMap.id)
            ((TensorProduct.map (augProjEnd k C) (augProjEnd k C)).comp Coalgebra.comul)).comp
            Coalgebra.comul := by
            rw [← reducedComul_eq_map_augProjEnd_comp_comul, LinearMap.comp_id]
      _ = (TensorProduct.map
            (augProjEnd k C)
            (TensorProduct.map (augProjEnd k C) (augProjEnd k C))).comp
            (((Coalgebra.comul (R := k) (A := C)).lTensor C).comp Coalgebra.comul) := by
            rw [TensorProduct.map_comp, LinearMap.comp_assoc, LinearMap.lTensor_def]
  have hassoc_nat :
      (TensorProduct.assoc k C C C).toLinearMap.comp
        (TensorProduct.map
          (TensorProduct.map (augProjEnd k C) (augProjEnd k C))
          (augProjEnd k C)) =
      (TensorProduct.map
        (augProjEnd k C)
        (TensorProduct.map (augProjEnd k C) (augProjEnd k C))).comp
        (TensorProduct.assoc k C C C).toLinearMap := by
    ext a b c
    rfl
  rw [hlhs, hrhs, ← LinearMap.comp_assoc, hassoc_nat, LinearMap.comp_assoc]
  exact congr_arg _ Coalgebra.coassoc

theorem reducedComul_coassoc_apply (x : C) :
    TensorProduct.assoc k C C C
        ((reducedComul k C).rTensor C (reducedComul k C x)) =
      (reducedComul k C).lTensor C (reducedComul k C x) :=
  LinearMap.congr_fun reducedComul_coassoc x

/-- A bialgebra homomorphism maps primitive elements to primitive elements. -/
theorem maps_primitives (f : C →ₐc[k] D) {x : C} (hx : x ∈ primitives k C) :
    f x ∈ primitives k D := by
  simpa [map_one] using hx.map f

/-- A bialgebra homomorphism maps the augmentation ideal into the augmentation ideal. -/
theorem maps_kerCounit (f : C →ₐc[k] D) {x : C} (hx : x ∈ kerCounit k C) :
    f x ∈ kerCounit k D := by
  rw [mem_kerCounit_iff, CoalgHomClass.counit_comp_apply, mem_kerCounit_iff.mp hx]

/-- Naturality of `reducedComul` with respect to any bialgebra homomorphism. -/
theorem map_reducedComul (f : C →ₐc[k] D) (x : C) :
    TensorProduct.map f.toLinearMap f.toLinearMap (reducedComul k C x) =
      reducedComul k D (f x) := by
  have hcomul : TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := k) x) =
      Coalgebra.comul (R := k) (f x) := by
    exact CoalgHomClass.map_comp_comul_apply f x
  have h1 : f.toLinearMap 1 = 1 := map_one f
  have hfx : f.toLinearMap x = f x := rfl
  simp only [reducedComul_apply, map_add, map_sub, map_smul, TensorProduct.map_tmul,
    CoalgHomClass.counit_comp_apply, hcomul, h1, hfx]

theorem map_comp_reducedComul (f : C →ₐc[k] D) :
    (TensorProduct.map f.toLinearMap f.toLinearMap).comp (reducedComul k C) =
      (reducedComul k D).comp f.toLinearMap := by
  ext x
  exact map_reducedComul f x

end ReducedComul

/-! ### Section 2: Dual contraction and tensor-product linear algebra over a field -/

section DualContraction

variable {k V W : Type*} [CommRing k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Contract the right factor of `V ⊗[k] W` with a linear functional `φ : Module.Dual k W`. -/
def dualContractRight (φ : Module.Dual k W) : V ⊗[k] W →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap.comp (φ.lTensor V)

/-- Contract the left factor of `V ⊗[k] W` with a linear functional `φ : Module.Dual k V`. -/
def dualContractLeft (φ : Module.Dual k V) : V ⊗[k] W →ₗ[k] W :=
  (TensorProduct.lid k W).toLinearMap.comp (φ.rTensor W)

@[simp]
theorem dualContractRight_tmul (φ : Module.Dual k W) (v : V) (w : W) :
    dualContractRight φ (v ⊗ₜ[k] w) = φ w • v := by
  simp [dualContractRight]

@[simp]
theorem dualContractLeft_tmul (φ : Module.Dual k V) (v : V) (w : W) :
    dualContractLeft φ (v ⊗ₜ[k] w) = φ v • w := by
  simp [dualContractLeft]

theorem dualContractRight_mem_of_mem_submoduleTensor {M : Submodule k V} {N : Submodule k W}
    (φ : Module.Dual k W) {z : V ⊗[k] W} (hz : z ∈ submoduleTensor M N) :
    dualContractRight φ z ∈ M := by
  rcases hz with ⟨t, rfl⟩
  induction t with
  | tmul m n =>
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype, dualContractRight_tmul]
    exact M.smul_mem (φ n.val) m.property
  | add x y hx hy =>
    simp only [map_add]
    exact M.add_mem hx hy

theorem dualContractLeft_mem_of_mem_submoduleTensor {M : Submodule k V} {N : Submodule k W}
    (φ : Module.Dual k V) {z : V ⊗[k] W} (hz : z ∈ submoduleTensor M N) :
    dualContractLeft φ z ∈ N := by
  rcases hz with ⟨t, rfl⟩
  induction t with
  | tmul m n =>
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype, dualContractLeft_tmul]
    exact N.smul_mem (φ m.val) n.property
  | add x y hx hy =>
    simp only [map_add]
    exact N.add_mem hx hy

end DualContraction

section FieldTensorLinearAlgebra

variable {k V₁ V₂ W₁ W₂ : Type*} [Field k]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]

/-- Over a field, the tensor product of two injective linear maps is injective. -/
theorem tensorProduct_map_injective {f : V₁ →ₗ[k] V₂} {g : W₁ →ₗ[k] W₂}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  have : Module.Free k V₂ := Module.Free.of_divisionRing k V₂
  have : Module.Free k W₁ := Module.Free.of_divisionRing k W₁
  have hfac : TensorProduct.map f g = (g.lTensor V₂).comp (f.rTensor W₁) := by
    rw [LinearMap.lTensor_def, LinearMap.rTensor_def, ← TensorProduct.map_comp,
      LinearMap.id_comp, LinearMap.comp_id]
  rw [hfac]
  exact (Module.Flat.lTensor_preserves_injective_linearMap g hg).comp
    (Module.Flat.rTensor_preserves_injective_linearMap f hf)

/-- Over a field, any nonzero tensor `z : V₁ ⊗[k] W₁` has a nonzero contraction with some
linear functional on the right factor. -/
theorem exists_dualContractRight_ne_zero {z : V₁ ⊗[k] W₁} (hz : z ≠ 0) :
    ∃ φ : Module.Dual k W₁, dualContractRight φ z ≠ 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k W₁
  let e := (LinearEquiv.lTensor V₁ b.repr).trans (TensorProduct.finsuppRight k k V₁ k _)
  have hez : e z ≠ 0 := fun h => hz (e.injective (by simpa using h))
  have hex : ∃ i, e z i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hez (Finsupp.ext hall)
  rcases hex with ⟨i, hi⟩
  refine ⟨b.coord i, ?_⟩
  intro hzero
  apply hi
  have heval : e z i = (b.coord i).lTensor V₁ z := by
    change TensorProduct.finsuppRight k k V₁ k _ (LinearEquiv.lTensor V₁ b.repr z) i = _
    rw [TensorProduct.finsuppRight_apply]
    have hcomp :
        (Finsupp.lapply (R := k) i).lTensor V₁ ∘ₗ (b.repr.toLinearMap).lTensor V₁ =
        (b.coord i).lTensor V₁ := by
      rw [← LinearMap.lTensor_comp]
      rfl
    exact LinearMap.congr_fun hcomp z
  rw [heval]
  exact (TensorProduct.rid k V₁).injective (by simpa [dualContractRight] using hzero)

/-- Over a field, any nonzero tensor `z : V₁ ⊗[k] W₁` has a nonzero contraction with some
linear functional on the left factor. -/
theorem exists_dualContractLeft_ne_zero {z : V₁ ⊗[k] W₁} (hz : z ≠ 0) :
    ∃ φ : Module.Dual k V₁, dualContractLeft φ z ≠ 0 := by
  have hz' : TensorProduct.comm k V₁ W₁ z ≠ 0 :=
    fun h => hz ((TensorProduct.comm k V₁ W₁).injective (by simpa using h))
  rcases exists_dualContractRight_ne_zero hz' with ⟨φ, hφ⟩
  refine ⟨φ, ?_⟩
  have hcomm :
      ∀ w : V₁ ⊗[k] W₁,
        dualContractRight φ (TensorProduct.comm k V₁ W₁ w) = dualContractLeft φ w := by
    intro w
    induction w with
    | tmul v u => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  rwa [← hcomm z]

/-- Over a field, `ker (g.rTensor W₁) = (ker g) ⊗ W₁` inside `V₁ ⊗ W₁`. -/
theorem ker_rTensor_eq_submoduleTensor (g : V₁ →ₗ[k] V₂) :
    LinearMap.ker (g.rTensor W₁) = submoduleTensor (LinearMap.ker g) (⊤ : Submodule k W₁) := by
  apply le_antisymm
  · intro z hz
    rw [LinearMap.mem_ker] at hz
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.ker g)
    let pK : V₁ →ₗ[k] LinearMap.ker g := Submodule.projectionOnto _ _ hQ
    let pQ : V₁ →ₗ[k] Q := Submodule.projectionOnto _ _ hQ.symm
    have hsplit : (LinearMap.ker g).subtype.comp pK + Q.subtype.comp pQ = LinearMap.id :=
      Submodule.subtype_comp_projectionOnto_add_eq_id hQ
    have hz_split :
        ((LinearMap.ker g).subtype.comp pK).rTensor W₁ z +
          (Q.subtype.comp pQ).rTensor W₁ z = z := by
      rw [← LinearMap.add_apply, ← LinearMap.rTensor_add, hsplit, LinearMap.rTensor_id,
        LinearMap.id_apply]
    have hgK : g.comp ((LinearMap.ker g).subtype.comp pK) = 0 := by
      ext v
      simp
    have hkillQ : (g.comp Q.subtype).rTensor W₁ (pQ.rTensor W₁ z) = 0 := by
      have h1 : g.rTensor W₁ (((LinearMap.ker g).subtype.comp pK).rTensor W₁ z) = 0 := by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hgK, LinearMap.rTensor_zero,
          LinearMap.zero_apply]
      have h2 : g.rTensor W₁ ((Q.subtype.comp pQ).rTensor W₁ z) = 0 := by
        have hadd := congr_arg (g.rTensor W₁) hz_split
        rw [map_add, h1, zero_add, hz] at hadd
        exact hadd
      simpa [LinearMap.rTensor_comp] using h2
    have hgQ_inj : Function.Injective (g.comp Q.subtype) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨v, hvQ⟩ hv
      have hvK : v ∈ LinearMap.ker g := hv
      have hbot : v ∈ LinearMap.ker g ⊓ Q := ⟨hvK, hvQ⟩
      rw [hQ.inf_eq_bot] at hbot
      ext
      simpa using hbot
    have : Module.Free k W₁ := Module.Free.of_divisionRing k W₁
    have hpQ_zero : pQ.rTensor W₁ z = 0 :=
      Module.Flat.rTensor_preserves_injective_linearMap (g.comp Q.subtype) hgQ_inj
        (by simpa using hkillQ)
    have hQ_zero : (Q.subtype.comp pQ).rTensor W₁ z = 0 := by
      rw [LinearMap.rTensor_comp, LinearMap.comp_apply, hpQ_zero, map_zero]
    rw [hQ_zero, add_zero] at hz_split
    rw [← hz_split]
    let topEquiv : W₁ →ₗ[k] (⊤ : Submodule k W₁) := (Submodule.topEquiv (R := k) (M := W₁)).symm
    refine ⟨TensorProduct.map pK topEquiv z, ?_⟩
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.rTensor_def]
    have htop : (⊤ : Submodule k W₁).subtype.comp topEquiv = LinearMap.id := by
      ext w
      rfl
    rw [htop]
  · rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker]
    induction t with
    | tmul a b =>
      simp [LinearMap.mem_ker.mp a.property]
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [hx, hy, add_zero]

/-- Over a field, `ker (g.lTensor V₁) = V₁ ⊗ (ker g)` inside `V₁ ⊗ W₁`. -/
theorem ker_lTensor_eq_submoduleTensor (g : W₁ →ₗ[k] W₂) :
    LinearMap.ker (g.lTensor V₁) = submoduleTensor (⊤ : Submodule k V₁) (LinearMap.ker g) := by
  have hcomm : ∀ z : V₁ ⊗[k] W₁, g.lTensor V₁ z =
      TensorProduct.comm k W₂ V₁ (g.rTensor V₁ (TensorProduct.comm k V₁ W₁ z)) := by
    intro z
    induction z with
    | tmul v w => simp
    | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, hx, hy]
  ext z
  rw [LinearMap.mem_ker, hcomm z, EmbeddingLike.map_eq_zero_iff]
  change TensorProduct.comm k V₁ W₁ z ∈ LinearMap.ker (g.rTensor V₁) ↔ _
  rw [ker_rTensor_eq_submoduleTensor]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨TensorProduct.comm k (LinearMap.ker g) (⊤ : Submodule k V₁) t, ?_⟩
    have hmap : ∀ u : LinearMap.ker g ⊗[k] (⊤ : Submodule k V₁),
        TensorProduct.map (⊤ : Submodule k V₁).subtype (LinearMap.ker g).subtype
          (TensorProduct.comm k (LinearMap.ker g) (⊤ : Submodule k V₁) u) =
        TensorProduct.comm k W₁ V₁
          (TensorProduct.map (LinearMap.ker g).subtype (⊤ : Submodule k V₁).subtype u) := by
      intro u
      induction u with
      | tmul a b => rfl
      | add x y hx hy =>
        rw [map_add, map_add, map_add, map_add, hx, hy]
    rw [hmap t, ht]
    simp
  · rintro ⟨t, rfl⟩
    refine ⟨TensorProduct.comm k (⊤ : Submodule k V₁) (LinearMap.ker g) t, ?_⟩
    have hmap : ∀ u : (⊤ : Submodule k V₁) ⊗[k] LinearMap.ker g,
        TensorProduct.map (LinearMap.ker g).subtype (⊤ : Submodule k V₁).subtype
          (TensorProduct.comm k (⊤ : Submodule k V₁) (LinearMap.ker g) u) =
        TensorProduct.comm k V₁ W₁
          (TensorProduct.map (⊤ : Submodule k V₁).subtype (LinearMap.ker g).subtype u) := by
      intro u
      induction u with
      | tmul a b => rfl
      | add x y hx hy =>
        rw [map_add, map_add, map_add, map_add, hx, hy]
    exact hmap t

/-- Over a field, `(M ⊗ W₁) ∩ (V₁ ⊗ N) = M ⊗ N` inside `V₁ ⊗ W₁`. -/
theorem submoduleTensor_inf_top_eq (M : Submodule k V₁) (N : Submodule k W₁) :
    submoduleTensor M (⊤ : Submodule k W₁) ⊓ submoduleTensor (⊤ : Submodule k V₁) N =
      submoduleTensor M N := by
  apply le_antisymm
  · rintro z ⟨hzM, hzN⟩
    obtain ⟨M', hM'⟩ := Submodule.exists_isCompl M
    obtain ⟨N', hN'⟩ := Submodule.exists_isCompl N
    let pM : V₁ →ₗ[k] M := Submodule.projectionOnto M M' hM'
    let pN : W₁ →ₗ[k] N := Submodule.projectionOnto N N' hN'
    have hpM_id : ∀ v : M, pM v.val = v := fun v =>
      Submodule.projectionOnto_apply_left hM' v
    have hpN_id : ∀ w : N, pN w.val = w := fun w =>
      Submodule.projectionOnto_apply_left hN' w
    have hfixM : (M.subtype.comp pM).rTensor W₁ z = z := by
      rcases hzM with ⟨t, rfl⟩
      have hall : ∀ u : M ⊗[k] (⊤ : Submodule k W₁),
          (M.subtype.comp pM).rTensor W₁
            (TensorProduct.map M.subtype (⊤ : Submodule k W₁).subtype u) =
          TensorProduct.map M.subtype (⊤ : Submodule k W₁).subtype u := by
        intro u
        induction u with
        | tmul m w =>
          simp only [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.rTensor_tmul,
            LinearMap.comp_apply, hpM_id]
        | add x y hx hy =>
          rw [map_add, map_add, hx, hy]
      exact hall t
    have hfixN : (N.subtype.comp pN).lTensor V₁ z = z := by
      rcases hzN with ⟨t, rfl⟩
      have hall : ∀ u : (⊤ : Submodule k V₁) ⊗[k] N,
          (N.subtype.comp pN).lTensor V₁
            (TensorProduct.map (⊤ : Submodule k V₁).subtype N.subtype u) =
          TensorProduct.map (⊤ : Submodule k V₁).subtype N.subtype u := by
        intro u
        induction u with
        | tmul v n =>
          simp only [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.lTensor_tmul,
            LinearMap.comp_apply, hpN_id]
        | add x y hx hy =>
          rw [map_add, map_add, hx, hy]
      exact hall t
    refine ⟨TensorProduct.map pM pN z, ?_⟩
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have hfac : TensorProduct.map (M.subtype.comp pM) (N.subtype.comp pN) =
        ((M.subtype.comp pM).rTensor W₁).comp ((N.subtype.comp pN).lTensor V₁) := by
      rw [LinearMap.rTensor_def, LinearMap.lTensor_def, ← TensorProduct.map_comp,
        LinearMap.comp_id, LinearMap.id_comp]
    rw [hfac, LinearMap.comp_apply, hfixN, hfixM]
  · exact le_inf (submoduleTensor_mono le_rfl le_top) (submoduleTensor_mono le_top le_rfl)

end FieldTensorLinearAlgebra

/-! ### Section 3: Connected filtrations, coradical filtration, and conilpotency -/

section ConnectedFiltration

variable (k C : Type*) [CommRing k] [Ring C] [Bialgebra k C]

/-- A connected coalgebra filtration on a `k`-bialgebra `C`: an ascending exhaustive filtration
with `fil 0 = k · 1` such that `reducedComul` strictly drops filtration degree into
`(fil n ⊓ kerCounit) ⊗ (fil n ⊓ kerCounit)`. -/
structure ConnectedFiltration where
  /-- The `n`-th filtration piece `F_n C`. -/
  fil : ℕ → Submodule k C
  /-- Degree zero is the scalar multiples of `1`. -/
  fil_zero : fil 0 = LinearMap.range (Algebra.linearMap k C)
  /-- The filtration is ascending. -/
  mono : Monotone fil
  /-- The filtration is exhaustive. -/
  iSup_eq_top : ⨆ n, fil n = ⊤
  /-- Reduced comultiplication drops degree strictly into `kerCounit ⊗ kerCounit`. -/
  reducedComul_mem : ∀ n, ∀ x ∈ fil (n + 1),
    reducedComul k C x ∈ submoduleTensor (fil n ⊓ kerCounit k C) (fil n ⊓ kerCounit k C)

variable {k C}

/-- Construct a `ConnectedFiltration` from the stronger graded/interval coalgebra condition
`Δ̄(F_n) ⊆ ∑_{0 < i < n} (F_i ∩ ker ε) ⊗ (F_{n - i} ∩ ker ε)`. -/
def ConnectedFiltration.ofIoo (fil : ℕ → Submodule k C)
    (fil_zero : fil 0 = LinearMap.range (Algebra.linearMap k C))
    (mono : Monotone fil)
    (iSup_eq_top : ⨆ n, fil n = ⊤)
    (hcomul : ∀ n, ∀ x ∈ fil n,
      reducedComul k C x ∈
        ⨆ i ∈ Finset.Ioo 0 n,
          submoduleTensor (fil i ⊓ kerCounit k C) (fil (n - i) ⊓ kerCounit k C)) :
    ConnectedFiltration k C where
  fil := fil
  fil_zero := fil_zero
  mono := mono
  iSup_eq_top := iSup_eq_top
  reducedComul_mem n x hx := by
    have hle :
        (⨆ i ∈ Finset.Ioo 0 (n + 1),
          submoduleTensor (fil i ⊓ kerCounit k C) (fil (n + 1 - i) ⊓ kerCounit k C)) ≤
        submoduleTensor (fil n ⊓ kerCounit k C) (fil n ⊓ kerCounit k C) := by
      refine iSup₂_le fun i hi => ?_
      rw [Finset.mem_Ioo] at hi
      exact submoduleTensor_mono
        (inf_le_inf_right _ (mono (by omega)))
        (inf_le_inf_right _ (mono (by omega)))
    exact hle (hcomul (n + 1) x hx)

theorem ConnectedFiltration.fil_zero_inf_kerCounit (F : ConnectedFiltration k C) :
    F.fil 0 ⊓ kerCounit k C = ⊥ := by
  rw [F.fil_zero, range_algebraMap_inf_kerCounit_eq_bot]

theorem ConnectedFiltration.exists_mem (F : ConnectedFiltration k C) (x : C) :
    ∃ n, x ∈ F.fil n := by
  have hx : x ∈ ⨆ n, F.fil n := by
    rw [F.iSup_eq_top]
    trivial
  exact (Submodule.mem_iSup_of_directed F.fil F.mono.directed_le).mp hx

/-- Every augmented element of filtration degree `1` is primitive. -/
theorem ConnectedFiltration.mem_primitives_of_mem_fil_one (F : ConnectedFiltration k C) :
    F.fil 1 ⊓ kerCounit k C ≤ primitives k C := by
  rintro x ⟨hx1, hxε⟩
  have hΔ : reducedComul k C x ∈
      submoduleTensor (F.fil 0 ⊓ kerCounit k C) (F.fil 0 ⊓ kerCounit k C) :=
    F.reducedComul_mem 0 x hx1
  rw [F.fil_zero_inf_kerCounit, submoduleTensor_bot_left, Submodule.mem_bot] at hΔ
  exact mem_primitives_iff_reducedComul_eq_zero.mpr ⟨hΔ, hxε⟩

variable (k C)

/-- The canonical coradical filtration on a `k`-bialgebra `C`:
* `coradFil k C 0 = k · 1`,
* `coradFil k C (n + 1)` consists of those `x : C` whose reduced comultiplication lands in
  `⨆_{1 ≤ i ≤ n} (coradFil k C i ⊓ kerCounit) ⊗ (coradFil k C (n + 1 - i) ⊓ kerCounit)`. -/
def coradFil : ℕ → Submodule k C
  | 0 => LinearMap.range (Algebra.linearMap k C)
  | n + 1 =>
    (⨆ j : Fin n,
      submoduleTensor (coradFil (j.val + 1) ⊓ kerCounit k C)
        (coradFil (n - j.val) ⊓ kerCounit k C)).comap (reducedComul k C)
termination_by n => n
decreasing_by
  all_goals omega

/-- A `k`-bialgebra `C` is **conilpotent** if its canonical coradical filtration is exhaustive. -/
def IsConilpotent : Prop :=
  ⨆ n, coradFil k C n = ⊤

variable {k C}

@[simp]
theorem coradFil_zero :
    coradFil k C 0 = LinearMap.range (Algebra.linearMap k C) := by
  rw [coradFil]

theorem coradFil_succ (n : ℕ) :
    coradFil k C (n + 1) =
      (⨆ j : Fin n,
        submoduleTensor (coradFil k C (j.val + 1) ⊓ kerCounit k C)
          (coradFil k C (n - j.val) ⊓ kerCounit k C)).comap (reducedComul k C) := by
  rw [coradFil]

theorem coradFil_one :
    coradFil k C 1 = LinearMap.ker (reducedComul k C) := by
  rw [coradFil_succ 0]
  ext x
  simp

theorem coradFil_one_inf_kerCounit_eq_primitives :
    coradFil k C 1 ⊓ kerCounit k C = primitives k C := by
  rw [coradFil_one, ker_reducedComul_inf_kerCounit_eq_primitives]

private theorem coradFil_step_mono :
    ∀ n : ℕ, coradFil k C n ≤ coradFil k C (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [coradFil_zero, coradFil_one]
      rintro _ ⟨r, rfl⟩
      simp
    | succ m =>
      have hmono_le : ∀ a b, a ≤ b → b ≤ m + 1 → coradFil k C a ≤ coradFil k C b := by
        intro a b hab hb
        induction hab with
        | refl => exact le_rfl
        | @step b' hab' ih' =>
          exact (ih' (by omega)).trans (ih b' (by omega))
      rw [coradFil_succ m, coradFil_succ (m + 1)]
      refine Submodule.comap_mono (iSup_le fun j => ?_)
      refine le_trans ?_ (le_iSup (fun j' : Fin (m + 1) =>
        submoduleTensor (coradFil k C (j'.val + 1) ⊓ kerCounit k C)
          (coradFil k C (m + 1 - j'.val) ⊓ kerCounit k C)) j.castSucc)
      exact submoduleTensor_mono le_rfl
        (inf_le_inf_right _ (hmono_le (m - j.val) (m + 1 - j.val) (by omega) (by omega)))

theorem coradFil_mono : Monotone (coradFil k C) :=
  monotone_nat_of_le_succ coradFil_step_mono

theorem coradFil_reducedComul_mem (n : ℕ) {x : C} (hx : x ∈ coradFil k C (n + 1)) :
    reducedComul k C x ∈
      submoduleTensor (coradFil k C n ⊓ kerCounit k C) (coradFil k C n ⊓ kerCounit k C) := by
  rw [coradFil_succ] at hx
  have hle :
      (⨆ j : Fin n,
        submoduleTensor (coradFil k C (j.val + 1) ⊓ kerCounit k C)
          (coradFil k C (n - j.val) ⊓ kerCounit k C)) ≤
      submoduleTensor (coradFil k C n ⊓ kerCounit k C) (coradFil k C n ⊓ kerCounit k C) := by
    refine iSup_le fun j => ?_
    exact submoduleTensor_mono
      (inf_le_inf_right _ (coradFil_mono (by omega)))
      (inf_le_inf_right _ (coradFil_mono (by omega)))
  exact hle hx

/-- Any conilpotent bialgebra carries its canonical `ConnectedFiltration` given by `coradFil`. -/
def IsConilpotent.connectedFiltration (hC : IsConilpotent k C) :
    ConnectedFiltration k C where
  fil := coradFil k C
  fil_zero := coradFil_zero
  mono := coradFil_mono
  iSup_eq_top := hC
  reducedComul_mem n _ hx := coradFil_reducedComul_mem n hx

/-- Any `ConnectedFiltration` is dominated by the canonical coradical filtration
(with at most an exponential index shift `F.fil (n + 1) ≤ coradFil k C (2 ^ n)`). -/
theorem ConnectedFiltration.fil_succ_le_coradFil_two_pow (F : ConnectedFiltration k C) :
    ∀ n : ℕ, F.fil (n + 1) ≤ coradFil k C (2 ^ n)
  | 0 => by
    intro x hx
    rw [pow_zero, coradFil_one, LinearMap.mem_ker]
    have hΔ := F.reducedComul_mem 0 x hx
    rwa [F.fil_zero_inf_kerCounit, submoduleTensor_bot_left, Submodule.mem_bot] at hΔ
  | n + 1 => by
    have ih := F.fil_succ_le_coradFil_two_pow n
    intro x hx
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hpow : 2 ^ (n + 1) = (2 ^ (n + 1) - 1) + 1 := by omega
    rw [hpow, coradFil_succ, Submodule.mem_comap]
    let j : Fin (2 ^ (n + 1) - 1) := ⟨2 ^ n - 1, by omega⟩
    have hj1 : j.val + 1 = 2 ^ n := by dsimp [j]; omega
    have hj2 : (2 ^ (n + 1) - 1) - j.val = 2 ^ n := by dsimp [j]; omega
    have hΔ := F.reducedComul_mem (n + 1) x hx
    have hle :
        submoduleTensor (F.fil (n + 1) ⊓ kerCounit k C) (F.fil (n + 1) ⊓ kerCounit k C) ≤
        submoduleTensor (coradFil k C (j.val + 1) ⊓ kerCounit k C)
          (coradFil k C ((2 ^ (n + 1) - 1) - j.val) ⊓ kerCounit k C) := by
      rw [hj1, hj2]
      exact submoduleTensor_mono (inf_le_inf_right _ ih) (inf_le_inf_right _ ih)
    exact le_iSup (fun j' : Fin (2 ^ (n + 1) - 1) =>
      submoduleTensor (coradFil k C (j'.val + 1) ⊓ kerCounit k C)
        (coradFil k C ((2 ^ (n + 1) - 1) - j'.val) ⊓ kerCounit k C)) j (hle hΔ)

theorem ConnectedFiltration.isConilpotent (F : ConnectedFiltration k C) :
    IsConilpotent k C := by
  rw [IsConilpotent, eq_top_iff]
  intro x _
  obtain ⟨n, hx⟩ := F.exists_mem x
  have hx' : x ∈ F.fil (n + 1) := F.mono (Nat.le_succ n) hx
  exact Submodule.mem_iSup_of_mem (2 ^ n) (F.fil_succ_le_coradFil_two_pow n hx')

/-- A `k`-bialgebra is conilpotent if and only if it admits a connected filtration. -/
theorem isConilpotent_iff_nonempty_connectedFiltration :
    IsConilpotent k C ↔ Nonempty (ConnectedFiltration k C) :=
  ⟨fun h => ⟨h.connectedFiltration⟩, fun ⟨F⟩ => F.isConilpotent⟩

end ConnectedFiltration

section IteratedReducedComul

universe u v

/-- Bundled `k`-module carrier used to define iterated tensor powers uniformly in universe `v`. -/
structure IterTensorMod (k : Type u) [CommRing k] where
  /-- The underlying type of the module. -/
  carrier : Type v
  /-- The additive group structure on `carrier`. -/
  addCommGroup : AddCommGroup carrier
  /-- The `k`-module structure on `carrier`. -/
  module : Module k carrier

variable (k : Type u) (C : Type v) [CommRing k] [Ring C] [Bialgebra k C]

/-- Right-associated iterated tensor powers of `C`, bundled with their `k`-module structures. -/
def iterTensorMod : ℕ → IterTensorMod.{u, v} k
  | 0 => ⟨C, inferInstance, inferInstance⟩
  | n + 1 =>
    let M := iterTensorMod n
    letI : AddCommGroup M.carrier := M.addCommGroup
    letI : Module k M.carrier := M.module
    ⟨C ⊗[k] M.carrier, inferInstance, inferInstance⟩

/-- Right-associated iterated tensor powers of `C`:
`iterTensor k C 0 = C` and `iterTensor k C (n + 1) = C ⊗[k] iterTensor k C n`. -/
abbrev iterTensor (n : ℕ) : Type v :=
  (iterTensorMod k C n).carrier

instance instAddCommGroupIterTensor (n : ℕ) : AddCommGroup (iterTensor k C n) :=
  (iterTensorMod k C n).addCommGroup

instance instModuleIterTensor (n : ℕ) : Module k (iterTensor k C n) :=
  (iterTensorMod k C n).module

/-- The `n`-th iterated reduced comultiplication:
* `iterReducedComul k C 0 = augProjEnd k C : C →ₗ[k] C`,
* `iterReducedComul k C (n + 1) = (id ⊗ iterReducedComul k C n) ∘ reducedComul k C`. -/
def iterReducedComul : (n : ℕ) → C →ₗ[k] iterTensor k C n
  | 0 => augProjEnd k C
  | n + 1 => ((iterReducedComul n).lTensor C).comp (reducedComul k C)

/-- Canonical associativity equivalence `iterTensor k C n ⊗[k] C ≃ₗ[k] iterTensor k C (n + 1)`. -/
def iterTensorAssoc : (n : ℕ) → iterTensor k C n ⊗[k] C ≃ₗ[k] iterTensor k C (n + 1)
  | 0 => LinearEquiv.refl k (C ⊗[k] C)
  | n + 1 =>
    (TensorProduct.assoc k C (iterTensor k C n) C).trans
      (LinearEquiv.lTensor C (iterTensorAssoc n))

variable {k C}

theorem ker_iterReducedComul_zero :
    LinearMap.ker (iterReducedComul k C 0) = LinearMap.range (Algebra.linearMap k C) :=
  ker_augProjEnd

theorem iterReducedComul_one_eq_reducedComul :
    iterReducedComul k C 1 = reducedComul k C := by
  change ((augProjEnd k C).lTensor C).comp (reducedComul k C) = reducedComul k C
  rw [reducedComul_eq_map_augProjEnd_comp_comul, ← LinearMap.comp_assoc,
    LinearMap.lTensor_def, ← TensorProduct.map_comp, LinearMap.id_comp,
    augProjEnd_comp_augProjEnd]

theorem ker_iterReducedComul_one :
    LinearMap.ker (iterReducedComul k C 1) = LinearMap.ker (reducedComul k C) := by
  rw [iterReducedComul_one_eq_reducedComul]
  rfl

@[simp]
theorem iterReducedComul_comp_augProjEnd :
    ∀ n : ℕ, (iterReducedComul k C n).comp (augProjEnd k C) = iterReducedComul k C n
  | 0 => augProjEnd_comp_augProjEnd
  | n + 1 => by
    change (((iterReducedComul k C n).lTensor C).comp (reducedComul k C)).comp
      (augProjEnd k C) = ((iterReducedComul k C n).lTensor C).comp (reducedComul k C)
    rw [LinearMap.comp_assoc, reducedComul_comp_augProjEnd]

/-- Left-iterated and right-iterated reduced comultiplications agree up to `iterTensorAssoc`. -/
theorem iterTensorAssoc_comp_rTensor_iterReducedComul :
    ∀ n : ℕ,
      (iterTensorAssoc k C n).toLinearMap.comp
          (((iterReducedComul k C n).rTensor C).comp (reducedComul k C)) =
        iterReducedComul k C (n + 1)
  | 0 => by
    rw [iterReducedComul_one_eq_reducedComul]
    change (LinearMap.id).comp (((augProjEnd k C).rTensor C).comp (reducedComul k C)) =
      reducedComul k C
    rw [LinearMap.id_comp, reducedComul_eq_map_augProjEnd_comp_comul, ← LinearMap.comp_assoc,
      LinearMap.rTensor_def, ← TensorProduct.map_comp, augProjEnd_comp_augProjEnd,
      LinearMap.id_comp]
  | n + 1 => by
    have ih := iterTensorAssoc_comp_rTensor_iterReducedComul n
    have hassoc_nat :
        (TensorProduct.assoc k C (iterTensor k C n) C).toLinearMap.comp
          (((iterReducedComul k C n).lTensor C).rTensor C) =
        (((iterReducedComul k C n).rTensor C).lTensor C).comp
          (TensorProduct.assoc k C C C).toLinearMap := by
      ext a b c
      rfl
    have hstep1 :
        (TensorProduct.assoc k C (iterTensor k C n) C).toLinearMap.comp
          (((((iterReducedComul k C n).lTensor C).comp (reducedComul k C)).rTensor C).comp
            (reducedComul k C)) =
        (((iterReducedComul k C n).rTensor C).lTensor C).comp
          (((reducedComul k C).lTensor C).comp (reducedComul k C)) := by
      calc
        (TensorProduct.assoc k C (iterTensor k C n) C).toLinearMap.comp
            (((((iterReducedComul k C n).lTensor C).comp (reducedComul k C)).rTensor C).comp
              (reducedComul k C))
            = ((TensorProduct.assoc k C (iterTensor k C n) C).toLinearMap.comp
                (((iterReducedComul k C n).lTensor C).rTensor C)).comp
                (((reducedComul k C).rTensor C).comp (reducedComul k C)) := by
              rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]
        _ = ((((iterReducedComul k C n).rTensor C).lTensor C).comp
              (TensorProduct.assoc k C C C).toLinearMap).comp
              (((reducedComul k C).rTensor C).comp (reducedComul k C)) := by
              rw [hassoc_nat]
        _ = (((iterReducedComul k C n).rTensor C).lTensor C).comp
              ((TensorProduct.assoc k C C C).toLinearMap.comp
                (((reducedComul k C).rTensor C).comp (reducedComul k C))) := by
              rw [LinearMap.comp_assoc]
        _ = (((iterReducedComul k C n).rTensor C).lTensor C).comp
              (((reducedComul k C).lTensor C).comp (reducedComul k C)) := by
              rw [reducedComul_coassoc]
    change
      ((LinearEquiv.lTensor C (iterTensorAssoc k C n)).toLinearMap.comp
        (TensorProduct.assoc k C (iterTensor k C n) C).toLinearMap).comp
        (((((iterReducedComul k C n).lTensor C).comp (reducedComul k C)).rTensor C).comp
          (reducedComul k C)) =
      ((iterReducedComul k C (n + 1)).lTensor C).comp (reducedComul k C)
    rw [LinearMap.comp_assoc, hstep1]
    have htop :
        (LinearEquiv.lTensor C (iterTensorAssoc k C n)).toLinearMap.comp
          ((((iterReducedComul k C n).rTensor C).lTensor C).comp
            (((reducedComul k C).lTensor C).comp (reducedComul k C))) =
        ((((iterTensorAssoc k C n).toLinearMap.comp
          (((iterReducedComul k C n).rTensor C).comp (reducedComul k C))).lTensor C).comp
          (reducedComul k C)) := by
      change ((iterTensorAssoc k C n).toLinearMap.lTensor C).comp _ = _
      rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
        ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, LinearMap.comp_assoc]
    rw [htop, ih]

theorem ker_iterReducedComul_mono :
    Monotone (fun n => LinearMap.ker (iterReducedComul k C n)) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero =>
    rw [ker_iterReducedComul_zero, ker_iterReducedComul_one]
    rintro _ ⟨r, rfl⟩
    simp
  | succ m _ =>
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    change ((iterReducedComul k C (m + 1)).lTensor C) (reducedComul k C x) = 0
    have hzero : ((iterReducedComul k C m).lTensor C) (reducedComul k C x) = 0 := hx
    have hcomp :
        (iterReducedComul k C (m + 1)).lTensor C =
        (((iterReducedComul k C m).lTensor C).lTensor C).comp
          ((reducedComul k C).lTensor C) := by
      rw [← LinearMap.lTensor_comp]
      rfl
    rw [hcomp]
    change (((iterReducedComul k C m).lTensor C).lTensor C)
      ((reducedComul k C).lTensor C (reducedComul k C x)) = 0
    rw [← reducedComul_coassoc_apply]
    have hcomm :
        (((iterReducedComul k C m).lTensor C).lTensor C)
          (TensorProduct.assoc k C C C ((reducedComul k C).rTensor C (reducedComul k C x))) =
        TensorProduct.assoc k C C (iterTensor k C m)
          ((reducedComul k C).rTensor (iterTensor k C m)
            ((iterReducedComul k C m).lTensor C (reducedComul k C x))) := by
      have hlin :
          ((((iterReducedComul k C m).lTensor C).lTensor C).comp
            (TensorProduct.assoc k C C C).toLinearMap).comp
              ((reducedComul k C).rTensor C) =
          ((TensorProduct.assoc k C C (iterTensor k C m)).toLinearMap.comp
            ((reducedComul k C).rTensor (iterTensor k C m))).comp
              ((iterReducedComul k C m).lTensor C) := by
        apply TensorProduct.ext'
        intro a b
        simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          LinearEquiv.coe_toLinearMap]
        have hall : ∀ u : C ⊗[k] C,
            ((iterReducedComul k C m).lTensor C).lTensor C
              (TensorProduct.assoc k C C C (u ⊗ₜ[k] b)) =
            TensorProduct.assoc k C C (iterTensor k C m)
              (u ⊗ₜ[k] iterReducedComul k C m b) := by
          intro u
          induction u with
          | tmul a₁ a₂ => rfl
          | add u₁ u₂ hu₁ hu₂ =>
            rw [add_tmul, map_add, map_add, add_tmul, map_add, hu₁, hu₂]
        exact hall (reducedComul k C a)
      exact LinearMap.congr_fun hlin (reducedComul k C x)
    rw [hcomm, hzero, map_zero, map_zero]

theorem coradFil_le_ker_iterReducedComul :
    ∀ n : ℕ, coradFil k C n ≤ LinearMap.ker (iterReducedComul k C n)
  | 0 => by
    rw [coradFil_zero, ker_iterReducedComul_zero]
  | n + 1 => by
    intro x hx
    rw [LinearMap.mem_ker]
    change ((iterReducedComul k C n).lTensor C) (reducedComul k C x) = 0
    have hmem : reducedComul k C x ∈
        submoduleTensor (coradFil k C n ⊓ kerCounit k C) (coradFil k C n ⊓ kerCounit k C) :=
      coradFil_reducedComul_mem n hx
    rcases hmem with ⟨t, ht⟩
    rw [← ht]
    have hall : ∀ u : ↥(coradFil k C n ⊓ kerCounit k C) ⊗[k]
          ↥(coradFil k C n ⊓ kerCounit k C),
        (iterReducedComul k C n).lTensor C
          (TensorProduct.map (coradFil k C n ⊓ kerCounit k C).subtype
            (coradFil k C n ⊓ kerCounit k C).subtype u) = 0 := by
      intro u
      induction u with
      | tmul a b =>
        have hb : iterReducedComul k C n b.val = 0 :=
          coradFil_le_ker_iterReducedComul n b.property.1
        simp [hb]
      | add u₁ u₂ hu₁ hu₂ =>
        rw [map_add, map_add, hu₁, hu₂, add_zero]
    exact hall t

/-- Over a field `k`, the kernels of the iterated reduced comultiplications form a
`ConnectedFiltration` whenever their supremum is `⊤`. -/
def kerIterReducedComulConnectedFiltration {k : Type u} {C : Type v}
    [Field k] [Ring C] [Bialgebra k C]
    (hsurj : ⨆ n, LinearMap.ker (iterReducedComul k C n) = ⊤) :
    ConnectedFiltration k C where
  fil n := LinearMap.ker (iterReducedComul k C n)
  fil_zero := ker_iterReducedComul_zero
  mono := ker_iterReducedComul_mono
  iSup_eq_top := hsurj
  reducedComul_mem n x hx := by
    have hL : reducedComul k C x ∈
        submoduleTensor (⊤ : Submodule k C) (LinearMap.ker (iterReducedComul k C n)) := by
      rw [← ker_lTensor_eq_submoduleTensor]
      exact hx
    have hR : reducedComul k C x ∈
        submoduleTensor (LinearMap.ker (iterReducedComul k C n)) (⊤ : Submodule k C) := by
      rw [← ker_rTensor_eq_submoduleTensor, LinearMap.mem_ker]
      have heq := LinearMap.congr_fun (iterTensorAssoc_comp_rTensor_iterReducedComul (k := k)
        (C := C) n) x
      rw [LinearMap.mem_ker] at hx
      rw [hx] at heq
      exact (iterTensorAssoc k C n).injective (by simpa using heq)
    have hK : reducedComul k C x ∈
        submoduleTensor (LinearMap.ker (iterReducedComul k C n))
          (LinearMap.ker (iterReducedComul k C n)) := by
      rw [← submoduleTensor_inf_top_eq]
      exact ⟨hR, hL⟩
    rcases hK with ⟨t, ht⟩
    let K := LinearMap.ker (iterReducedComul k C n)
    let p : K →ₗ[k] ↥(K ⊓ kerCounit k C) :=
      { toFun := fun a => ⟨augProjEnd k C a.val, by
          refine ⟨?_, by simp⟩
          change iterReducedComul k C n (augProjEnd k C a.val) = 0
          rw [← LinearMap.comp_apply, iterReducedComul_comp_augProjEnd]
          exact a.property⟩
        map_add' := fun a b => by
          ext
          exact map_add (augProjEnd k C) a.val b.val
        map_smul' := fun r a => by
          ext
          exact map_smul (augProjEnd k C) r a.val }
    have hfix : TensorProduct.map (augProjEnd k C) (augProjEnd k C) (reducedComul k C x) =
        reducedComul k C x := by
      rw [reducedComul_eq_map_augProjEnd_comp_comul, LinearMap.comp_apply,
        ← LinearMap.comp_apply (TensorProduct.map (augProjEnd k C) (augProjEnd k C)),
        ← TensorProduct.map_comp, augProjEnd_comp_augProjEnd]
    refine ⟨TensorProduct.map p p t, ?_⟩
    rw [← hfix, ← ht, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← LinearMap.comp_apply, ← TensorProduct.map_comp]
    rfl

/-- Over a field `k`, a bialgebra is conilpotent if and only if every element is annihilated by
some iterated reduced comultiplication. -/
theorem isConilpotent_iff_iSup_ker_iterReducedComul_eq_top
    {k : Type u} {C : Type v} [Field k] [Ring C] [Bialgebra k C] :
    IsConilpotent k C ↔ ⨆ n, LinearMap.ker (iterReducedComul k C n) = ⊤ := by
  constructor
  · intro hC
    rw [eq_top_iff, ← hC]
    exact iSup_mono fun n => coradFil_le_ker_iterReducedComul n
  · intro hsurj
    exact (kerIterReducedComulConnectedFiltration hsurj).isConilpotent

end IteratedReducedComul

/-! ### Section 4: Minimal-degree primitive detection and triviality theorem -/

section PrimitiveDetection

/-- Over a field `k`, if `x ∈ F.fil (n + 1)` has nonzero reduced comultiplication, then
contracting `reducedComul k C x` with some dual functional yields a nonzero augmented element
of strictly lower filtration degree `n`. -/
theorem exists_dual_reducedComul_ne_zero_mem_fil
    {k C : Type*} [Field k] [Ring C] [Bialgebra k C]
    (F : ConnectedFiltration k C) {n : ℕ} {x : C}
    (hx : x ∈ F.fil (n + 1)) (hΔ : reducedComul k C x ≠ 0) :
    ∃ φ : Module.Dual k C,
      dualContractRight φ (reducedComul k C x) ∈ F.fil n ⊓ kerCounit k C ∧
        dualContractRight φ (reducedComul k C x) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_dualContractRight_ne_zero hΔ
  exact ⟨φ, dualContractRight_mem_of_mem_submoduleTensor φ (F.reducedComul_mem n x hx), hφ⟩

variable {k C : Type*} [CommRing k] [Ring C] [Bialgebra k C]

/-- Minimal-degree primitive detection: any nontrivial connected-filtered bialgebra has a
nonzero primitive element. -/
theorem exists_nonzero_primitive_of_kerCounit_ne_bot
    (F : ConnectedFiltration k C) (hne : kerCounit k C ≠ ⊥) :
    primitives k C ≠ ⊥ := by
  classical
  have hex : ∃ n, F.fil n ⊓ kerCounit k C ≠ ⊥ := by
    obtain ⟨x, hxε, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨n, hxn⟩ := F.exists_mem x
    refine ⟨n, fun hbot => hx0 ?_⟩
    have hmem : x ∈ F.fil n ⊓ kerCounit k C := ⟨hxn, hxε⟩
    simpa [hbot] using hmem
  let n₀ := Nat.find hex
  have hn₀_ne : F.fil n₀ ⊓ kerCounit k C ≠ ⊥ := Nat.find_spec hex
  have hn₀_pos : n₀ ≠ 0 := by
    intro h0
    rw [h0, F.fil_zero_inf_kerCounit] at hn₀_ne
    exact hn₀_ne rfl
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn₀_pos
  have hm_bot : F.fil m ⊓ kerCounit k C = ⊥ := by
    by_contra hne_m
    have hlt : m < n₀ := by omega
    exact Nat.find_min hex hlt hne_m
  rw [hm] at hn₀_ne
  obtain ⟨x, ⟨hxm, hxε⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn₀_ne
  have hΔ : reducedComul k C x = 0 := by
    have hmem := F.reducedComul_mem m x hxm
    rwa [hm_bot, submoduleTensor_bot_left, Submodule.mem_bot] at hmem
  intro hbot
  have hxprim : x ∈ primitives k C :=
    mem_primitives_iff_reducedComul_eq_zero.mpr ⟨hΔ, hxε⟩
  exact hx0 (by simpa [hbot] using hxprim)

/-- Conilpotent form of primitive detection: if `C` is conilpotent and `kerCounit k C ≠ ⊥`,
then `primitives k C ≠ ⊥`. -/
theorem exists_nonzero_primitive_of_isConilpotent
    (hC : IsConilpotent k C) (hne : kerCounit k C ≠ ⊥) :
    primitives k C ≠ ⊥ :=
  exists_nonzero_primitive_of_kerCounit_ne_bot hC.connectedFiltration hne

/-- Triviality theorem (`blueprint/notes-B-sec6-7.md` §C.6(d)): if a connected-filtered bialgebra
has no nonzero primitives, its augmentation ideal is zero. -/
theorem kerCounit_eq_bot_of_primitives_eq_bot
    (F : ConnectedFiltration k C) (hprim : primitives k C = ⊥) :
    kerCounit k C = ⊥ := by
  by_contra hne
  exact exists_nonzero_primitive_of_kerCounit_ne_bot F hne hprim

theorem algebraLinearMap_bijective_of_primitives_eq_bot
    (F : ConnectedFiltration k C) (hprim : primitives k C = ⊥) :
    Function.Bijective (Algebra.linearMap k C) := by
  have hker := kerCounit_eq_bot_of_primitives_eq_bot F hprim
  refine ⟨Bialgebra.algebraMap_injective C, fun x => ?_⟩
  have haug : x - Coalgebra.counit (R := k) x • (1 : C) ∈ kerCounit k C := by
    simp
  rw [hker, Submodule.mem_bot, sub_eq_zero] at haug
  refine ⟨Coalgebra.counit (R := k) x, ?_⟩
  rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, ← haug]

theorem counit_bijective_of_primitives_eq_bot
    (F : ConnectedFiltration k C) (hprim : primitives k C = ⊥) :
    Function.Bijective (Coalgebra.counit (R := k) (A := C)) := by
  refine ⟨?_, Bialgebra.counit_surjective⟩
  rw [← LinearMap.ker_eq_bot]
  exact kerCounit_eq_bot_of_primitives_eq_bot F hprim

/-- A connected-filtered bialgebra with no nonzero primitives is bialgebra-isomorphic to `k`
via its counit. -/
def bialgEquivOfPrimitivesEqBot
    (F : ConnectedFiltration k C) (hprim : primitives k C = ⊥) :
    C ≃ₐc[k] k :=
  BialgEquiv.ofBijective (Bialgebra.counitBialgHom k C)
    (counit_bijective_of_primitives_eq_bot F hprim)

/-- A connected-filtered bialgebra with no nonzero primitives is algebra-isomorphic to `k`. -/
def algEquivOfPrimitivesEqBot
    (F : ConnectedFiltration k C) (hprim : primitives k C = ⊥) :
    C ≃ₐ[k] k :=
  (bialgEquivOfPrimitivesEqBot F hprim).toAlgEquiv

/-- Conilpotent triviality theorem: if `C` is conilpotent and `primitives k C = ⊥`, then
`C ≃ₐc[k] k`. -/
def IsConilpotent.bialgEquivOfPrimitivesEqBot
    (hC : IsConilpotent k C) (hprim : primitives k C = ⊥) :
    C ≃ₐc[k] k :=
  ConilpotentCoalgebra.bialgEquivOfPrimitivesEqBot hC.connectedFiltration hprim

/-- Conilpotent triviality theorem: if `C` is conilpotent and `primitives k C = ⊥`, then
`C ≃ₐ[k] k`. -/
def IsConilpotent.algEquivOfPrimitivesEqBot
    (hC : IsConilpotent k C) (hprim : primitives k C = ⊥) :
    C ≃ₐ[k] k :=
  ConilpotentCoalgebra.algEquivOfPrimitivesEqBot hC.connectedFiltration hprim

end PrimitiveDetection

/-! ### Section 5: Heyneman–Radford injectivity theorem -/

section HeynemanRadford

variable {k C D : Type*} [Field k] [Ring C] [Bialgebra k C] [Ring D] [Bialgebra k D]

/-- Induction step for Heyneman–Radford injectivity: if `ker f ⊓ primitives k C = ⊥`, then
`ker f ⊓ F.fil n = ⊥` for every `n : ℕ`. -/
theorem ker_inf_fil_eq_bot_of_ker_inf_primitives_eq_bot
    (F : ConnectedFiltration k C) (f : C →ₐc[k] D)
    (hprim : LinearMap.ker f.toLinearMap ⊓ primitives k C = ⊥) :
    ∀ n : ℕ, LinearMap.ker f.toLinearMap ⊓ F.fil n = ⊥
  | 0 => by
    rw [eq_bot_iff, F.fil_zero]
    rintro x ⟨hfx, ⟨r, rfl⟩⟩
    have hf0 : f (algebraMap k C r) = 0 := hfx
    have hr : r = 0 := by
      have hε : Coalgebra.counit (R := k) (f (algebraMap k C r)) = 0 := by
        rw [hf0, map_zero]
      simpa [CoalgHomClass.counit_comp_apply] using hε
    simp [hr]
  | n + 1 => by
    have ih := ker_inf_fil_eq_bot_of_ker_inf_primitives_eq_bot F f hprim n
    rw [eq_bot_iff]
    rintro x ⟨hfx, hxfil⟩
    have hx0 : f x = 0 := hfx
    have hε : Coalgebra.counit (R := k) x = 0 := by
      have h := CoalgHomClass.counit_comp_apply f x
      rw [hx0, map_zero] at h
      exact h.symm
    have hΔ_mem : reducedComul k C x ∈ submoduleTensor (F.fil n) (F.fil n) :=
      submoduleTensor_mono inf_le_left inf_le_left (F.reducedComul_mem n x hxfil)
    rcases hΔ_mem with ⟨t, ht⟩
    have hfn_inj : Function.Injective (f.toLinearMap.comp (F.fil n).subtype) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨a, ha⟩ hfa
      have hbot : a ∈ LinearMap.ker f.toLinearMap ⊓ F.fil n := ⟨hfa, ha⟩
      rw [ih] at hbot
      ext
      simpa using hbot
    have hmap_zero :
        TensorProduct.map (f.toLinearMap.comp (F.fil n).subtype)
          (f.toLinearMap.comp (F.fil n).subtype) t = 0 := by
      rw [TensorProduct.map_comp, LinearMap.comp_apply, ht, map_reducedComul, hx0, map_zero]
    have ht0 : t = 0 :=
      tensorProduct_map_injective hfn_inj hfn_inj (by simpa using hmap_zero)
    have hΔ0 : reducedComul k C x = 0 := by
      rw [← ht, ht0, map_zero]
    have hxprim : x ∈ primitives k C :=
      mem_primitives_iff_reducedComul_eq_zero.mpr ⟨hΔ0, hε⟩
    have hbot : x ∈ LinearMap.ker f.toLinearMap ⊓ primitives k C := ⟨hfx, hxprim⟩
    rw [hprim] at hbot
    exact hbot

/-- **Heyneman–Radford injectivity theorem**: over a field `k`, a bialgebra homomorphism from a
connected-filtered bialgebra is injective if `ker f ⊓ primitives k C = ⊥`. -/
theorem injective_of_ker_inf_primitives_eq_bot
    (F : ConnectedFiltration k C) (f : C →ₐc[k] D)
    (hprim : LinearMap.ker f.toLinearMap ⊓ primitives k C = ⊥) :
    Function.Injective f := by
  change Function.Injective f.toLinearMap
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hfx
  obtain ⟨n, hxn⟩ := F.exists_mem x
  have hbot : x ∈ LinearMap.ker f.toLinearMap ⊓ F.fil n := ⟨hfx, hxn⟩
  rwa [ker_inf_fil_eq_bot_of_ker_inf_primitives_eq_bot F f hprim n] at hbot

/-- **Heyneman–Radford injectivity theorem**: over a field `k`, a bialgebra homomorphism from a
connected-filtered bialgebra is injective whenever its restriction to `primitives k C` is
injective. -/
theorem injective_of_injective_on_primitives
    (F : ConnectedFiltration k C) (f : C →ₐc[k] D)
    (hinj : Function.Injective (f.toLinearMap.comp (primitives k C).subtype)) :
    Function.Injective f := by
  apply injective_of_ker_inf_primitives_eq_bot F f
  rw [eq_bot_iff]
  rintro x ⟨hfx, hxprim⟩
  have h0 : (⟨x, hxprim⟩ : primitives k C) = 0 :=
    hinj (by simpa using hfx)
  exact congr_arg Subtype.val h0

/-- Set-level form of Heyneman–Radford injectivity (`Set.InjOn f (primitives k C)`). -/
theorem injective_of_injOn_primitives
    (F : ConnectedFiltration k C) (f : C →ₐc[k] D)
    (hinj : Set.InjOn f (primitives k C)) :
    Function.Injective f := by
  apply injective_of_injective_on_primitives F f
  intro a b hab
  ext
  exact hinj a.property b.property hab

/-- Conilpotent form of Heyneman–Radford injectivity. -/
theorem IsConilpotent.injective_of_injective_on_primitives
    (hC : IsConilpotent k C) (f : C →ₐc[k] D)
    (hinj : Function.Injective (f.toLinearMap.comp (primitives k C).subtype)) :
    Function.Injective f :=
  ConilpotentCoalgebra.injective_of_injective_on_primitives hC.connectedFiltration f hinj

end HeynemanRadford

/-! ### Section 6: Additive group scheme `𝔾_a = Spec k[X]` and `Hom(Spec H, 𝔾_a) ≃ Prim(H)` -/

section AdditiveGroupScheme

/-- The canonical additive bialgebra structure on `k[X]` (representing the additive group scheme
`𝔾_a`), with `Δ(X) = X ⊗ 1 + 1 ⊗ X` and `ε(X) = 0`. -/
scoped instance instBialgebraPolynomial (k : Type*) [CommSemiring k] :
    Bialgebra k k[X] :=
  Bialgebra.ofAlgHom
    (Polynomial.aeval (Polynomial.X ⊗ₜ[k] (1 : k[X]) + (1 : k[X]) ⊗ₜ[k] Polynomial.X))
    (Polynomial.aeval (0 : k))
    (by
      apply Polynomial.algHom_ext
      simp [Algebra.TensorProduct.one_def, add_tmul, tmul_add]
      abel)
    (by
      apply Polynomial.algHom_ext
      simp)
    (by
      apply Polynomial.algHom_ext
      simp)

@[simp]
theorem polynomial_comul_X (k : Type*) [CommSemiring k] :
    Coalgebra.comul (R := k) (Polynomial.X : k[X]) =
      Polynomial.X ⊗ₜ[k] (1 : k[X]) + (1 : k[X]) ⊗ₜ[k] Polynomial.X := by
  change Polynomial.aeval _ Polynomial.X = _
  simp

@[simp]
theorem polynomial_counit_X (k : Type*) [CommSemiring k] :
    Coalgebra.counit (R := k) (Polynomial.X : k[X]) = 0 := by
  change Polynomial.aeval (0 : k) Polynomial.X = 0
  simp

theorem polynomial_X_mem_primitives (k : Type*) [CommSemiring k] :
    (Polynomial.X : k[X]) ∈ primitives k k[X] where
  counit_eq_zero := polynomial_counit_X k
  comul_eq_tmul_add_tmul := by
    rw [polynomial_comul_X, add_comm]

scoped instance instIsCocommPolynomial (k : Type*) [CommSemiring k] :
    Coalgebra.IsCocomm k k[X] where
  comm_comp_comul := by
    have h :
        (Algebra.TensorProduct.comm k k[X] k[X]).toAlgHom.comp
          (Bialgebra.comulAlgHom k k[X]) =
        Bialgebra.comulAlgHom k k[X] := by
      apply Polynomial.algHom_ext
      simp [add_comm]
    exact congr_arg AlgHom.toLinearMap h

variable {k C : Type*} [CommRing k] [Ring C] [Bialgebra k C]

/-- Given a primitive element `x ∈ primitives k C`, the evaluation homomorphism `k[X] →ₐc[k] C`
sending `X ↦ x`. -/
def bialgHomOfPrimitive (x : C) (hx : x ∈ primitives k C) :
    k[X] →ₐc[k] C :=
  let φ : k[X] →ₐ[k] C := Polynomial.aeval x
  have hε : (Bialgebra.counitAlgHom k C).comp φ = Bialgebra.counitAlgHom k k[X] := by
    apply Polynomial.algHom_ext
    simp [φ, counit_eq_zero_of_mem_primitives hx]
  have hΔ : (Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom k k[X]) =
      (Bialgebra.comulAlgHom k C).comp φ := by
    apply Polynomial.algHom_ext
    simp [φ, mem_primitives_iff.mp hx]
  { toLinearMap := φ.toLinearMap
    counit_comp := congr_arg AlgHom.toLinearMap hε
    map_comp_comul := congr_arg AlgHom.toLinearMap hΔ
    map_one' := φ.map_one
    map_mul' := φ.map_mul }

@[simp]
theorem bialgHomOfPrimitive_apply (x : C) (hx : x ∈ primitives k C) (p : k[X]) :
    bialgHomOfPrimitive x hx p = Polynomial.aeval x p :=
  rfl

theorem bialgHomOfPrimitive_X (x : C) (hx : x ∈ primitives k C) :
    bialgHomOfPrimitive x hx Polynomial.X = x := by
  simp

/-- The canonical bijection `(k[X] →ₐc[k] C) ≃ primitives k C`, corresponding geometrically to
`Hom_{GrpSch}(Spec C, 𝔾_a) ≃ Prim(C)` (Paper X §7.5). -/
def bialgHomPolynomialEquivPrimitives :
    (k[X] →ₐc[k] C) ≃ primitives k C where
  toFun f := ⟨f Polynomial.X, maps_primitives f (polynomial_X_mem_primitives k)⟩
  invFun x := bialgHomOfPrimitive x.val x.property
  left_inv f := by
    have halg : (AlgHom.ofClass (bialgHomOfPrimitive (f Polynomial.X)
        (maps_primitives f (polynomial_X_mem_primitives k)))) = AlgHom.ofClass f := by
      apply Polynomial.algHom_ext
      simp
    exact DFunLike.ext _ _ fun p => AlgHom.congr_fun halg p
  right_inv x := by
    ext
    simp

@[simp]
theorem bialgHomPolynomialEquivPrimitives_apply (f : k[X] →ₐc[k] C) :
    (bialgHomPolynomialEquivPrimitives f : C) = f Polynomial.X :=
  rfl

@[simp]
theorem bialgHomPolynomialEquivPrimitives_symm_apply (x : primitives k C) :
    bialgHomPolynomialEquivPrimitives.symm x = bialgHomOfPrimitive x.val x.property :=
  rfl

variable (k C)

/-- The trivial bialgebra homomorphism `k[X] →ₐc[k] C`, sending `X ↦ 0` and factoring through
the counit `p ↦ algebraMap k C (counit p)`. -/
def trivialPolynomialBialgHom : k[X] →ₐc[k] C :=
  bialgHomOfPrimitive (0 : C) (primitives k C).zero_mem

variable {k C}

theorem trivialPolynomialBialgHom_apply (p : k[X]) :
    trivialPolynomialBialgHom k C p = algebraMap k C (Coalgebra.counit (R := k) p) := by
  have h : (Polynomial.aeval (0 : C) : k[X] →ₐ[k] C) =
      (Algebra.ofId k C).comp (Bialgebra.counitAlgHom k k[X]) := by
    apply Polynomial.algHom_ext
    simp
  exact AlgHom.congr_fun h p

theorem primitives_eq_bot_iff_forall_bialgHom_polynomial_eq_trivial :
    primitives k C = ⊥ ↔ ∀ f : k[X] →ₐc[k] C, f = trivialPolynomialBialgHom k C := by
  constructor
  · intro hbot f
    have hX : f Polynomial.X = 0 := by
      have hm : f Polynomial.X ∈ primitives k C :=
        maps_primitives f (polynomial_X_mem_primitives k)
      rwa [hbot, Submodule.mem_bot] at hm
    apply bialgHomPolynomialEquivPrimitives.injective
    ext
    simp [trivialPolynomialBialgHom, hX]
  · intro hall
    rw [eq_bot_iff]
    intro x hx
    have h := hall (bialgHomOfPrimitive x hx)
    have hX := DFunLike.congr_fun h Polynomial.X
    simpa [trivialPolynomialBialgHom] using hX

theorem primitives_eq_bot_iff_forall_bialgHom_polynomial_factors_through_counit :
    primitives k C = ⊥ ↔
      ∀ (f : k[X] →ₐc[k] C) (p : k[X]),
        f p = algebraMap k C (Coalgebra.counit (R := k) p) := by
  rw [primitives_eq_bot_iff_forall_bialgHom_polynomial_eq_trivial]
  constructor
  · intro hall f p
    rw [hall f, trivialPolynomialBialgHom_apply]
  · intro hall f
    ext p
    rw [hall f p, trivialPolynomialBialgHom_apply]

/-- **Paper X §7.5 / `blueprint/notes-B-sec6-7.md` §C.6(d) Corollary**: if a connected-filtered
bialgebra `C` has only trivial bialgebra homomorphisms from `k[X]` (i.e. every `k[X] →ₐc[k] C`
factors through `counit`), then `C ≃ₐc[k] k`. -/
def bialgEquivOfTrivialAdditiveMaps
    (F : ConnectedFiltration k C)
    (htriv : ∀ (f : k[X] →ₐc[k] C) (p : k[X]),
      f p = algebraMap k C (Coalgebra.counit (R := k) p)) :
    C ≃ₐc[k] k :=
  bialgEquivOfPrimitivesEqBot F
    (primitives_eq_bot_iff_forall_bialgHom_polynomial_factors_through_counit.mpr htriv)

/-- **Paper X §7.5 / `blueprint/notes-B-sec6-7.md` §C.6(d) Corollary**: if a connected-filtered
bialgebra `C` has only trivial bialgebra homomorphisms from `k[X]`, then `C ≃ₐ[k] k`. -/
def algEquivOfTrivialAdditiveMaps
    (F : ConnectedFiltration k C)
    (htriv : ∀ (f : k[X] →ₐc[k] C) (p : k[X]),
      f p = algebraMap k C (Coalgebra.counit (R := k) p)) :
    C ≃ₐ[k] k :=
  (bialgEquivOfTrivialAdditiveMaps F htriv).toAlgEquiv

/-- Conilpotent form of the Paper X §7.5 triviality corollary: if `C` is conilpotent and every
`f : k[X] →ₐc[k] C` factors through `counit`, then `C ≃ₐ[k] k`. -/
def IsConilpotent.algEquivOfTrivialAdditiveMaps
    (hC : IsConilpotent k C)
    (htriv : ∀ (f : k[X] →ₐc[k] C) (p : k[X]),
      f p = algebraMap k C (Coalgebra.counit (R := k) p)) :
    C ≃ₐ[k] k :=
  ConilpotentCoalgebra.algEquivOfTrivialAdditiveMaps hC.connectedFiltration htriv

end AdditiveGroupScheme

end ExoticS4.ConilpotentCoalgebra
