/-
Takeuchi's convolution-inverse lemma, automatic antipode for conilpotent / connected-filtered
bialgebras, universal Hopf algebra identities, and the affine group functor `Spec H`.
-/
module

public import ExoticS4.Lib.Algebra.ConilpotentCoalgebra
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.Primitive

/-!
# Takeuchi's Lemma, Automatic Antipode, and the Affine Group Functor

This pure-Mathlib module develops the convolution-algebra and Hopf-algebra core behind Paper X §7.5
and Paper F Lemma 6.5: every conilpotent / connected-filtered bialgebra over any commutative ring
`k` automatically carries a unique Hopf algebra antipode given by Takeuchi's alternating
convolution series, and its commutative spectrum `Spec H` is an affine group scheme.

## Main definitions and results

1. **Convolution algebra** (`ConvHom`, `convMul`, `convOne`, `convPow`, `evalOneAlgHom`):
   * `ConvHom k C A := WithConv (C →ₗ[k] A)` packages the associative `k`-algebra of `k`-linear
     maps under convolution multiplication `f * g = μ_A ∘ (f ⊗ g) ∘ Δ_C` and unit `η_A ∘ ε_C`.
   * For a bialgebra `C`, evaluation at `1` is a `k`-algebra homomorphism
     `evalOneAlgHom : ConvHom k C A →ₐ[k] A`, and `counitRight : A →ₐ[k] ConvHom k C A` embeds
     `A` via `a ↦ (x ↦ ε(x) • a)`.
2. **Takeuchi's formula and convolution invertibility** (`augProjPow_eq_iterReducedComul`,
   `convPow_eq_zero_of_mem_fil`, `convInv`, `convInv_of_isUnit_one`, `isUnit_convHom_iff`):
   * If `f : C →ₗ[k] A` satisfies `f 1 = 0`, then `convPow f (n + 1)` factors through
     `iterReducedComul k C n`, and hence vanishes on `F.fil n` for any `ConnectedFiltration k C`.
   * **Takeuchi's Lemma**: `f : C →ₗ[k] A` is invertible in `ConvHom k C A` if and only if `f 1`
     is a unit in `A`, with explicit two-sided convolution inverse `convInv F f hu` given by the
     pointwise-finite Takeuchi Neumann series.
3. **Automatic antipode and Hopf algebra structure** (`takeuchiAntipode`,
   `conilpotentHopfAlgebra`, `antipode_unique`, `bialgHom_comp_antipode`,
   `antipode_mul_anti`, `comul_antipode_anti`, `antipode_primitive`,
   `antipode_sq_eq_id_of_comm_or_cocomm`):
   * Every connected-filtered (equivalently, conilpotent) bialgebra `H` automatically admits a
     `HopfAlgebra k H` structure via `takeuchiAntipode F`.
   * For any Hopf algebra, the antipode is unique, commutes with all bialgebra homomorphisms, is
     an anti-algebra and anti-coalgebra map, negates primitives, and is involutive (`S ∘ S = id`)
     whenever `H` is commutative or cocommutative.
4. **Affine group functor** (`hopfAlgHomConvGroup`, `algHomConvGroup`, `algHomConvMap`,
   `bialgHomConvPullback`):
   * For any commutative Hopf algebra (in particular any commutative connected-filtered bialgebra)
     `H` and any commutative `k`-algebra `A`, `WithConv (H →ₐ[k] A)` forms a `Group` under
     convolution, functorially in both `A` and `H`.
-/

@[expose] public noncomputable section

namespace ExoticS4.ConilpotentAntipode

open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
open ExoticS4.ConilpotentCoalgebra

universe u v w

/-! ### Section 1: Convolution algebra `ConvHom k C A` -/

section ConvolutionAlgebra

/-- The convolution algebra of `k`-linear maps from a coalgebra `C` to an algebra `A`, realized as
Mathlib's `WithConv (C →ₗ[k] A)`. -/
abbrev ConvHom (k : Type u) (C : Type v) (A : Type w)
    [CommSemiring k] [AddCommMonoid C] [Module k C] [AddCommMonoid A] [Module k A] :
    Type (max v w) :=
  WithConv (C →ₗ[k] A)

variable {k : Type u} {C : Type v} {A : Type w} [CommSemiring k]

section CoalgebraAlgebra

variable [AddCommMonoid C] [Module k C] [Coalgebra k C]
variable [Semiring A] [Algebra k A]

/-- Convolution product on `C →ₗ[k] A`: `(convMul f g) = μ_A ∘ (f ⊗ g) ∘ Δ_C`. -/
def convMul (f g : C →ₗ[k] A) : C →ₗ[k] A :=
  (WithConv.toConv f * WithConv.toConv g).ofConv

/-- Convolution unit on `C →ₗ[k] A`: `convOne = η_A ∘ ε_C`. -/
def convOne : C →ₗ[k] A :=
  (1 : ConvHom k C A).ofConv

/-- The `n`-th convolution power of `f : C →ₗ[k] A`. -/
def convPow (f : C →ₗ[k] A) (n : ℕ) : C →ₗ[k] A :=
  (WithConv.toConv f ^ n).ofConv

theorem convMul_def (f g : C →ₗ[k] A) :
    convMul f g = (LinearMap.mul' k A).comp ((TensorProduct.map f g).comp Coalgebra.comul) :=
  rfl

theorem convMul_apply (f g : C →ₗ[k] A) (x : C) :
    convMul f g x = LinearMap.mul' k A (TensorProduct.map f g (Coalgebra.comul (R := k) x)) :=
  rfl

theorem convOne_def :
    convOne (k := k) (C := C) (A := A) = (Algebra.linearMap k A).comp Coalgebra.counit :=
  rfl

@[simp]
theorem convOne_apply (x : C) :
    convOne (k := k) (C := C) (A := A) x = algebraMap k A (Coalgebra.counit (R := k) x) :=
  rfl

@[simp]
theorem toConv_convMul (f g : C →ₗ[k] A) :
    WithConv.toConv (convMul f g) = WithConv.toConv f * WithConv.toConv g :=
  rfl

@[simp]
theorem toConv_convOne :
    WithConv.toConv (convOne (k := k) (C := C) (A := A)) = 1 :=
  rfl

@[simp]
theorem toConv_convPow (f : C →ₗ[k] A) (n : ℕ) :
    WithConv.toConv (convPow f n) = WithConv.toConv f ^ n :=
  rfl

theorem convMul_assoc (f g h : C →ₗ[k] A) :
    convMul (convMul f g) h = convMul f (convMul g h) := by
  apply WithConv.toConv_injective
  simp [mul_assoc]

@[simp]
theorem convOne_convMul (f : C →ₗ[k] A) :
    convMul (convOne (k := k) (C := C) (A := A)) f = f := by
  apply WithConv.toConv_injective
  simp

@[simp]
theorem convMul_convOne (f : C →ₗ[k] A) :
    convMul f (convOne (k := k) (C := C) (A := A)) = f := by
  apply WithConv.toConv_injective
  simp

@[simp]
theorem convMul_zero (f : C →ₗ[k] A) : convMul f 0 = 0 := by
  apply WithConv.toConv_injective
  simp

@[simp]
theorem zero_convMul (f : C →ₗ[k] A) : convMul 0 f = 0 := by
  apply WithConv.toConv_injective
  simp

theorem convMul_add (f g h : C →ₗ[k] A) :
    convMul f (g + h) = convMul f g + convMul f h := by
  apply WithConv.toConv_injective
  simp [mul_add]

theorem add_convMul (f g h : C →ₗ[k] A) :
    convMul (f + g) h = convMul f h + convMul g h := by
  apply WithConv.toConv_injective
  simp [add_mul]

theorem smul_convMul (r : k) (f g : C →ₗ[k] A) :
    convMul (r • f) g = r • convMul f g := by
  apply WithConv.toConv_injective
  simp

theorem convMul_smul (r : k) (f g : C →ₗ[k] A) :
    convMul f (r • g) = r • convMul f g := by
  apply WithConv.toConv_injective
  simp

@[simp]
theorem convPow_zero (f : C →ₗ[k] A) :
    convPow f 0 = convOne (k := k) (C := C) (A := A) := by
  apply WithConv.toConv_injective
  simp

@[simp]
theorem convPow_one (f : C →ₗ[k] A) : convPow f 1 = f := by
  apply WithConv.toConv_injective
  simp

theorem convPow_succ (f : C →ₗ[k] A) (n : ℕ) :
    convPow f (n + 1) = convMul (convPow f n) f := by
  apply WithConv.toConv_injective
  simp [pow_succ]

theorem convPow_succ' (f : C →ₗ[k] A) (n : ℕ) :
    convPow f (n + 1) = convMul f (convPow f n) := by
  apply WithConv.toConv_injective
  simp [pow_succ']

/-- Embed `A` into the convolution algebra `ConvHom k C A` via `a ↦ (x ↦ ε(x) • a)`. -/
def counitRightLin (a : A) : C →ₗ[k] A :=
  (Coalgebra.counit (R := k) (A := C)).smulRight a

@[simp]
theorem counitRightLin_apply (a : A) (x : C) :
    counitRightLin (k := k) (C := C) a x = Coalgebra.counit (R := k) x • a :=
  rfl

@[simp]
theorem counitRightLin_one :
    counitRightLin (k := k) (C := C) (1 : A) = convOne (k := k) (C := C) (A := A) := by
  ext x
  simp [Algebra.algebraMap_eq_smul_one]

theorem convMul_counitRightLin_left (a : A) (f : C →ₗ[k] A) (x : C) :
    convMul (counitRightLin (k := k) (C := C) a) f x = a * f x := by
  rw [convMul_apply]
  have hcomp :
      (LinearMap.mul' k A).comp (TensorProduct.map (counitRightLin (k := k) (C := C) a) f) =
      ((LinearMap.mulLeft k a).comp f).comp
        ((TensorProduct.lid k C).toLinearMap.comp
          ((Coalgebra.counit (R := k) (A := C)).rTensor C)) := by
    apply TensorProduct.ext'
    intro c₁ c₂
    simp [map_smul]
  have h := LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) x)
  simpa [Coalgebra.rTensor_counit_comul] using h

theorem convMul_counitRightLin_right (f : C →ₗ[k] A) (a : A) (x : C) :
    convMul f (counitRightLin (k := k) (C := C) a) x = f x * a := by
  rw [convMul_apply]
  have hcomp :
      (LinearMap.mul' k A).comp (TensorProduct.map f (counitRightLin (k := k) (C := C) a)) =
      ((LinearMap.mulRight k a).comp f).comp
        ((TensorProduct.rid k C).toLinearMap.comp
          ((Coalgebra.counit (R := k) (A := C)).lTensor C)) := by
    apply TensorProduct.ext'
    intro c₁ c₂
    simp [map_smul]
  have h := LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) x)
  simpa [Coalgebra.lTensor_counit_comul] using h

/-- The canonical `k`-algebra homomorphism `A →ₐ[k] ConvHom k C A` sending `a ↦ (x ↦ ε(x) • a)`. -/
def counitRightAlgHom : A →ₐ[k] ConvHom k C A where
  toFun a := WithConv.toConv (counitRightLin (k := k) (C := C) a)
  map_one' := WithConv.ext counitRightLin_one
  map_mul' a b := by
    apply WithConv.ext
    ext x
    change counitRightLin (k := k) (C := C) (a * b) x =
      convMul (counitRightLin (k := k) (C := C) a) (counitRightLin (k := k) (C := C) b) x
    rw [convMul_counitRightLin_left]
    simp
  map_zero' := by
    apply WithConv.ext
    ext x
    simp
  map_add' a b := by
    apply WithConv.ext
    ext x
    simp [smul_add]
  commutes' r := by
    apply WithConv.ext
    ext x
    change counitRightLin (k := k) (C := C) (algebraMap k A r) x =
      r • algebraMap k A (Coalgebra.counit (R := k) x)
    rw [counitRightLin_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_comm]

@[simp]
theorem counitRightAlgHom_apply (a : A) (x : C) :
    (counitRightAlgHom (k := k) (C := C) a).ofConv x = Coalgebra.counit (R := k) x • a :=
  rfl

end CoalgebraAlgebra

section BialgebraEvalOne

variable [Semiring C] [Bialgebra k C] [Semiring A] [Algebra k A]

@[simp]
theorem convMul_apply_one (f g : C →ₗ[k] A) :
    convMul f g 1 = f 1 * g 1 := by
  simp [convMul_apply, Algebra.TensorProduct.one_def]

theorem convOne_apply_one :
    convOne (k := k) (C := C) (A := A) 1 = 1 := by
  simp

@[simp]
theorem convPow_apply_one (f : C →ₗ[k] A) (n : ℕ) :
    convPow f n 1 = f 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [convPow_succ, convMul_apply_one, ih, pow_succ]

/-- Evaluation at `1 : C` is a `k`-algebra homomorphism from the convolution algebra
`ConvHom k C A` to `A`. -/
def evalOneAlgHom : ConvHom k C A →ₐ[k] A where
  toFun f := f.ofConv 1
  map_one' := convOne_apply_one
  map_mul' f g := convMul_apply_one f.ofConv g.ofConv
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem evalOneAlgHom_apply (f : ConvHom k C A) :
    evalOneAlgHom f = f.ofConv 1 :=
  rfl

/-- Any convolution-invertible map `f : C →ₗ[k] A` sends `1` to a unit in `A`. -/
theorem isUnit_apply_one_of_isUnit_convHom {f : C →ₗ[k] A}
    (hf : IsUnit (WithConv.toConv f)) : IsUnit (f 1) :=
  hf.map (evalOneAlgHom (k := k) (C := C) (A := A))

end BialgebraEvalOne

section AugProjConv

variable {k' C' : Type*} [CommRing k'] [Ring C'] [Bialgebra k' C']

/-- The augmentation projection `augProjEnd k' C'` equals `id - η ∘ ε` in `C' →ₗ[k'] C'`. -/
theorem augProjEnd_eq_id_sub_convOne :
    augProjEnd k' C' = LinearMap.id - convOne (k := k') (C := C') (A := C') := by
  ext x
  simp [Algebra.algebraMap_eq_smul_one]

end AugProjConv

end ConvolutionAlgebra

/-! ### Section 2: Takeuchi's formula and convolution invertibility -/

section TakeuchiFormula

variable {k : Type u} {C : Type v} {A : Type w}
  [CommRing k] [Ring C] [Bialgebra k C] [Ring A] [Algebra k A]

/-- A linear map `f : C →ₗ[k] A` kills `1` if and only if it is invariant under precomposition
with the augmentation projection `augProjEnd k C`. -/
theorem comp_augProjEnd_eq_self_iff {f : C →ₗ[k] A} :
    f.comp (augProjEnd k C) = f ↔ f 1 = 0 := by
  constructor
  · intro h
    have h1 := LinearMap.congr_fun h 1
    simpa [augProjEnd_one] using h1.symm
  · intro h1
    ext x
    simp [h1]

/-- For two maps killing `1`, their convolution product factors through `reducedComul k C`. -/
theorem convMul_eq_reducedComul_of_map_one_eq_zero {f g : C →ₗ[k] A}
    (hf : f 1 = 0) (hg : g 1 = 0) :
    convMul f g = (LinearMap.mul' k A).comp ((TensorProduct.map f g).comp (reducedComul k C)) := by
  rw [reducedComul_eq_map_augProjEnd_comp_comul, convMul_def]
  congr 1
  rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp,
    comp_augProjEnd_eq_self_iff.mpr hf, comp_augProjEnd_eq_self_iff.mpr hg]

/-- Iterated application of `f : C →ₗ[k] A` followed by multiplication in `A`, defined on the
right-associated iterated tensor powers `iterTensor k C n`. -/
def iterMapMul (f : C →ₗ[k] A) : (n : ℕ) → iterTensor k C n →ₗ[k] A
  | 0 => f
  | n + 1 => (LinearMap.mul' k A).comp (TensorProduct.map f (iterMapMul f n))

/-- For any `f : C →ₗ[k] A` and `n : ℕ`, the `(n + 1)`-th convolution power of `f ∘ augProjEnd`
factors through the `n`-th iterated reduced comultiplication `iterReducedComul k C n`. -/
theorem convPow_comp_augProjEnd_eq_iterReducedComul (f : C →ₗ[k] A) :
    ∀ n : ℕ,
      convPow (f.comp (augProjEnd k C)) (n + 1) =
        (iterMapMul f n).comp (iterReducedComul k C n)
  | 0 => by
    rw [convPow_one]
    rfl
  | n + 1 => by
    have ih := convPow_comp_augProjEnd_eq_iterReducedComul f n
    have hf1 : (f.comp (augProjEnd k C)) 1 = 0 := by simp
    have hpow1 : convPow (f.comp (augProjEnd k C)) (n + 1) 1 = 0 := by
      rw [convPow_apply_one, hf1, zero_pow (Nat.succ_ne_zero n)]
    rw [convPow_succ', convMul_eq_reducedComul_of_map_one_eq_zero hf1 hpow1, ih]
    have hmap :
        (TensorProduct.map (f.comp (augProjEnd k C))
          ((iterMapMul f n).comp (iterReducedComul k C n))).comp (reducedComul k C) =
        (TensorProduct.map f (iterMapMul f n)).comp
          (((iterReducedComul k C n).lTensor C).comp (reducedComul k C)) := by
      rw [reducedComul_eq_map_augProjEnd_comp_comul, ← LinearMap.comp_assoc,
        ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, LinearMap.lTensor_def,
        ← TensorProduct.map_comp, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
        LinearMap.comp_assoc, augProjEnd_comp_augProjEnd, LinearMap.comp_id,
        LinearMap.comp_assoc, iterReducedComul_comp_augProjEnd]
    rw [hmap]
    rfl

/-- For `f : C →ₗ[k] A` with `f 1 = 0`, `convPow f (n + 1)` equals
`(iterMapMul f n).comp (iterReducedComul k C n)`. -/
theorem convPow_eq_iterMapMul_comp_iterReducedComul {f : C →ₗ[k] A} (hf : f 1 = 0) (n : ℕ) :
    convPow f (n + 1) = (iterMapMul f n).comp (iterReducedComul k C n) := by
  have h := convPow_comp_augProjEnd_eq_iterReducedComul f n
  rwa [comp_augProjEnd_eq_self_iff.mpr hf] at h

/-- Takeuchi's iterated reduced comultiplication identity for the augmentation projection:
`convPow (augProjEnd k C) (n + 1)` equals iterated multiplication composed with
`iterReducedComul k C n`. -/
theorem augProjPow_eq_iterReducedComul (n : ℕ) :
    convPow (augProjEnd k C) (n + 1) =
      (iterMapMul (LinearMap.id : C →ₗ[k] C) n).comp (iterReducedComul k C n) := by
  simpa using convPow_comp_augProjEnd_eq_iterReducedComul (LinearMap.id : C →ₗ[k] C) n

/-- For any connected filtration `F`, `F.fil n` lies in the kernel of `iterReducedComul k C n`. -/
theorem fil_le_ker_iterReducedComul (F : ConnectedFiltration k C) :
    ∀ n : ℕ, F.fil n ≤ LinearMap.ker (iterReducedComul k C n)
  | 0 => by
    rw [F.fil_zero, ker_iterReducedComul_zero]
  | n + 1 => by
    intro x hx
    rw [LinearMap.mem_ker]
    change ((iterReducedComul k C n).lTensor C) (reducedComul k C x) = 0
    rcases F.reducedComul_mem n x hx with ⟨t, ht⟩
    rw [← ht]
    have hall : ∀ u : ↥(F.fil n ⊓ kerCounit k C) ⊗[k] ↥(F.fil n ⊓ kerCounit k C),
        (iterReducedComul k C n).lTensor C
          (TensorProduct.map (F.fil n ⊓ kerCounit k C).subtype
            (F.fil n ⊓ kerCounit k C).subtype u) = 0 := by
      intro u
      induction u with
      | tmul a b =>
        have hb : iterReducedComul k C n b.val = 0 :=
          fil_le_ker_iterReducedComul F n b.property.1
        simp [hb]
      | add u₁ u₂ hu₁ hu₂ =>
        rw [map_add, map_add, hu₁, hu₂, add_zero]
    exact hall t

/-- If `f : C →ₗ[k] A` satisfies `f 1 = 0`, then `convPow f (n + 1)` vanishes on `F.fil n`. -/
theorem convPow_succ_eq_zero_of_mem_fil (F : ConnectedFiltration k C) {f : C →ₗ[k] A}
    (hf : f 1 = 0) {n : ℕ} {x : C} (hx : x ∈ F.fil n) :
    convPow f (n + 1) x = 0 := by
  rw [convPow_eq_iterMapMul_comp_iterReducedComul hf n, LinearMap.comp_apply]
  have hker : iterReducedComul k C n x = 0 := fil_le_ker_iterReducedComul F n hx
  rw [hker, map_zero]

/-- If `f : C →ₗ[k] A` satisfies `f 1 = 0`, then for all `n ≥ 1`, `convPow f n` vanishes on
`F.fil (n - 1)`. -/
theorem convPow_eq_zero_of_mem_fil (F : ConnectedFiltration k C) {f : C →ₗ[k] A}
    (hf : f 1 = 0) {n : ℕ} (hn : 1 ≤ n) {x : C} (hx : x ∈ F.fil (n - 1)) :
    convPow f n x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact convPow_succ_eq_zero_of_mem_fil F hf hx

/-- If `f 1 = 0` and `x ∈ F.fil d`, then `convPow f n x = 0` for all `n > d`. -/
theorem convPow_eq_zero_of_gt (F : ConnectedFiltration k C) {f : C →ₗ[k] A}
    (hf : f 1 = 0) {d n : ℕ} {x : C} (hx : x ∈ F.fil d) (hn : d < n) :
    convPow f n x = 0 :=
  convPow_eq_zero_of_mem_fil F hf (by omega) (F.mono (by omega) hx)

/-- For any connected filtration `F`, `Coalgebra.comul` preserves `F.fil N` in the sense that
`Δ(F.fil N) ⊆ submoduleTensor (F.fil N) (F.fil N)`. -/
theorem comul_mem_submoduleTensor_fil (F : ConnectedFiltration k C) :
    ∀ N : ℕ, ∀ x ∈ F.fil N,
      Coalgebra.comul (R := k) x ∈ submoduleTensor (F.fil N) (F.fil N)
  | 0, x, hx => by
    rw [F.fil_zero] at hx
    rcases hx with ⟨r, rfl⟩
    have h1 : (1 : C) ∈ F.fil 0 := by
      rw [F.fil_zero]
      exact ⟨1, by simp⟩
    have hcomul : Coalgebra.comul (R := k) (Algebra.linearMap k C r) =
        r • ((1 : C) ⊗ₜ[k] (1 : C)) := by
      simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
    rw [hcomul]
    exact Submodule.smul_mem _ r (tmul_mem_submoduleTensor h1 h1)
  | m + 1, x, hx => by
    have h1 : (1 : C) ∈ F.fil (m + 1) := by
      refine F.mono (Nat.zero_le (m + 1)) ?_
      rw [F.fil_zero]
      exact ⟨1, by simp⟩
    have hred : reducedComul k C x ∈ submoduleTensor (F.fil (m + 1)) (F.fil (m + 1)) := by
      have hle :
          submoduleTensor (F.fil m ⊓ kerCounit k C) (F.fil m ⊓ kerCounit k C) ≤
          submoduleTensor (F.fil (m + 1)) (F.fil (m + 1)) :=
        submoduleTensor_mono
          (inf_le_left.trans (F.mono (Nat.le_succ m)))
          (inf_le_left.trans (F.mono (Nat.le_succ m)))
      exact hle (F.reducedComul_mem m x hx)
    have hEq :
        Coalgebra.comul (R := k) x =
          reducedComul k C x + x ⊗ₜ[k] (1 : C) + (1 : C) ⊗ₜ[k] x -
            Coalgebra.counit (R := k) x • ((1 : C) ⊗ₜ[k] (1 : C)) := by
      rw [reducedComul_apply]
      abel
    rw [hEq]
    refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hred ?_) ?_) ?_
    · exact tmul_mem_submoduleTensor hx h1
    · exact tmul_mem_submoduleTensor h1 hx
    · exact Submodule.smul_mem _ _ (tmul_mem_submoduleTensor h1 h1)

/-- If two linear maps agree on `F.fil N`, then right convolution with them agrees on `F.fil N`. -/
theorem convMul_congr_right_of_eqOn_fil (F : ConnectedFiltration k C) {N : ℕ}
    {q h₁ h₂ : C →ₗ[k] A} (heq : ∀ y ∈ F.fil N, h₁ y = h₂ y)
    {x : C} (hx : x ∈ F.fil N) :
    convMul q h₁ x = convMul q h₂ x := by
  rcases comul_mem_submoduleTensor_fil F N x hx with ⟨t, ht⟩
  rw [convMul_apply, convMul_apply, ← ht]
  clear ht
  induction t with
  | tmul a b =>
    simp [heq b.val b.property]
  | add t₁ t₂ ht₁ ht₂ =>
    simp only [map_add] at ht₁ ht₂ ⊢
    rw [ht₁, ht₂]

/-- If two linear maps agree on `F.fil N`, then left convolution with them agrees on `F.fil N`. -/
theorem convMul_congr_left_of_eqOn_fil (F : ConnectedFiltration k C) {N : ℕ}
    {h₁ h₂ q : C →ₗ[k] A} (heq : ∀ y ∈ F.fil N, h₁ y = h₂ y)
    {x : C} (hx : x ∈ F.fil N) :
    convMul h₁ q x = convMul h₂ q x := by
  rcases comul_mem_submoduleTensor_fil F N x hx with ⟨t, ht⟩
  rw [convMul_apply, convMul_apply, ← ht]
  clear ht
  induction t with
  | tmul a b =>
    simp [heq a.val a.property]
  | add t₁ t₂ ht₁ ht₂ =>
    simp only [map_add] at ht₁ ht₂ ⊢
    rw [ht₁, ht₂]

/-- Pointwise evaluation of the Takeuchi Neumann series `∑_{n ≥ 0} (-1)^n g^{* n}` on a
connected-filtered bialgebra. -/
def neumannSeriesFun (F : ConnectedFiltration k C) (g : C →ₗ[k] A) (x : C) : A :=
  let d := Classical.choose (F.exists_mem x)
  ∑ n ∈ Finset.range (d + 1), (-1 : k) ^ n • convPow g n x

private theorem sum_range_eq_of_mem_fil (F : ConnectedFiltration k C) {g : C →ₗ[k] A}
    (hg : g 1 = 0) {d₁ d₂ : ℕ} {x : C} (hx : x ∈ F.fil d₁) (hle : d₁ ≤ d₂) :
    ∑ n ∈ Finset.range (d₁ + 1), (-1 : k) ^ n • convPow g n x =
      ∑ n ∈ Finset.range (d₂ + 1), (-1 : k) ^ n • convPow g n x := by
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_
  rw [Finset.mem_range] at hn
  rw [convPow_eq_zero_of_gt F hg hx (by omega), smul_zero]

/-- On any `x ∈ F.fil d`, `neumannSeriesFun F g x` equals the finite partial sum up to `d`. -/
theorem neumannSeriesFun_eq_sum (F : ConnectedFiltration k C) {g : C →ₗ[k] A}
    (hg : g 1 = 0) {d : ℕ} {x : C} (hx : x ∈ F.fil d) :
    neumannSeriesFun F g x =
      ∑ n ∈ Finset.range (d + 1), (-1 : k) ^ n • convPow g n x := by
  dsimp only [neumannSeriesFun]
  set d₀ := Classical.choose (F.exists_mem x)
  have hd₀ : x ∈ F.fil d₀ := Classical.choose_spec (F.exists_mem x)
  have h1 := sum_range_eq_of_mem_fil F hg hd₀ (le_max_left d₀ d)
  have h2 := sum_range_eq_of_mem_fil F hg hx (le_max_right d₀ d)
  exact h1.trans h2.symm

/-- The Takeuchi Neumann series `∑_{n ≥ 0} (-1)^n g^{* n}` as a `k`-linear map `C →ₗ[k] A`,
defined for any `g : C →ₗ[k] A` with `g 1 = 0`. -/
def neumannSeries (F : ConnectedFiltration k C) (g : C →ₗ[k] A) (hg : g 1 = 0) : C →ₗ[k] A where
  toFun := neumannSeriesFun F g
  map_add' x y := by
    obtain ⟨d₁, hx⟩ := F.exists_mem x
    obtain ⟨d₂, hy⟩ := F.exists_mem y
    set d := max d₁ d₂
    have hxd : x ∈ F.fil d := F.mono (le_max_left d₁ d₂) hx
    have hyd : y ∈ F.fil d := F.mono (le_max_right d₁ d₂) hy
    have hxyd : x + y ∈ F.fil d := (F.fil d).add_mem hxd hyd
    rw [neumannSeriesFun_eq_sum F hg hxyd, neumannSeriesFun_eq_sum F hg hxd,
      neumannSeriesFun_eq_sum F hg hyd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_add, smul_add]
  map_smul' r x := by
    obtain ⟨d, hx⟩ := F.exists_mem x
    have hrx : r • x ∈ F.fil d := (F.fil d).smul_mem r hx
    rw [RingHom.id_apply, neumannSeriesFun_eq_sum F hg hrx, neumannSeriesFun_eq_sum F hg hx,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, smul_comm]

theorem neumannSeries_apply_of_mem_fil (F : ConnectedFiltration k C) {g : C →ₗ[k] A}
    (hg : g 1 = 0) {d : ℕ} {x : C} (hx : x ∈ F.fil d) :
    neumannSeries F g hg x =
      ∑ n ∈ Finset.range (d + 1), (-1 : k) ^ n • convPow g n x :=
  neumannSeriesFun_eq_sum F hg hx

/-- Finite telescoping identity `(1 + G) * ∑_{n ≤ N} (-1)^n G^n = 1 - (-1)^{N+1} G^{N+1}`
in any `k`-algebra. -/
private theorem one_add_mul_alternating_sum {R : Type*} [Ring R] [Algebra k R] (G : R) :
    ∀ N : ℕ,
      (1 + G) * (∑ n ∈ Finset.range (N + 1), (-1 : k) ^ n • G ^ n) =
        1 - (-1 : k) ^ (N + 1) • G ^ (N + 1)
  | 0 => by
    simp [sub_eq_add_neg]
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_add_mul_alternating_sum G N]
    have hstep :
        (1 + G) * ((-1 : k) ^ (N + 1) • G ^ (N + 1)) =
          (-1 : k) ^ (N + 1) • G ^ (N + 1) - (-1 : k) ^ (N + 2) • G ^ (N + 2) := by
      rw [add_mul, one_mul, mul_smul_comm, ← pow_succ', pow_succ (-1 : k) (N + 1),
        mul_neg_one, neg_smul, sub_neg_eq_add]
    rw [hstep]
    abel

/-- Finite telescoping identity `(∑_{n ≤ N} (-1)^n G^n) * (1 + G) = 1 - (-1)^{N+1} G^{N+1}`
in any `k`-algebra. -/
private theorem alternating_sum_mul_one_add {R : Type*} [Ring R] [Algebra k R] (G : R) :
    ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1), (-1 : k) ^ n • G ^ n) * (1 + G) =
        1 - (-1 : k) ^ (N + 1) • G ^ (N + 1)
  | 0 => by
    simp [sub_eq_add_neg]
  | N + 1 => by
    rw [Finset.sum_range_succ, add_mul, alternating_sum_mul_one_add G N]
    have hstep :
        ((-1 : k) ^ (N + 1) • G ^ (N + 1)) * (1 + G) =
          (-1 : k) ^ (N + 1) • G ^ (N + 1) - (-1 : k) ^ (N + 2) • G ^ (N + 2) := by
      rw [mul_add, mul_one, smul_mul_assoc, ← pow_succ, pow_succ (-1 : k) (N + 1),
        mul_neg_one, neg_smul, sub_neg_eq_add]
    rw [hstep]
    abel

private theorem ofConv_alternating_sum (g : C →ₗ[k] A) :
    ∀ (m : ℕ) (y : C),
      (∑ n ∈ Finset.range m, (-1 : k) ^ n • (WithConv.toConv g) ^ n).ofConv y =
        ∑ n ∈ Finset.range m, (-1 : k) ^ n • convPow g n y
  | 0, _ => by simp
  | m + 1, y => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    change (∑ n ∈ Finset.range m, (-1 : k) ^ n • (WithConv.toConv g) ^ n).ofConv y +
        (-1 : k) ^ m • convPow g m y = _
    rw [ofConv_alternating_sum g m y]

/-- Right inverse identity for the Takeuchi Neumann series:
`(1 + g) * neumannSeries F g hg = 1` in `ConvHom k C A`. -/
theorem one_add_convMul_neumannSeries (F : ConnectedFiltration k C) {g : C →ₗ[k] A}
    (hg : g 1 = 0) :
    (1 + WithConv.toConv g) * WithConv.toConv (neumannSeries F g hg) = 1 := by
  apply WithConv.ext
  ext x
  obtain ⟨N, hx⟩ := F.exists_mem x
  let G : ConvHom k C A := WithConv.toConv g
  let S : ConvHom k C A := ∑ n ∈ Finset.range (N + 1), (-1 : k) ^ n • G ^ n
  have heq : ∀ y ∈ F.fil N, neumannSeries F g hg y = S.ofConv y := fun y hy => by
    rw [neumannSeries_apply_of_mem_fil F hg hy, ofConv_alternating_sum g (N + 1) y]
  change convMul (1 + G).ofConv (neumannSeries F g hg) x = convOne x
  rw [convMul_congr_right_of_eqOn_fil F heq hx]
  change ((1 + G) * S).ofConv x = (1 : ConvHom k C A).ofConv x
  rw [one_add_mul_alternating_sum G N]
  change (1 : ConvHom k C A).ofConv x - (-1 : k) ^ (N + 1) • convPow g (N + 1) x =
    (1 : ConvHom k C A).ofConv x
  rw [convPow_succ_eq_zero_of_mem_fil F hg hx, smul_zero, sub_zero]

/-- Left inverse identity for the Takeuchi Neumann series:
`neumannSeries F g hg * (1 + g) = 1` in `ConvHom k C A`. -/
theorem neumannSeries_convMul_one_add (F : ConnectedFiltration k C) {g : C →ₗ[k] A}
    (hg : g 1 = 0) :
    WithConv.toConv (neumannSeries F g hg) * (1 + WithConv.toConv g) = 1 := by
  apply WithConv.ext
  ext x
  obtain ⟨N, hx⟩ := F.exists_mem x
  let G : ConvHom k C A := WithConv.toConv g
  let S : ConvHom k C A := ∑ n ∈ Finset.range (N + 1), (-1 : k) ^ n • G ^ n
  have heq : ∀ y ∈ F.fil N, neumannSeries F g hg y = S.ofConv y := fun y hy => by
    rw [neumannSeries_apply_of_mem_fil F hg hy, ofConv_alternating_sum g (N + 1) y]
  change convMul (neumannSeries F g hg) (1 + G).ofConv x = convOne x
  rw [convMul_congr_left_of_eqOn_fil F heq hx]
  change (S * (1 + G)).ofConv x = (1 : ConvHom k C A).ofConv x
  rw [alternating_sum_mul_one_add G N]
  change (1 : ConvHom k C A).ofConv x - (-1 : k) ^ (N + 1) • convPow g (N + 1) x =
    (1 : ConvHom k C A).ofConv x
  rw [convPow_succ_eq_zero_of_mem_fil F hg hx, smul_zero, sub_zero]

/-- The explicit Takeuchi convolution inverse of `f : C →ₗ[k] A` when `f 1` is a unit in `A`:
`convInv F f hu = (∑_{n ≥ 0} (-1)^n (f(1)⁻¹ · (f - f(1)ε))^{* n}) * (f(1)⁻¹ ε)`. -/
def convInv (F : ConnectedFiltration k C) (f : C →ₗ[k] A) (hu : IsUnit (f 1)) : C →ₗ[k] A :=
  let u : Aˣ := hu.unit
  let uInv : C →ₗ[k] A := counitRightLin (k := k) (C := C) (↑u⁻¹ : A)
  let g : C →ₗ[k] A := convMul uInv f - convOne
  have hg : g 1 = 0 := by
    change convMul uInv f 1 - convOne 1 = 0
    rw [convMul_counitRightLin_left, convOne_apply_one, ← hu.unit_spec, Units.inv_mul, sub_self]
  convMul (neumannSeries F g hg) uInv

/-- Left convolution-inverse identity for `convInv`. -/
theorem convInv_convMul (F : ConnectedFiltration k C) (f : C →ₗ[k] A) (hu : IsUnit (f 1)) :
    WithConv.toConv (convInv F f hu) * WithConv.toConv f = 1 := by
  let u : Aˣ := hu.unit
  let uInv : C →ₗ[k] A := counitRightLin (k := k) (C := C) (↑u⁻¹ : A)
  let g : C →ₗ[k] A := convMul uInv f - convOne
  have hg : g 1 = 0 := by
    change convMul uInv f 1 - convOne 1 = 0
    rw [convMul_counitRightLin_left, convOne_apply_one, ← hu.unit_spec, Units.inv_mul, sub_self]
  have h1g : 1 + WithConv.toConv g = WithConv.toConv uInv * WithConv.toConv f := by
    change 1 + (WithConv.toConv uInv * WithConv.toConv f - 1) = _
    abel
  change (WithConv.toConv (neumannSeries F g hg) * WithConv.toConv uInv) * WithConv.toConv f = 1
  rw [mul_assoc, ← h1g]
  exact neumannSeries_convMul_one_add F hg

/-- Right convolution-inverse identity for `convInv`. -/
theorem convMul_convInv (F : ConnectedFiltration k C) (f : C →ₗ[k] A) (hu : IsUnit (f 1)) :
    WithConv.toConv f * WithConv.toConv (convInv F f hu) = 1 := by
  let u : Aˣ := hu.unit
  let uMap : ConvHom k C A := counitRightAlgHom (k := k) (C := C) (u : A)
  let uInv : C →ₗ[k] A := counitRightLin (k := k) (C := C) (↑u⁻¹ : A)
  let uInvMap : ConvHom k C A := counitRightAlgHom (k := k) (C := C) (↑u⁻¹ : A)
  let g : C →ₗ[k] A := convMul uInv f - convOne
  have hg : g 1 = 0 := by
    change convMul uInv f 1 - convOne 1 = 0
    rw [convMul_counitRightLin_left, convOne_apply_one, ← hu.unit_spec, Units.inv_mul, sub_self]
  have huuInv : uMap * uInvMap = 1 := by
    dsimp only [uMap, uInvMap]
    rw [← map_mul, Units.mul_inv, map_one]
  have h1g : 1 + WithConv.toConv g = uInvMap * WithConv.toConv f := by
    change 1 + (uInvMap * WithConv.toConv f - 1) = _
    abel
  have hmul : WithConv.toConv f * WithConv.toConv (neumannSeries F g hg) = uMap := by
    calc
      WithConv.toConv f * WithConv.toConv (neumannSeries F g hg)
          = (uMap * uInvMap) * (WithConv.toConv f * WithConv.toConv (neumannSeries F g hg)) := by
            rw [huuInv, one_mul]
      _ = uMap * ((uInvMap * WithConv.toConv f) * WithConv.toConv (neumannSeries F g hg)) := by
            simp only [mul_assoc]
      _ = uMap * ((1 + WithConv.toConv g) * WithConv.toConv (neumannSeries F g hg)) := by
            rw [h1g]
      _ = uMap := by
            rw [one_add_convMul_neumannSeries F hg, mul_one]
  change WithConv.toConv f * (WithConv.toConv (neumannSeries F g hg) * uInvMap) = 1
  rw [← mul_assoc, hmul, huuInv]

/-- **Takeuchi's Lemma**: on a connected-filtered bialgebra `C`, any `k`-linear map `f : C →ₗ[k] A`
whose value `f 1` is a unit in `A` is a unit in the convolution algebra `ConvHom k C A`. -/
theorem convInv_of_isUnit_one (F : ConnectedFiltration k C) (f : C →ₗ[k] A)
    (hu : IsUnit (f 1)) : IsUnit (WithConv.toConv f) :=
  ⟨⟨WithConv.toConv f, WithConv.toConv (convInv F f hu),
      convMul_convInv F f hu, convInv_convMul F f hu⟩, rfl⟩

/-- **Takeuchi's Criterion**: on a connected-filtered bialgebra `C`, a `k`-linear map
`f : C →ₗ[k] A` is convolution-invertible if and only if `f 1` is a unit in `A`. -/
theorem isUnit_convHom_iff (F : ConnectedFiltration k C) (f : C →ₗ[k] A) :
    IsUnit (WithConv.toConv f) ↔ IsUnit (f 1) :=
  ⟨isUnit_apply_one_of_isUnit_convHom, convInv_of_isUnit_one F f⟩

/-- Conilpotent form of Takeuchi's Criterion. -/
theorem IsConilpotent.isUnit_convHom_iff (hC : IsConilpotent k C) (f : C →ₗ[k] A) :
    IsUnit (WithConv.toConv f) ↔ IsUnit (f 1) :=
  ConilpotentAntipode.isUnit_convHom_iff hC.connectedFiltration f

end TakeuchiFormula

/-! ### Section 3: Automatic antipode and universal Hopf algebra identities -/

section AutomaticAntipode

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Bialgebra k H]

/-- The canonical Takeuchi antipode `S = ∑_{n ≥ 0} (-1)^n (id - η ∘ ε)^{* n}` on any
connected-filtered bialgebra `H`. -/
def takeuchiAntipode (F : ConnectedFiltration k H) : H →ₗ[k] H :=
  neumannSeries F (augProjEnd k H) augProjEnd_one

/-- Explicit pointwise Takeuchi alternating sum formula for `takeuchiAntipode F` on `F.fil d`. -/
theorem takeuchiAntipode_apply_of_mem_fil (F : ConnectedFiltration k H) {d : ℕ} {x : H}
    (hx : x ∈ F.fil d) :
    takeuchiAntipode F x =
      ∑ n ∈ Finset.range (d + 1), (-1 : k) ^ n • convPow (augProjEnd k H) n x :=
  neumannSeries_apply_of_mem_fil F augProjEnd_one hx

/-- Left convolution-inverse identity for `takeuchiAntipode`. -/
theorem takeuchiAntipode_convMul_id (F : ConnectedFiltration k H) :
    WithConv.toConv (takeuchiAntipode F) * WithConv.toConv (LinearMap.id : H →ₗ[k] H) = 1 := by
  have hid : (1 : ConvHom k H H) + WithConv.toConv (augProjEnd k H) =
      WithConv.toConv (LinearMap.id : H →ₗ[k] H) := by
    apply WithConv.ext
    rw [augProjEnd_eq_id_sub_convOne]
    change convOne + (LinearMap.id - convOne) = LinearMap.id
    abel
  rw [← hid]
  exact neumannSeries_convMul_one_add F augProjEnd_one

/-- Right convolution-inverse identity for `takeuchiAntipode`. -/
theorem id_convMul_takeuchiAntipode (F : ConnectedFiltration k H) :
    WithConv.toConv (LinearMap.id : H →ₗ[k] H) * WithConv.toConv (takeuchiAntipode F) = 1 := by
  have hid : (1 : ConvHom k H H) + WithConv.toConv (augProjEnd k H) =
      WithConv.toConv (LinearMap.id : H →ₗ[k] H) := by
    apply WithConv.ext
    rw [augProjEnd_eq_id_sub_convOne]
    change convOne + (LinearMap.id - convOne) = LinearMap.id
    abel
  rw [← hid]
  exact one_add_convMul_neumannSeries F augProjEnd_one

/-- `takeuchiAntipode F` agrees with `convInv F LinearMap.id isUnit_one`. -/
theorem takeuchiAntipode_eq_convInv (F : ConnectedFiltration k H) :
    takeuchiAntipode F = convInv F (LinearMap.id : H →ₗ[k] H) isUnit_one :=
  WithConv.toConv_injective <|
    left_inv_eq_right_inv (takeuchiAntipode_convMul_id F)
      (convMul_convInv F (LinearMap.id : H →ₗ[k] H) isUnit_one)

/-- **Automatic Hopf algebra theorem**: every connected-filtered bialgebra over a commutative ring
automatically carries a `HopfAlgebra` structure with antipode `takeuchiAntipode F`. -/
@[instance_reducible]
def conilpotentHopfAlgebra (F : ConnectedFiltration k H) : HopfAlgebra k H :=
  HopfAlgebra.ofConvInverse (takeuchiAntipode F)
    (takeuchiAntipode_convMul_id F)
    (id_convMul_takeuchiAntipode F)

/-- Every conilpotent bialgebra automatically carries a `HopfAlgebra` structure. -/
@[instance_reducible]
def IsConilpotent.hopfAlgebra (hH : IsConilpotent k H) : HopfAlgebra k H :=
  conilpotentHopfAlgebra hH.connectedFiltration

end AutomaticAntipode

section UniversalHopfIdentities

variable {k : Type u} [CommSemiring k]

/-- **Uniqueness of antipode**: any left convolution inverse of `id` equals any right convolution
inverse of `id` in `ConvHom k H H`. -/
theorem antipode_unique {H : Type v} [Semiring H] [Bialgebra k H] {S₁ S₂ : H →ₗ[k] H}
    (h₁ : WithConv.toConv S₁ * WithConv.toConv (LinearMap.id : H →ₗ[k] H) = 1)
    (h₂ : WithConv.toConv (LinearMap.id : H →ₗ[k] H) * WithConv.toConv S₂ = 1) :
    S₁ = S₂ :=
  WithConv.toConv_injective (left_inv_eq_right_inv h₁ h₂)

/-- On any Hopf algebra carrying a connected filtration, its antipode necessarily equals
`takeuchiAntipode F`. -/
theorem antipode_eq_takeuchiAntipode {k' H' : Type*} [CommRing k'] [Ring H'] [HopfAlgebra k' H']
    (F : ConnectedFiltration k' H') :
    HopfAlgebra.antipode k' (A := H') = takeuchiAntipode F :=
  antipode_unique LinearMap.antipode_mul_id (id_convMul_takeuchiAntipode F)

/-- Every bialgebra homomorphism between Hopf algebras automatically commutes with the antipode. -/
theorem bialgHom_comp_antipode {H H' : Type*} [Semiring H] [Semiring H']
    [HopfAlgebra k H] [HopfAlgebra k H'] (f : H →ₐc[k] H') :
    f.toLinearMap.comp (HopfAlgebra.antipode k) =
      (HopfAlgebra.antipode k).comp f.toLinearMap := by
  apply WithConv.toConv_injective
  have hleft :
      WithConv.toConv ((HopfAlgebra.antipode k).comp f.toLinearMap) *
        WithConv.toConv f.toLinearMap = 1 := by
    have h := congr_arg (f.toCoalgHom.convPrecomp (A := H'))
      (LinearMap.antipode_mul_id (R := k) (C := H'))
    rw [map_mul, map_one] at h
    change WithConv.toConv ((HopfAlgebra.antipode k).comp f.toLinearMap) *
      WithConv.toConv ((LinearMap.id : H' →ₗ[k] H').comp f.toLinearMap) = 1 at h
    rwa [LinearMap.id_comp] at h
  have hright :
      WithConv.toConv f.toLinearMap *
        WithConv.toConv (f.toLinearMap.comp (HopfAlgebra.antipode k)) = 1 := by
    have h := congr_arg (f.toAlgHom.convPostcomp (C := H))
      (LinearMap.id_mul_antipode (R := k) (C := H))
    rw [map_mul, map_one] at h
    change WithConv.toConv (f.toLinearMap.comp (LinearMap.id : H →ₗ[k] H)) *
      WithConv.toConv (f.toLinearMap.comp (HopfAlgebra.antipode k)) = 1 at h
    rwa [LinearMap.comp_id] at h
  exact (left_inv_eq_right_inv hleft hright).symm

/-- Pointwise form of `bialgHom_comp_antipode`: `f (S x) = S (f x)`. -/
theorem bialgHom_antipode {H H' : Type*} [Semiring H] [Semiring H']
    [HopfAlgebra k H] [HopfAlgebra k H'] (f : H →ₐc[k] H') (x : H) :
    f (HopfAlgebra.antipode k x) = HopfAlgebra.antipode k (f x) :=
  LinearMap.congr_fun (bialgHom_comp_antipode f) x

variable {H : Type v} [Semiring H] [HopfAlgebra k H]

/-- The antipode fixes `1`. -/
theorem antipode_one : HopfAlgebra.antipode k (1 : H) = 1 :=
  HopfAlgebra.antipode_one

/-- The antipode preserves the counit: `ε ∘ S = ε`. -/
theorem counit_antipode :
    (Coalgebra.counit (R := k) (A := H)).comp (HopfAlgebra.antipode k) =
      Coalgebra.counit (R := k) (A := H) :=
  HopfAlgebra.counit_comp_antipode

/-- Anti-multiplicativity of the antipode: `S (x * y) = S y * S x`. -/
theorem antipode_mul_anti (x y : H) :
    HopfAlgebra.antipode k (x * y) = HopfAlgebra.antipode k y * HopfAlgebra.antipode k x :=
  HopfAlgebra.antipode_mul_antidistrib x y

/-- Anti-comultiplicativity of the antipode (linear-map form):
`Δ ∘ S = swap ∘ (S ⊗ S) ∘ Δ`. -/
theorem comul_comp_antipode :
    (Coalgebra.comul (R := k) (A := H)).comp (HopfAlgebra.antipode k) =
      (TensorProduct.comm k H H).toLinearMap.comp
        ((TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)).comp
          (Coalgebra.comul (R := k) (A := H))) := by
  let S : H →ₗ[k] H := HopfAlgebra.antipode k
  let Δ : H →ₗ[k] H ⊗[k] H := Coalgebra.comul (R := k)
  let F : H →ₗ[k] H ⊗[k] H := Δ.comp S
  let G : H →ₗ[k] H ⊗[k] H :=
    (TensorProduct.comm k H H).toLinearMap.comp ((TensorProduct.map S S).comp Δ)
  have hright : WithConv.toConv Δ * WithConv.toConv F = 1 :=
    LinearMap.comul_right_inv
  have hleft : WithConv.toConv G * WithConv.toConv Δ = 1 := by
    apply WithConv.ext
    change (LinearMap.mul' k (H ⊗[k] H)).comp ((TensorProduct.map G Δ).comp Δ) =
      (Algebra.linearMap k (H ⊗[k] H)).comp Coalgebra.counit
    let Φ : (H ⊗[k] H) ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
      (LinearMap.mul' k (H ⊗[k] H)).comp
        (TensorProduct.map
          ((TensorProduct.comm k H H).toLinearMap.comp (TensorProduct.map S S))
          LinearMap.id)
    have hGD :
        (LinearMap.mul' k (H ⊗[k] H)).comp ((TensorProduct.map G Δ).comp Δ) =
        Φ.comp ((TensorProduct.map Δ Δ).comp Δ) := by
      have hmap :
          TensorProduct.map G Δ =
          (TensorProduct.map
            ((TensorProduct.comm k H H).toLinearMap.comp (TensorProduct.map S S))
            LinearMap.id).comp (TensorProduct.map Δ Δ) := by
        rw [← TensorProduct.map_comp, LinearMap.id_comp]
        rfl
      rw [hmap]
      simp only [LinearMap.comp_assoc, Φ]
    let α : H ⊗[k] (H ⊗[k] (H ⊗[k] H)) →ₗ[k] (H ⊗[k] H) ⊗[k] (H ⊗[k] H) :=
      (TensorProduct.assoc k H H (H ⊗[k] H)).symm.toLinearMap
    let ψ : H ⊗[k] ((H ⊗[k] H) ⊗[k] H) →ₗ[k] (H ⊗[k] H) ⊗[k] (H ⊗[k] H) :=
      α.comp ((TensorProduct.assoc k H H H).toLinearMap.lTensor H)
    have hcoassoc4 :
        (TensorProduct.map Δ Δ).comp Δ =
        ψ.comp ((((Δ.rTensor H).comp Δ).lTensor H).comp Δ) := by
      have h1 :
          (TensorProduct.map Δ Δ).comp Δ =
          (Δ.lTensor (H ⊗[k] H)).comp ((Δ.rTensor H).comp Δ) := by
        rw [← LinearMap.comp_assoc, LinearMap.lTensor_def, LinearMap.rTensor_def,
          ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
      have h2 :
          (Δ.rTensor H).comp Δ =
          (TensorProduct.assoc k H H H).symm.toLinearMap.comp ((Δ.lTensor H).comp Δ) := by
        have hc := congr_arg ((TensorProduct.assoc k H H H).symm.toLinearMap.comp)
          (Coalgebra.coassoc (R := k) (A := H))
        simpa [← LinearMap.comp_assoc] using hc
      have hnat :
          (Δ.lTensor (H ⊗[k] H)).comp (TensorProduct.assoc k H H H).symm.toLinearMap =
          α.comp ((Δ.lTensor H).lTensor H) := by
        apply TensorProduct.ext'
        intro a u
        induction u with
        | tmul b c =>
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul, α]
        | add u₁ u₂ hu₁ hu₂ =>
          simp [tmul_add, map_add, hu₁, hu₂]
      calc
        (TensorProduct.map Δ Δ).comp Δ
            = (Δ.lTensor (H ⊗[k] H)).comp ((Δ.rTensor H).comp Δ) := h1
        _ = ((Δ.lTensor (H ⊗[k] H)).comp (TensorProduct.assoc k H H H).symm.toLinearMap).comp
              ((Δ.lTensor H).comp Δ) := by
            rw [h2, LinearMap.comp_assoc]
        _ = α.comp ((((Δ.lTensor H).comp Δ).lTensor H).comp Δ) := by
            rw [hnat, LinearMap.comp_assoc]
            congr 1
            rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp]
        _ = α.comp (((((TensorProduct.assoc k H H H).toLinearMap.comp
              ((Δ.rTensor H).comp Δ))).lTensor H).comp Δ) := by
            rw [← Coalgebra.coassoc]
        _ = ψ.comp ((((Δ.rTensor H).comp Δ).lTensor H).comp Δ) := by
            simp only [LinearMap.lTensor_comp, LinearMap.comp_assoc, ψ]
    let μS : H ⊗[k] H →ₗ[k] H := (LinearMap.mul' k H).comp (S.rTensor H)
    let θ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
      (TensorProduct.map LinearMap.id μS).comp
        ((TensorProduct.assoc k H H H).toLinearMap.comp
          (((TensorProduct.comm k H H).toLinearMap.rTensor H).comp
            (TensorProduct.assoc k H H H).symm.toLinearMap))
    have hΦψ :
        Φ.comp ψ = θ.comp ((μS.rTensor H).lTensor H) := by
      apply TensorProduct.ext'
      intro a u
      induction u with
      | tmul bc d =>
        induction bc with
        | tmul b c =>
          simp [Φ, ψ, α, θ, μS]
        | add x y hx hy =>
          simp [add_tmul, tmul_add, map_add, hx, hy]
      | add u₁ u₂ hu₁ hu₂ =>
        simp [tmul_add, map_add, hu₁, hu₂]
    have hmid :
        (μS.rTensor H).comp ((Δ.rTensor H).comp Δ) = TensorProduct.mk k H H 1 := by
      calc
        (μS.rTensor H).comp ((Δ.rTensor H).comp Δ)
            = ((μS.comp Δ).rTensor H).comp Δ := by
              rw [← LinearMap.comp_assoc, ← LinearMap.rTensor_comp]
        _ = (((Algebra.linearMap k H).comp Coalgebra.counit).rTensor H).comp Δ := by
              rw [show μS.comp Δ = (Algebra.linearMap k H).comp Coalgebra.counit from
                HopfAlgebra.mul_antipode_rTensor_comul]
        _ = ((Algebra.linearMap k H).rTensor H).comp
              (((Coalgebra.counit (R := k) (A := H)).rTensor H).comp Δ) := by
              rw [LinearMap.rTensor_comp, LinearMap.comp_assoc]
        _ = ((Algebra.linearMap k H).rTensor H).comp (TensorProduct.lid k H).symm.toLinearMap := by
              have hc :
                  ((Coalgebra.counit (R := k) (A := H)).rTensor H).comp Δ =
                    (TensorProduct.lid k H).symm.toLinearMap := by
                ext x
                exact (TensorProduct.lid k H).injective (by simp [Δ])
              rw [hc]
        _ = TensorProduct.mk k H H 1 := by
              ext x
              simp
    have hθmk :
        θ.comp ((TensorProduct.mk k H H 1).lTensor H) =
          (TensorProduct.mk k H H 1).comp μS := by
      apply TensorProduct.ext'
      intro a d
      simp [θ, μS]
    have hmkη :
        (TensorProduct.mk k H H 1).comp (Algebra.linearMap k H) =
          Algebra.linearMap k (H ⊗[k] H) := by
      ext
      simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
    have hL :
        ((μS.rTensor H).lTensor H).comp (((Δ.rTensor H).comp Δ).lTensor H) =
          (TensorProduct.mk k H H 1).lTensor H := by
      rw [← LinearMap.lTensor_comp, hmid]
    calc
      (LinearMap.mul' k (H ⊗[k] H)).comp ((TensorProduct.map G Δ).comp Δ)
          = (Φ.comp ψ).comp ((((Δ.rTensor H).comp Δ).lTensor H).comp Δ) := by
            rw [hGD, hcoassoc4, ← LinearMap.comp_assoc]
      _ = θ.comp (((μS.rTensor H).lTensor H).comp
            ((((Δ.rTensor H).comp Δ).lTensor H).comp Δ)) := by
            rw [hΦψ, LinearMap.comp_assoc]
      _ = θ.comp ((((μS.rTensor H).lTensor H).comp
            (((Δ.rTensor H).comp Δ).lTensor H)).comp Δ) := rfl
      _ = (θ.comp ((TensorProduct.mk k H H 1).lTensor H)).comp Δ := by
            rw [hL, ← LinearMap.comp_assoc]
      _ = (TensorProduct.mk k H H 1).comp (μS.comp Δ) := by
            rw [hθmk, LinearMap.comp_assoc]
      _ = (Algebra.linearMap k (H ⊗[k] H)).comp Coalgebra.counit := by
            rw [show μS.comp Δ = (Algebra.linearMap k H).comp Coalgebra.counit from
              HopfAlgebra.mul_antipode_rTensor_comul, ← LinearMap.comp_assoc, hmkη]
  exact WithConv.toConv_injective (left_inv_eq_right_inv hleft hright).symm

/-- Anti-comultiplicativity of the antipode (pointwise form):
`Δ (S x) = (swap ∘ (S ⊗ S)) (Δ x)`. -/
theorem comul_antipode_anti (x : H) :
    Coalgebra.comul (R := k) (HopfAlgebra.antipode k x) =
      TensorProduct.comm k H H
        (TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
          (Coalgebra.comul (R := k) x)) :=
  LinearMap.congr_fun comul_comp_antipode x

/-- On a ring Hopf algebra, the antipode negates every primitive element: `S x = -x`. -/
theorem antipode_primitive {k' H' : Type*} [CommRing k'] [Ring H'] [HopfAlgebra k' H']
    {x : H'} (hx : x ∈ primitives k' H') :
    HopfAlgebra.antipode k' x = -x :=
  Bialgebra.IsPrimitiveElem.antipode_eq_neg hx

/-- Primitives are preserved by the antipode. -/
theorem antipode_mem_primitives {k' H' : Type*} [CommRing k'] [Ring H'] [HopfAlgebra k' H']
    {x : H'} (hx : x ∈ primitives k' H') :
    HopfAlgebra.antipode k' x ∈ primitives k' H' :=
  Bialgebra.IsPrimitiveElem.antipode hx

/-- If `H` is commutative, then the antipode is an involution: `S ∘ S = id`. -/
theorem antipode_comp_antipode_of_mul_comm (hcomm : ∀ x y : H, x * y = y * x) :
    (HopfAlgebra.antipode k (A := H)).comp (HopfAlgebra.antipode k) = LinearMap.id := by
  let S : H →ₗ[k] H := HopfAlgebra.antipode k
  have hmulS :
      (LinearMap.mul' k H).comp (TensorProduct.map S S) = S.comp (LinearMap.mul' k H) := by
    apply TensorProduct.ext'
    intro a b
    simp [S, antipode_mul_anti, hcomm]
  have hSη : S.comp (Algebra.linearMap k H) = Algebra.linearMap k H := by
    ext
    simp [S]
  have hleft : WithConv.toConv (S.comp S) * WithConv.toConv S = 1 := by
    apply WithConv.ext
    change (LinearMap.mul' k H).comp ((TensorProduct.map (S.comp S) S).comp Coalgebra.comul) =
      (Algebra.linearMap k H).comp Coalgebra.counit
    have hfac :
        TensorProduct.map (S.comp S) S =
        (TensorProduct.map S S).comp (S.rTensor H) := by
      rw [LinearMap.rTensor_def, ← TensorProduct.map_comp, LinearMap.comp_id]
    rw [hfac, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hmulS, LinearMap.comp_assoc,
      LinearMap.comp_assoc, HopfAlgebra.mul_antipode_rTensor_comul, ← LinearMap.comp_assoc, hSη]
  exact WithConv.toConv_injective (left_inv_eq_right_inv hleft LinearMap.antipode_mul_id)

/-- If `H` is cocommutative, then the antipode is an involution: `S ∘ S = id`. -/
theorem antipode_comp_antipode_of_cocomm [Coalgebra.IsCocomm k H] :
    (HopfAlgebra.antipode k (A := H)).comp (HopfAlgebra.antipode k) = LinearMap.id := by
  let S : H →ₗ[k] H := HopfAlgebra.antipode k
  have hΔS :
      (Coalgebra.comul (R := k) (A := H)).comp S =
      (TensorProduct.map S S).comp Coalgebra.comul := by
    rw [comul_comp_antipode]
    have hcomm :
        (TensorProduct.comm k H H).toLinearMap.comp (TensorProduct.map S S) =
        (TensorProduct.map S S).comp (TensorProduct.comm k H H).toLinearMap := by
      apply TensorProduct.ext'
      intro a b
      rfl
    rw [← LinearMap.comp_assoc, hcomm, LinearMap.comp_assoc, Coalgebra.IsCocomm.comm_comp_comul]
  have hright : WithConv.toConv S * WithConv.toConv (S.comp S) = 1 := by
    apply WithConv.ext
    change (LinearMap.mul' k H).comp ((TensorProduct.map S (S.comp S)).comp Coalgebra.comul) =
      (Algebra.linearMap k H).comp Coalgebra.counit
    have hfac :
        TensorProduct.map S (S.comp S) =
        (S.lTensor H).comp (TensorProduct.map S S) := by
      rw [LinearMap.lTensor_def, ← TensorProduct.map_comp, LinearMap.id_comp]
    calc
      (LinearMap.mul' k H).comp ((TensorProduct.map S (S.comp S)).comp Coalgebra.comul)
          = (LinearMap.mul' k H).comp ((S.lTensor H).comp ((Coalgebra.comul.comp S))) := by
            rw [hfac, LinearMap.comp_assoc, hΔS]
      _ = ((LinearMap.mul' k H).comp ((S.lTensor H).comp Coalgebra.comul)).comp S := by
            simp only [LinearMap.comp_assoc]
      _ = (Algebra.linearMap k H).comp Coalgebra.counit := by
            rw [HopfAlgebra.mul_antipode_lTensor_comul, LinearMap.comp_assoc,
              HopfAlgebra.counit_comp_antipode]
  exact WithConv.toConv_injective (left_inv_eq_right_inv LinearMap.id_mul_antipode hright).symm

/-- **Involutive antipode theorem**: if a Hopf algebra `H` is either commutative or cocommutative,
then `S ∘ S = id`. -/
theorem antipode_sq_eq_id_of_comm_or_cocomm
    (h : (∀ x y : H, x * y = y * x) ∨ Coalgebra.IsCocomm k H) :
    (HopfAlgebra.antipode k (A := H)).comp (HopfAlgebra.antipode k) = LinearMap.id := by
  rcases h with hcomm | hcocomm
  · exact antipode_comp_antipode_of_mul_comm hcomm
  · exact antipode_comp_antipode_of_cocomm

/-- Pointwise form of `antipode_sq_eq_id_of_comm_or_cocomm`: `S (S x) = x`. -/
theorem antipode_antipode_of_comm_or_cocomm
    (h : (∀ x y : H, x * y = y * x) ∨ Coalgebra.IsCocomm k H) (x : H) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = x :=
  LinearMap.congr_fun (antipode_sq_eq_id_of_comm_or_cocomm h) x

end UniversalHopfIdentities

/-! ### Section 4: Affine group functor `Spec H` -/

section AffineGroupFunctor

/-- For any commutative Hopf algebra `H` and any commutative `k`-algebra `A`, the algebra
homomorphisms `WithConv (H →ₐ[k] A)` form a `Group` under convolution, with unit
`Algebra.ofId k A ∘ counitAlgHom k H` and inverse `φ ↦ φ ∘ S`. -/
@[instance_reducible]
def hopfAlgHomConvGroup {k H A : Type*} [CommSemiring k] [CommSemiring H] [HopfAlgebra k H]
    [CommSemiring A] [Algebra k A] : Group (WithConv (H →ₐ[k] A)) where
  inv φ := WithConv.toConv (φ.ofConv.comp (HopfAlgebra.antipodeAlgHom k H))
  inv_mul_cancel φ := by
    have hmul :
        (Algebra.TensorProduct.lmul' k (S := A)).comp
          (Algebra.TensorProduct.map φ.ofConv φ.ofConv) =
        φ.ofConv.comp (Algebra.TensorProduct.lmul' k (S := H)) := by
      ext <;> simp
    trans WithConv.toConv
      (((Algebra.TensorProduct.lmul' k (S := A)).comp
          (Algebra.TensorProduct.map φ.ofConv φ.ofConv)).comp
        ((Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom k H) (AlgHom.id k H)).comp
          (Bialgebra.comulAlgHom k H)))
    · rw [AlgHom.comp_assoc,
        ← AlgHom.comp_assoc (Algebra.TensorProduct.map φ.ofConv φ.ofConv),
        ← Algebra.TensorProduct.map_comp]
      rfl
    rw [hmul, AlgHom.comp_assoc, WithConv.ext_iff, ← AlgHom.toLinearMap_injective.eq_iff]
    change φ.ofConv.toLinearMap.comp
        (WithConv.toConv (HopfAlgebra.antipode k (A := H)) *
          WithConv.toConv LinearMap.id).ofConv =
      (1 : WithConv (H →ₗ[k] A)).ofConv
    rw [LinearMap.antipode_mul_id]
    ext x
    simp

/-- For a commutative cocommutative Hopf algebra `H` and any commutative `k`-algebra `A`,
`WithConv (H →ₐ[k] A)` forms a `CommGroup` under convolution. -/
@[instance_reducible]
def hopfAlgHomConvCommGroup {k H A : Type*} [CommSemiring k] [CommSemiring H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] [CommSemiring A] [Algebra k A] :
    CommGroup (WithConv (H →ₐ[k] A)) :=
  { hopfAlgHomConvGroup (k := k) (H := H) (A := A) with
    mul_comm := mul_comm }

/-- **Affine group scheme structure (`Spec H`) for connected-filtered bialgebras**: for any
commutative connected-filtered bialgebra `H` and any commutative `k`-algebra `A`,
`WithConv (H →ₐ[k] A)` forms a `Group` under convolution multiplication, with inverse given by
precomposition with `takeuchiAntipode F`. -/
@[instance_reducible]
def algHomConvGroup {k H A : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
    [CommSemiring A] [Algebra k A] (F : ConnectedFiltration k H) :
    Group (WithConv (H →ₐ[k] A)) :=
  letI : HopfAlgebra k H := conilpotentHopfAlgebra F
  hopfAlgHomConvGroup

/-- Conilpotent form of `algHomConvGroup`. -/
@[instance_reducible]
def IsConilpotent.algHomConvGroup {k H A : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
    [CommSemiring A] [Algebra k A] (hH : IsConilpotent k H) :
    Group (WithConv (H →ₐ[k] A)) :=
  ConilpotentAntipode.algHomConvGroup hH.connectedFiltration

/-- Cocommutative connected-filtered bialgebras yield commutative affine group functors. -/
@[instance_reducible]
def algHomConvCommGroup {k H A : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
    [Coalgebra.IsCocomm k H] [CommSemiring A] [Algebra k A] (F : ConnectedFiltration k H) :
    CommGroup (WithConv (H →ₐ[k] A)) :=
  { algHomConvGroup (A := A) F with
    mul_comm := mul_comm }

theorem algHomConvGroup_one_apply {k H A : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
    [CommSemiring A] [Algebra k A] (F : ConnectedFiltration k H) (x : H) :
    @One.one _ (algHomConvGroup (A := A) F).toOne x =
      algebraMap k A (Coalgebra.counit (R := k) x) :=
  rfl

theorem algHomConvGroup_inv_apply {k H A : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
    [CommSemiring A] [Algebra k A] (F : ConnectedFiltration k H)
    (φ : WithConv (H →ₐ[k] A)) (x : H) :
    @Inv.inv _ (algHomConvGroup (A := A) F).toInv φ x = φ.ofConv (takeuchiAntipode F x) :=
  rfl

/-- Covariant functoriality of `Spec H` on `k`-algebras: postcomposition by `g : A →ₐ[k] B` is a
group homomorphism `WithConv (H →ₐ[k] A) →* WithConv (H →ₐ[k] B)` (with respect to the canonical
convolution monoid/group structure). -/
def algHomConvMap {k H A B : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
    [CommSemiring A] [Algebra k A] [CommSemiring B] [Algebra k B] (g : A →ₐ[k] B) :
    WithConv (H →ₐ[k] A) →* WithConv (H →ₐ[k] B) where
  toFun φ := WithConv.toConv (g.comp φ.ofConv)
  map_one' := by
    apply WithConv.ext
    ext x
    simp
  map_mul' φ ψ := by
    apply WithConv.ext
    exact AlgHom.comp_convMul_distrib g φ ψ

/-- Contravariant functoriality of `Spec` on bialgebras: precomposition by `f : H₁ →ₐc[k] H₂` is
a group homomorphism `WithConv (H₂ →ₐ[k] A) →* WithConv (H₁ →ₐ[k] A)`. -/
def bialgHomConvPullback {k H₁ H₂ A : Type*} [CommSemiring k]
    [Semiring H₁] [Bialgebra k H₁] [Semiring H₂] [Bialgebra k H₂]
    [CommSemiring A] [Algebra k A] (f : H₁ →ₐc[k] H₂) :
    WithConv (H₂ →ₐ[k] A) →* WithConv (H₁ →ₐ[k] A) where
  toFun φ := WithConv.toConv (φ.ofConv.comp f.toAlgHom)
  map_one' := by
    apply WithConv.ext
    ext x
    simp
  map_mul' φ ψ := by
    apply WithConv.ext
    apply AlgHom.toLinearMap_injective
    exact LinearMap.convMul_comp_coalgHom_distrib
      (WithConv.toConv φ.ofConv.toLinearMap)
      (WithConv.toConv ψ.ofConv.toLinearMap) f.toCoalgHom

end AffineGroupFunctor

end ExoticS4.ConilpotentAntipode
