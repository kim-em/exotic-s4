module

public import ExoticS4.Lib.Algebra.QuadraticSeparability

/-!
# The balancing summand of a separable extension (Lemma 14.1)

In the proof of Lemma 14.1 (X l.8228–8230) the classical algebra `S` at a pant is finite
étale over the incident jet rings `T`, so its diagonal is a direct summand of `S ⊗_T S` as
an `S`-bimodule, and "inserting this diagonal summand at each balancing position realizes
(14.1) as a summand of the corresponding tensor over `T`". Here (14.1) is the length-`m`
quotient `X ⊗_S (U/S)^{⊗_S m} ⊗_S D` of the normalized bar resolution (X l.8218–8220).

This file proves the module-level statement. Let `S` be a commutative `T`-algebra with a
separability idempotent `e ∈ S ⊗[T] S` (`IsSeparabilityIdempotent`), and let `X`, `Y` be
`S`-modules, regarded as `T`-modules by restriction (`IsScalarTower T S _`).

* `S ⊗[T] S` acts on `X ⊗[T] Y` by `(a ⊗ b) • (x ⊗ y) = a x ⊗ b y` (`pairAction`).
* The canonical surjection `π : X ⊗[T] Y → X ⊗[S] Y` (`balancingMap`) is `S`-linear.
* For `e = ∑ aᵢ ⊗ bᵢ`, the map `σ (x ⊗ y) = ∑ aᵢ x ⊗ bᵢ y` is a well-defined `S`-linear map
  `X ⊗[S] Y → X ⊗[T] Y` (`balancingSection`); well-definedness is `(s ⊗ 1) e = (1 ⊗ s) e`.
* `π ∘ σ = id` because `∑ aᵢ bᵢ = 1` (`balancingMap_comp_balancingSection`), and `σ ∘ π` is
  the action of `e` (`balancingSection_balancingMap`). Hence `π` is split surjective, `σ`
  is injective, and `ker π` and `range σ` are complementary `S`-submodules
  (`isCompl_ker_balancingMap_range_balancingSection`).
* `π` and `σ` are natural in `S`-linear maps of `X` and `Y` (`map_comp_balancingMap`,
  `balancingSection_comp_map`); in particular they commute with every `S`-linear
  endomorphism, such as the nonincident actions of X l.8232.
* Iterating over two balancing positions, `(X ⊗[S] M) ⊗[S] D` is a retract of
  `(X ⊗[T] M) ⊗[T] D`, with complementary kernel and image
  (`balancingMap₂_comp_balancingSection₂`, `isCompl_ker_balancingMap₂_range_balancingSection₂`).
  More positions follow by iterating the same construction.

Scope: only modules over a commutative ring are treated. The modules `U/S`, which are
`S`-bimodules with possibly different left and right actions, and the derived and
differential graded setting of the bar resolution (degrees, differentials, the length shift)
are not modelled. Compatibility of the idempotent with translation is
`IsSeparabilityIdempotent.tensorRingHom_eq_tensorRingHom` in
`ExoticS4.Lib.Algebra.SeparabilityTranslation`.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

section General

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- If `π ∘ σ = id`, then the kernel of `π` and the range of `σ` are complementary. -/
theorem isCompl_ker_range_of_comp_eq_id {π : M →ₗ[R] N} {σ : N →ₗ[R] M}
    (h : π ∘ₗ σ = LinearMap.id) : IsCompl (LinearMap.ker π) (LinearMap.range σ) := by
  have hidem : IsIdempotentElem (σ ∘ₗ π) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc π σ π, h, LinearMap.id_comp]
  have hπ : Function.Surjective π := fun n => ⟨σ n, LinearMap.congr_fun h n⟩
  have hσ : Function.Injective σ :=
    Function.LeftInverse.injective (g := π) fun n => LinearMap.congr_fun h n
  have hrange : LinearMap.range (σ ∘ₗ π) = LinearMap.range σ := LinearMap.range_comp_of_range_eq_top
    _ (LinearMap.range_eq_top.mpr hπ)
  have hker : LinearMap.ker (σ ∘ₗ π) = LinearMap.ker π :=
    LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hσ)
  rw [← hrange, ← hker]
  exact (LinearMap.IsIdempotentElem.isCompl hidem).symm

end General

variable (T S : Type*) [CommRing T] [CommRing S] [Algebra T S]
variable (X Y : Type*) [AddCommGroup X] [Module S X] [Module T X] [IsScalarTower T S X]
  [AddCommGroup Y] [Module S Y] [Module T Y] [IsScalarTower T S Y]

/-! ### The action of `S ⊗[T] S` on `X ⊗[T] Y` -/

/-- The action of `S ⊗[T] S` on `X ⊗[T] Y`, with `a ⊗ b` acting by `x ⊗ y ↦ a x ⊗ b y`. -/
noncomputable def pairAction : S ⊗[T] S →ₐ[T] Module.End T (X ⊗[T] Y) :=
  Algebra.TensorProduct.lift
    ((Module.End.rTensorAlgHom T X Y).comp (Algebra.lsmul T T X))
    ((Module.End.lTensorAlgHom T Y X).comp (Algebra.lsmul T T Y))
    fun a b => by
      change LinearMap.rTensor Y (Algebra.lsmul T T X a) * LinearMap.lTensor X
          (Algebra.lsmul T T Y b) = LinearMap.lTensor X (Algebra.lsmul T T Y b) *
          LinearMap.rTensor Y (Algebra.lsmul T T X a)
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor,
        LinearMap.lTensor_comp_rTensor]

variable {T S X Y}

@[simp] theorem pairAction_tmul_tmul (a b : S) (x : X) (y : Y) :
    pairAction T S X Y (a ⊗ₜ[T] b) (x ⊗ₜ[T] y) = (a • x) ⊗ₜ[T] (b • y) := by
  rw [pairAction, Algebra.TensorProduct.lift_tmul]
  rfl

/-- The left action of `S` on `X ⊗[T] Y` is the action of `s ⊗ 1`. -/
theorem smul_eq_pairAction (s : S) (w : X ⊗[T] Y) :
    s • w = pairAction T S X Y (s ⊗ₜ[T] 1) w := by
  induction w using TensorProduct.inductionOn with
  | tmul x y => simp [smul_tmul']
  | add v w hv hw => rw [smul_add, hv, hw, map_add]

theorem tmul_smul_eq_pairAction (s : S) (x : X) (y : Y) :
    x ⊗ₜ[T] (s • y) = pairAction T S X Y (1 ⊗ₜ[T] s) (x ⊗ₜ[T] y) := by
  simp

/-- `S`-linear maps of `X` and `Y` commute with the action of `S ⊗[T] S`. -/
theorem map_pairAction {X' Y' : Type*} [AddCommGroup X'] [Module S X'] [Module T X']
    [IsScalarTower T S X'] [AddCommGroup Y'] [Module S Y'] [Module T Y'] [IsScalarTower T S Y']
    (f : X →ₗ[S] X') (g : Y →ₗ[S] Y') (z : S ⊗[T] S) (w : X ⊗[T] Y) :
    TensorProduct.map (f.restrictScalars T) (g.restrictScalars T) (pairAction T S X Y z w) =
      pairAction T S X' Y' z (TensorProduct.map (f.restrictScalars T) (g.restrictScalars T) w) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    induction w using TensorProduct.inductionOn with
    | tmul x y => simp
    | add v w hv hw => simp only [map_add, hv, hw]
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']

/-! ### The canonical surjection -/

variable (T S X Y) in
/-- The canonical surjection `X ⊗[T] Y → X ⊗[S] Y`, `x ⊗ y ↦ x ⊗ y`, which imposes the
balancing relations `s x ⊗ y = x ⊗ s y` for `s ∈ S`. -/
noncomputable def balancingMap : X ⊗[T] Y →ₗ[S] X ⊗[S] Y :=
  mapOfCompatibleSMul S T S X Y

@[simp] theorem balancingMap_tmul (x : X) (y : Y) :
    balancingMap T S X Y (x ⊗ₜ[T] y) = x ⊗ₜ[S] y := rfl

theorem balancingMap_surjective : Function.Surjective (balancingMap T S X Y) :=
  mapOfCompatibleSMul_surjective S T S X Y

/-- The canonical surjection turns the action of `z ∈ S ⊗[T] S` into multiplication by
`μ(z) ∈ S`. -/
theorem balancingMap_pairAction (z : S ⊗[T] S) (w : X ⊗[T] Y) :
    balancingMap T S X Y (pairAction T S X Y z w) =
      Algebra.TensorProduct.lmul' T z • balancingMap T S X Y w := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
      rw [pairAction_tmul_tmul, balancingMap_tmul, balancingMap_tmul,
        Algebra.TensorProduct.lmul'_apply_tmul, ← smul_tmul', tmul_smul, mul_smul]
    | add v w hv hw => simp only [map_add, hv, hw, smul_add]
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz', add_smul]

/-- Naturality of the canonical surjection in `S`-linear maps. -/
theorem map_comp_balancingMap {X' Y' : Type*} [AddCommGroup X'] [Module S X'] [Module T X']
    [IsScalarTower T S X'] [AddCommGroup Y'] [Module S Y'] [Module T Y'] [IsScalarTower T S Y']
    (f : X →ₗ[S] X') (g : Y →ₗ[S] Y') :
    TensorProduct.map f g ∘ₗ balancingMap T S X Y =
      balancingMap T S X' Y' ∘ₗ AlgebraTensorModule.map f (g.restrictScalars T) := by
  ext x y
  rfl

/-! ### The section given by a separability idempotent -/

variable {e : S ⊗[T] S}

/-- The section `x ⊗ y ↦ e • (x ⊗ y) = ∑ aᵢ x ⊗ bᵢ y` of the canonical surjection, for a
separability idempotent `e = ∑ aᵢ ⊗ bᵢ`. It is well defined on `X ⊗[S] Y` because
`(s ⊗ 1) e = (1 ⊗ s) e`, and it is `S`-linear (X l.8228–8230). -/
noncomputable def balancingSection (he : IsSeparabilityIdempotent T e) :
    X ⊗[S] Y →ₗ[S] X ⊗[T] Y :=
  TensorProduct.lift <| LinearMap.mk₂ S (fun x y => pairAction T S X Y e (x ⊗ₜ[T] y))
    (fun x x' y => by rw [add_tmul, map_add])
    (fun s x y => by
      rw [← smul_tmul', smul_eq_pairAction, smul_eq_pairAction, ← mul_apply_eq_comp,
        ← map_mul, ← mul_apply_eq_comp, ← map_mul, mul_comm])
    (fun x y y' => by rw [tmul_add, map_add])
    (fun s x y => by
      rw [tmul_smul_eq_pairAction, smul_eq_pairAction, ← mul_apply_eq_comp,
        ← map_mul, ← mul_apply_eq_comp, ← map_mul, mul_comm, he.tmul_one_mul])

@[simp] theorem balancingSection_tmul (he : IsSeparabilityIdempotent T e) (x : X) (y : Y) :
    balancingSection he (x ⊗ₜ[S] y) = pairAction T S X Y e (x ⊗ₜ[T] y) := rfl

/-- `σ ∘ π` is the action of the separability idempotent. -/
theorem balancingSection_balancingMap (he : IsSeparabilityIdempotent T e) (w : X ⊗[T] Y) :
    balancingSection he (balancingMap T S X Y w) = pairAction T S X Y e w := by
  induction w using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add v w hv hw => simp only [map_add, hv, hw]

/-- The section splits the canonical surjection: `π ∘ σ = id`, since `μ(e) = 1`. -/
theorem balancingMap_comp_balancingSection (he : IsSeparabilityIdempotent T e) :
    balancingMap T S X Y ∘ₗ balancingSection he = LinearMap.id := by
  ext x y
  simp [-pairAction_tmul_tmul, balancingMap_pairAction, he.lmul'_eq_one]

theorem balancingMap_balancingSection (he : IsSeparabilityIdempotent T e) (w : X ⊗[S] Y) :
    balancingMap T S X Y (balancingSection he w) = w :=
  LinearMap.congr_fun (balancingMap_comp_balancingSection he) w

theorem balancingSection_injective (he : IsSeparabilityIdempotent T e) :
    Function.Injective (balancingSection (X := X) (Y := Y) he) :=
  Function.LeftInverse.injective (balancingMap_balancingSection he)

/-- `σ ∘ π` is an idempotent `S`-linear endomorphism of `X ⊗[T] Y`. -/
theorem isIdempotentElem_balancingSection_comp_balancingMap
    (he : IsSeparabilityIdempotent T e) :
    IsIdempotentElem (balancingSection he ∘ₗ balancingMap T S X Y) := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc _ (balancingSection he), balancingMap_comp_balancingSection,
    LinearMap.id_comp]

/-- `X ⊗[S] Y` is an `S`-module summand of `X ⊗[T] Y`: the kernel of the canonical
surjection and the image of the section are complementary (X l.8228–8230). -/
theorem isCompl_ker_balancingMap_range_balancingSection (he : IsSeparabilityIdempotent T e) :
    IsCompl (LinearMap.ker (balancingMap T S X Y)) (LinearMap.range (balancingSection he)) :=
  isCompl_ker_range_of_comp_eq_id (balancingMap_comp_balancingSection he)

/-- Naturality of the section in `S`-linear maps; in particular the section commutes with
every `S`-linear endomorphism of `X` or `Y`. -/
theorem balancingSection_comp_map {X' Y' : Type*} [AddCommGroup X'] [Module S X']
    [Module T X'] [IsScalarTower T S X'] [AddCommGroup Y'] [Module S Y'] [Module T Y']
    [IsScalarTower T S Y'] (he : IsSeparabilityIdempotent T e)
    (f : X →ₗ[S] X') (g : Y →ₗ[S] Y') :
    balancingSection he ∘ₗ TensorProduct.map f g =
      AlgebraTensorModule.map f (g.restrictScalars T) ∘ₗ balancingSection he := by
  ext x y
  exact (map_pairAction f g e (x ⊗ₜ[T] y)).symm

/-! ### Two balancing positions -/

section Iterated

variable {M D : Type*} [AddCommGroup M] [Module S M] [Module T M] [IsScalarTower T S M]
  [AddCommGroup D] [Module S D] [Module T D] [IsScalarTower T S D]

variable (T S X M D) in
/-- The canonical surjection `(X ⊗[T] M) ⊗[T] D → (X ⊗[S] M) ⊗[S] D` imposing the balancing
relations at both positions. -/
noncomputable def balancingMap₂ : (X ⊗[T] M) ⊗[T] D →ₗ[S] (X ⊗[S] M) ⊗[S] D :=
  balancingMap T S (X ⊗[S] M) D ∘ₗ AlgebraTensorModule.rTensor T D (balancingMap T S X M)

@[simp] theorem balancingMap₂_tmul (x : X) (m : M) (d : D) :
    balancingMap₂ T S X M D ((x ⊗ₜ[T] m) ⊗ₜ[T] d) = (x ⊗ₜ[S] m) ⊗ₜ[S] d := rfl

/-- The section of `balancingMap₂` obtained by inserting the diagonal summand at both
balancing positions. -/
noncomputable def balancingSection₂ (he : IsSeparabilityIdempotent T e) :
    (X ⊗[S] M) ⊗[S] D →ₗ[S] (X ⊗[T] M) ⊗[T] D :=
  AlgebraTensorModule.rTensor T D (balancingSection he) ∘ₗ balancingSection he

/-- `(X ⊗[S] M) ⊗[S] D` is a retract of `(X ⊗[T] M) ⊗[T] D` (X l.8228–8230, two
balancing positions). -/
theorem balancingMap₂_comp_balancingSection₂ (he : IsSeparabilityIdempotent T e) :
    balancingMap₂ T S X M D ∘ₗ balancingSection₂ he = LinearMap.id := by
  have h : AlgebraTensorModule.rTensor T D (balancingMap T S X M) ∘ₗ
      AlgebraTensorModule.rTensor T D (balancingSection he) = LinearMap.id := by
    ext x m d
    simp [-balancingSection_tmul, balancingMap_balancingSection]
  rw [balancingMap₂, balancingSection₂, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (balancingSection he) (AlgebraTensorModule.rTensor T D _), h,
    LinearMap.id_comp,
    balancingMap_comp_balancingSection]

theorem isCompl_ker_balancingMap₂_range_balancingSection₂ (he : IsSeparabilityIdempotent T e) :
    IsCompl (LinearMap.ker (balancingMap₂ T S X M D))
      (LinearMap.range (balancingSection₂ (X := X) (M := M) (D := D) he)) :=
  isCompl_ker_range_of_comp_eq_id (balancingMap₂_comp_balancingSection₂ he)

end Iterated

end ExoticS4
