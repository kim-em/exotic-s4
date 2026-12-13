/-
Scalar extension (base change) of bigraded complexes, dg categories, and dg functors
along a field extension `K → L`.
-/
module

public import ExoticS4.Lib.Homological.Cohomology
public import ExoticS4.Lib.Interfaces.Gl2Disk

/-!
# Base change of bigraded complexes and dg categories

Given a field extension `K → L` (`[Field K] [Field L] [Algebra K L]`), tensoring over `K`
with `L` defines scalar extension `GComplex.baseChange`, `DGCat.baseChange`, and
`DGFunctor.baseChange`. Because `K` is a field, every complex admits a `K`-linear splitting
of its differential on boundaries, giving an explicit natural `L`-linear isomorphism
`GComplex.baseChangeCohEquiv : (L ⊗[K] A.H) ≃ₗ[L] (A.baseChange L).H` preserving bidegrees,
finite-dimensionality, `finrank`, and quasi-isomorphisms. Scalar restriction of right modules
along `K → L` preserves `DGCat.Generates`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4

open TensorProduct DirectSum

namespace GComplex

variable {K : Type} [Field K]

/-! ### 1. Base change of bigraded complexes -/

/-- The `(h, q)`-homogeneous submodule of `L ⊗[K] A.V`, defined as the image of
`L ⊗[K] A.deg h q`. -/
def baseChangeDeg (L : Type) [Field L] [Algebra K L] (A : GComplex K) (h q : ℤ) :
    Submodule L (L ⊗[K] A.V) :=
  LinearMap.range ((A.deg h q).subtype.baseChange L)

theorem tmul_mem_baseChangeDeg {L : Type} [Field L] [Algebra K L]
    {A : GComplex K} {h q : ℤ} (c : L) {x : A.V}
    (hx : x ∈ A.deg h q) : c ⊗ₜ[K] x ∈ baseChangeDeg L A h q :=
  ⟨c ⊗ₜ[K] ⟨x, hx⟩, rfl⟩

/-- The `(h, q)`-graded piece `baseChangeDeg L A h q` is canonically `L`-linearly isomorphic to
`L ⊗[K] A.deg h q`. -/
def baseChangeDegEquiv (L : Type) [Field L] [Algebra K L] (A : GComplex K) (h q : ℤ) :
    (L ⊗[K] A.deg h q) ≃ₗ[L] baseChangeDeg L A h q :=
  LinearEquiv.ofInjective ((A.deg h q).subtype.baseChange L)
    (Module.Flat.lTensor_preserves_injective_linearMap (A.deg h q).subtype
      (Submodule.subtype_injective _))

@[simp] theorem baseChangeDegEquiv_tmul {L : Type} [Field L] [Algebra K L]
    (A : GComplex K) (h q : ℤ) (c : L) (x : A.deg h q) :
    (baseChangeDegEquiv L A h q (c ⊗ₜ[K] x) : L ⊗[K] A.V) = c ⊗ₜ[K] (x : A.V) :=
  rfl

/-- The submodules `baseChangeDeg L A h q` form an internal direct sum decomposition of
`L ⊗[K] A.V`. -/
theorem baseChangeDeg_isInternal (L : Type) [Field L] [Algebra K L] (A : GComplex K) :
    DirectSum.IsInternal (fun p : ℤ × ℤ => baseChangeDeg L A p.1 p.2) := by
  classical
  refine GComplex.isInternal_of_proj (fun p : ℤ × ℤ => baseChangeDeg L A p.1 p.2)
    (fun _ : ℤ × ℤ => L ⊗[K] A.V) id (fun p => (A.proj p).baseChange L) ?_ ?_ ?_
  · rw [eq_top_iff]
    intro z _
    induction z using TensorProduct.inductionOn with
    | tmul c x =>
      have hle : (⊤ : Submodule K A.V) ≤
          ((⨆ p : ℤ × ℤ, baseChangeDeg L A p.1 p.2).restrictScalars K).comap
            (TensorProduct.mk K L A.V c) := by
        rw [← A.iSup_deg]
        exact iSup_le fun p y hy => Submodule.mem_iSup_of_mem p (tmul_mem_baseChangeDeg c hy)
      exact hle trivial
    | add z₁ z₂ h₁ h₂ => exact Submodule.add_mem _ (h₁ trivial) (h₂ trivial)
  · intro p q hne x hx
    obtain ⟨t, rfl⟩ := hx
    change (A.proj q).baseChange L ((A.deg p.1 p.2).subtype.baseChange L t) = 0
    induction t using TensorProduct.inductionOn with
    | tmul c y =>
      change c ⊗ₜ[K] A.proj q y.1 = 0
      have hqp : q ≠ p := hne
      rw [A.proj_of_mem_ne hqp.symm y.2, TensorProduct.tmul_zero]
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂, add_zero]
  · intro z hz
    have hsum : ∀ w : L ⊗[K] A.V,
        ∃ s : Finset (ℤ × ℤ), ∑ p ∈ s, (A.proj p).baseChange L w = w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul c x =>
        refine ⟨(A.decomp.symm x).support, ?_⟩
        have hx : ∑ p ∈ (A.decomp.symm x).support, A.proj p x = x := by
          have h1 :
              DirectSum.coeAddMonoidHom (fun p : ℤ × ℤ => A.deg p.1 p.2) (A.decomp.symm x) = x :=
            A.decomp.apply_symm_apply x
          rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] at h1
          exact h1
        calc ∑ p ∈ (A.decomp.symm x).support, (A.proj p).baseChange L (c ⊗ₜ[K] x)
            = ∑ p ∈ (A.decomp.symm x).support, c ⊗ₜ[K] A.proj p x := rfl
          _ = c ⊗ₜ[K] ∑ p ∈ (A.decomp.symm x).support, A.proj p x :=
              (TensorProduct.tmul_sum _ _ _).symm
          _ = c ⊗ₜ[K] x := by rw [hx]
      | add w₁ w₂ h₁ h₂ =>
        obtain ⟨s₁, hs₁⟩ := h₁
        obtain ⟨s₂, hs₂⟩ := h₂
        refine ⟨s₁ ∪ s₂, ?_⟩
        have hzero : ∀ (u : L ⊗[K] A.V) (s : Finset (ℤ × ℤ)),
            (∑ p ∈ s, (A.proj p).baseChange L u = u) →
            ∀ q ∉ s, (A.proj q).baseChange L u = 0 := by
          intro u s hs q hq
          have hu : u = ∑ p ∈ s, (A.proj p).baseChange L u := hs.symm
          conv_lhs => rw [hu]
          rw [map_sum]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hpq : p ≠ q := fun h => hq (h ▸ hp)
          have hcomp : A.proj q ∘ₗ A.proj p = 0 := by
            ext x
            exact A.proj_of_mem_ne hpq (A.proj_mem p x)
          change ((A.proj q).baseChange L ∘ₗ (A.proj p).baseChange L) u = 0
          rw [← LinearMap.baseChange_comp, hcomp, LinearMap.baseChange_zero, LinearMap.zero_apply]
        have h1' : ∑ p ∈ s₁ ∪ s₂, (A.proj p).baseChange L w₁ = w₁ := by
          calc ∑ p ∈ s₁ ∪ s₂, (A.proj p).baseChange L w₁
              = ∑ p ∈ s₁, (A.proj p).baseChange L w₁ :=
                (Finset.sum_subset Finset.subset_union_left
                  (fun p _ hp => hzero w₁ s₁ hs₁ p hp)).symm
            _ = w₁ := hs₁
        have h2' : ∑ p ∈ s₁ ∪ s₂, (A.proj p).baseChange L w₂ = w₂ := by
          calc ∑ p ∈ s₁ ∪ s₂, (A.proj p).baseChange L w₂
              = ∑ p ∈ s₂, (A.proj p).baseChange L w₂ :=
                (Finset.sum_subset Finset.subset_union_right
                  (fun p _ hp => hzero w₂ s₂ hs₂ p hp)).symm
            _ = w₂ := hs₂
        rw [Finset.sum_congr rfl (fun p _ => map_add _ _ _), Finset.sum_add_distrib, h1', h2']
    obtain ⟨s, hs⟩ := hsum z
    rw [← hs]
    exact Finset.sum_eq_zero fun p _ => hz p

/-- Scalar extension `L ⊗[K] A` of a bigraded complex along a field extension `K → L`. -/
def baseChange (L : Type) [Field L] [Algebra K L] (A : GComplex K) : GComplex L where
  V := L ⊗[K] A.V
  deg := baseChangeDeg L A
  d := A.d.baseChange L
  sgn := A.sgn.baseChange L
  isInternal := baseChangeDeg_isInternal L A
  d_sq := by
    rw [← LinearMap.baseChange_comp, A.d_sq, LinearMap.baseChange_zero]
  d_deg h q x hx := by
    obtain ⟨t, rfl⟩ := hx
    induction t using TensorProduct.inductionOn with
    | tmul c y =>
      exact ⟨c ⊗ₜ[K] ⟨A.d y.1, A.d_deg h q y.1 y.2⟩, rfl⟩
    | add t₁ t₂ h₁ h₂ =>
      change A.d.baseChange L ((A.deg h q).subtype.baseChange L (t₁ + t₂)) ∈
        baseChangeDeg L A (h + 1) q
      rw [map_add, map_add]
      exact Submodule.add_mem _ h₁ h₂
  sgn_deg h q x hx := by
    obtain ⟨t, rfl⟩ := hx
    induction t using TensorProduct.inductionOn with
    | tmul c y =>
      change c ⊗ₜ[K] A.sgn y.1 = (Int.negOnePow h : ℤ) • (c ⊗ₜ[K] y.1)
      rw [A.sgn_deg h q y.1 y.2]
      exact map_zsmul (TensorProduct.mk K L A.V c) (Int.negOnePow h : ℤ) y.1
    | add t₁ t₂ h₁ h₂ =>
      change A.sgn.baseChange L ((A.deg h q).subtype.baseChange L (t₁ + t₂)) =
        (Int.negOnePow h : ℤ) • ((A.deg h q).subtype.baseChange L (t₁ + t₂))
      rw [map_add, map_add, smul_add, h₁, h₂]

@[simp] theorem baseChange_d_tmul {L : Type} [Field L] [Algebra K L]
    (A : GComplex K) (c : L) (x : A.V) :
    (A.baseChange L).d (c ⊗ₜ[K] x) = c ⊗ₜ[K] A.d x :=
  rfl

@[simp] theorem baseChange_sgn_tmul {L : Type} [Field L] [Algebra K L]
    (A : GComplex K) (c : L) (x : A.V) :
    (A.baseChange L).sgn (c ⊗ₜ[K] x) = c ⊗ₜ[K] A.sgn x :=
  rfl

/-- Scalar extension of a chain map `φ : A → B`. -/
def Hom.baseChange (L : Type) [Field L] [Algebra K L] {A B : GComplex K} (φ : GComplex.Hom A B) :
    GComplex.Hom (A.baseChange L) (B.baseChange L) where
  f := φ.f.baseChange L
  comm := by
    change φ.f.baseChange L ∘ₗ A.d.baseChange L = B.d.baseChange L ∘ₗ φ.f.baseChange L
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, φ.comm]
  deg_le h q x hx := by
    obtain ⟨t, rfl⟩ := hx
    induction t using TensorProduct.inductionOn with
    | tmul c y =>
      exact ⟨c ⊗ₜ[K] ⟨φ.f y.1, φ.deg_le h q y.2⟩, rfl⟩
    | add t₁ t₂ h₁ h₂ =>
      change (φ.f.baseChange L) ((A.deg h q).subtype.baseChange L (t₁ + t₂)) ∈
        (B.baseChange L).deg h q
      rw [map_add, map_add]
      exact Submodule.add_mem _ h₁ h₂

@[simp] theorem Hom.baseChange_f_tmul {L : Type} [Field L] [Algebra K L]
    {A B : GComplex K} (φ : GComplex.Hom A B) (c : L) (x : A.V) :
    (φ.baseChange L).f (c ⊗ₜ[K] x) = c ⊗ₜ[K] φ.f x :=
  rfl

/-- Canonical `L`-linear map `(L ⊗[K] M) ⊗[L] (L ⊗[K] N) → L ⊗[K] (M ⊗[K] N)` sending
`(a ⊗ x) ⊗ (b ⊗ y)` to `(a * b) ⊗ (x ⊗ y)`. -/
def baseChangeTensorLin (L : Type) [Field L] [Algebra K L]
    (M N : Type) [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] :
    ((L ⊗[K] M) ⊗[L] (L ⊗[K] N)) →ₗ[L] (L ⊗[K] (M ⊗[K] N)) :=
  TensorProduct.lift <|
    LinearMap.liftBaseChange L
      { toFun := fun x =>
          LinearMap.liftBaseChange L
            { toFun := fun y => (1 : L) ⊗ₜ[K] (x ⊗ₜ[K] y)
              map_add' := fun y₁ y₂ => by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
              map_smul' := fun r y => by
                simp only [RingHom.id_apply, TensorProduct.tmul_smul] }
        map_add' := fun x₁ x₂ => by
          apply LinearMap.ext
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul b y =>
            simp only [LinearMap.add_apply, LinearMap.liftBaseChange_tmul, LinearMap.coe_mk,
              AddHom.coe_mk, TensorProduct.add_tmul, TensorProduct.tmul_add, smul_add]
          | add z₁ z₂ h₁ h₂ =>
            simp only [LinearMap.add_apply, map_add] at h₁ h₂ ⊢
            rw [h₁, h₂]
        map_smul' := fun r x => by
          apply LinearMap.ext
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul b y =>
            simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.liftBaseChange_tmul,
              LinearMap.coe_mk, AddHom.coe_mk]
            calc b • ((1 : L) ⊗ₜ[K] ((r • x) ⊗ₜ[K] y))
                = b • ((1 : L) ⊗ₜ[K] (r • (x ⊗ₜ[K] y))) := by
                  rw [TensorProduct.smul_tmul' r x y]
              _ = b • (r • ((1 : L) ⊗ₜ[K] (x ⊗ₜ[K] y))) := by rw [TensorProduct.tmul_smul]
              _ = r • (b • ((1 : L) ⊗ₜ[K] (x ⊗ₜ[K] y))) := smul_comm b r _
          | add z₁ z₂ h₁ h₂ =>
            simp only [RingHom.id_apply, LinearMap.smul_apply, map_add] at h₁ h₂ ⊢
            rw [h₁, h₂] }

@[simp] theorem baseChangeTensorLin_tmul {L : Type} [Field L] [Algebra K L]
    (M N : Type) [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (a b : L) (x : M) (y : N) :
    baseChangeTensorLin L M N ((a ⊗ₜ[K] x) ⊗ₜ[L] (b ⊗ₜ[K] y)) = (a * b) ⊗ₜ[K] (x ⊗ₜ[K] y) := by
  simp only [baseChangeTensorLin, TensorProduct.lift.tmul, LinearMap.liftBaseChange_tmul,
    LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

/-- Canonical chain map `(L ⊗[K] A) ⊗[L] (L ⊗[K] B) → L ⊗[K] (A ⊗[K] B)`. -/
def baseChangeTensorHom (L : Type) [Field L] [Algebra K L] (A B : GComplex K) :
    GComplex.Hom ((A.baseChange L).tensor (B.baseChange L)) ((A.tensor B).baseChange L) where
  f := baseChangeTensorLin L A.V B.V
  comm := by
    apply TensorProduct.ext'
    intro u v
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ =>
      change baseChangeTensorLin L A.V B.V (((A.baseChange L).tensor (B.baseChange L)).d
        ((u₁ + u₂) ⊗ₜ[L] v)) =
        ((A.tensor B).baseChange L).d (baseChangeTensorLin L A.V B.V ((u₁ + u₂) ⊗ₜ[L] v))
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | tmul a x =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ =>
        change baseChangeTensorLin L A.V B.V (((A.baseChange L).tensor (B.baseChange L)).d
          ((a ⊗ₜ[K] x) ⊗ₜ[L] (v₁ + v₂))) =
          ((A.tensor B).baseChange L).d
            (baseChangeTensorLin L A.V B.V ((a ⊗ₜ[K] x) ⊗ₜ[L] (v₁ + v₂)))
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
      | tmul b y =>
        change baseChangeTensorLin L A.V B.V
          (((a ⊗ₜ[K] A.d x) ⊗ₜ[L] (b ⊗ₜ[K] y)) + ((a ⊗ₜ[K] A.sgn x) ⊗ₜ[L] (b ⊗ₜ[K] B.d y))) =
          (A.tensor B).d.baseChange L
            (baseChangeTensorLin L A.V B.V ((a ⊗ₜ[K] x) ⊗ₜ[L] (b ⊗ₜ[K] y)))
        rw [map_add, baseChangeTensorLin_tmul, baseChangeTensorLin_tmul, baseChangeTensorLin_tmul]
        change (a * b) ⊗ₜ[K] (A.d x ⊗ₜ[K] y) + (a * b) ⊗ₜ[K] (A.sgn x ⊗ₜ[K] B.d y) =
          (a * b) ⊗ₜ[K] (A.d x ⊗ₜ[K] y + A.sgn x ⊗ₜ[K] B.d y)
        exact (TensorProduct.tmul_add _ _ _).symm
  deg_le h q := by
    refine GComplex.tensorDeg_le (A.baseChange L) (B.baseChange L) fun a b u v hu hv => ?_
    obtain ⟨tu, rfl⟩ := hu
    obtain ⟨tv, rfl⟩ := hv
    induction tu using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ =>
      change baseChangeTensorLin L A.V B.V
        (((A.deg a b).subtype.baseChange L (u₁ + u₂)) ⊗ₜ[L] _) ∈ baseChangeDeg L (A.tensor B) h q
      rw [map_add, TensorProduct.add_tmul, map_add]
      exact Submodule.add_mem _ h₁ h₂
    | tmul ca x =>
      induction tv using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ =>
        change baseChangeTensorLin L A.V B.V
          (_ ⊗ₜ[L] ((B.deg (h - a) (q - b)).subtype.baseChange L (v₁ + v₂))) ∈
            baseChangeDeg L (A.tensor B) h q
        rw [map_add, TensorProduct.tmul_add, map_add]
        exact Submodule.add_mem _ h₁ h₂
      | tmul cb y =>
        change baseChangeTensorLin L A.V B.V ((ca ⊗ₜ[K] x.1) ⊗ₜ[L] (cb ⊗ₜ[K] y.1)) ∈
          baseChangeDeg L (A.tensor B) h q
        rw [baseChangeTensorLin_tmul]
        exact tmul_mem_baseChangeDeg (ca * cb)
          (GComplex.tmul_mem_tensorDeg A B x.2 y.2 (by omega) (by omega))

@[simp] theorem baseChangeTensorHom_tmul {L : Type} [Field L] [Algebra K L]
    (A B : GComplex K) (a b : L) (x : A.V) (y : B.V) :
    (baseChangeTensorHom L A B).f ((a ⊗ₜ[K] x) ⊗ₜ[L] (b ⊗ₜ[K] y)) = (a * b) ⊗ₜ[K] (x ⊗ₜ[K] y) :=
  baseChangeTensorLin_tmul A.V B.V a b x y

/-! ### 2. Cohomology of a base-changed complex -/

/-- Canonical `L`-linear comparison `L ⊗[K] A.H → (A.baseChange L).H` sending `c ⊗ [x]` to
`[c ⊗ x]`. -/
def baseChangeCohMap (L : Type) [Field L] [Algebra K L] (A : GComplex K) :
    (L ⊗[K] A.H) →ₗ[L] (A.baseChange L).H :=
  letI : Module K (A.baseChange L).H := Module.compHom _ (algebraMap K L)
  letI : IsScalarTower K L (A.baseChange L).H :=
    ⟨fun r a x => by rw [Algebra.smul_def]; exact mul_smul _ _ _⟩
  LinearMap.liftBaseChange L
    (Submodule.liftQ _
      { toFun := fun x => (A.baseChange L).cls ((1 : L) ⊗ₜ[K] x.1)
          (by rw [baseChange_d_tmul, x.2, TensorProduct.tmul_zero])
        map_add' := fun x y => by
          change (A.baseChange L).cls ((1 : L) ⊗ₜ[K] (x.1 + y.1)) _ =
            (A.baseChange L).cls ((1 : L) ⊗ₜ[K] x.1 + (1 : L) ⊗ₜ[K] y.1) _
          exact GComplex.cls_congr (A.baseChange L) _ _ (TensorProduct.tmul_add _ _ _)
        map_smul' := fun r x => by
          change (A.baseChange L).cls ((1 : L) ⊗ₜ[K] (r • x.1)) _ =
            (A.baseChange L).cls ((algebraMap K L r) • ((1 : L) ⊗ₜ[K] x.1)) _
          have hsmul : ((1 : L) ⊗ₜ[K] (r • x.1) : L ⊗[K] A.V) =
              (algebraMap K L r) • ((1 : L) ⊗ₜ[K] x.1) := by
            rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
            symm
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          exact GComplex.cls_congr (A.baseChange L) _ _ hsmul }
      (fun x hx => by
        rcases hx with ⟨y, hy⟩
        change (A.baseChange L).cls ((1 : L) ⊗ₜ[K] x.1) _ = 0
        rw [GComplex.cls_eq_zero_iff_exists]
        exact ⟨(1 : L) ⊗ₜ[K] y, by rw [baseChange_d_tmul, hy]; rfl⟩))

@[simp] theorem baseChangeCohMap_tmul_cls {L : Type} [Field L] [Algebra K L]
    (A : GComplex K) (c : L) {x : A.V} (hx : A.d x = 0) :
    baseChangeCohMap L A (c ⊗ₜ[K] A.cls x hx) =
      (A.baseChange L).cls (c ⊗ₜ[K] x)
        (by rw [baseChange_d_tmul, hx, TensorProduct.tmul_zero]) := by
  have h1 : c ⊗ₜ[K] A.cls x hx = c • ((1 : L) ⊗ₜ[K] A.cls x hx) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1, map_smul]
  have h2 : baseChangeCohMap L A ((1 : L) ⊗ₜ[K] A.cls x hx) =
      (A.baseChange L).cls ((1 : L) ⊗ₜ[K] x)
        (by rw [baseChange_d_tmul, hx, TensorProduct.tmul_zero]) := by
    simp only [baseChangeCohMap, LinearMap.liftBaseChange_one_tmul]
    rfl
  rw [h2]
  exact GComplex.cls_congr (A.baseChange L) _ _
    (by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one])

/-- Every complex over a field admits a linear section of its differential on boundaries. -/
theorem exists_boundary_section (A : GComplex K) :
    ∃ s : A.V →ₗ[K] A.V, ∀ x, A.d (s (A.d x)) = A.d x := by
  obtain ⟨r, hr⟩ := A.d.rangeRestrict.exists_rightInverse_of_surjective A.d.range_rangeRestrict
  obtain ⟨p, hp⟩ := A.d.range.subtype.exists_leftInverse_of_injective A.d.range.ker_subtype
  refine ⟨r ∘ₗ p, fun x => ?_⟩
  have hp' : p (A.d x) = A.d.rangeRestrict x := LinearMap.congr_fun hp (A.d.rangeRestrict x)
  have hr' : A.d (r (A.d.rangeRestrict x)) = A.d x :=
    congrArg Subtype.val (LinearMap.congr_fun hr (A.d.rangeRestrict x))
  simpa only [LinearMap.comp_apply, hp'] using hr'

/-- Over a field `K`, scalar extension commutes with cohomology:
`(L ⊗[K] A.H) ≃ₗ[L] (A.baseChange L).H`. -/
def baseChangeCohEquiv (L : Type) [Field L] [Algebra K L] (A : GComplex K) :
    (L ⊗[K] A.H) ≃ₗ[L] (A.baseChange L).H := by
  let s : A.V →ₗ[K] A.V := (exists_boundary_section A).choose
  have hs : ∀ x, A.d (s (A.d x)) = A.d x := (exists_boundary_section A).choose_spec
  let red : A.V →ₗ[K] A.V := LinearMap.id - A.d ∘ₗ s - s ∘ₗ A.d
  have hred_d : ∀ x, A.d (red x) = 0 := fun x => by
    simp only [red, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub,
      A.d_d, hs, sub_zero, sub_self]
  have hred_bdy : ∀ x, red (A.d x) = 0 := fun x => by
    simp only [red, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, A.d_d,
      map_zero, hs, sub_self]
  let classOf : A.V →ₗ[K] A.H :=
    (Submodule.mkQ _).comp (red.codRestrict A.cocycles hred_d)
  have hclassOf_d : ∀ x, classOf (A.d x) = 0 := fun x =>
    (congrArg (Submodule.mkQ _) (Subtype.ext (hred_bdy x))).trans (map_zero _)
  have hclassOf_cls : ∀ x (hx : A.d x = 0), classOf x = A.cls x hx := fun x hx => by
    change A.cls (red x) (hred_d x) = A.cls x hx
    refine A.cls_eq_of_sub_eq_d _ _ (-s x) ?_
    simp only [red, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hx, map_zero,
      sub_zero, map_neg, sub_sub_cancel_left]
  have hclassOf_dL : ∀ w : L ⊗[K] A.V, classOf.baseChange L (A.d.baseChange L w) = 0 := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul c y =>
      change c ⊗ₜ[K] classOf (A.d y) = 0
      rw [hclassOf_d, TensorProduct.tmul_zero]
    | add w₁ w₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂, add_zero]
  let invMap : (A.baseChange L).H →ₗ[L] (L ⊗[K] A.H) :=
    Submodule.liftQ _ ((classOf.baseChange L).comp (A.baseChange L).cocycles.subtype)
      (fun z hz => by
        rcases hz with ⟨w, hw⟩
        have hzw : z.1 = (A.baseChange L).d w := hw.symm
        change classOf.baseChange L z.1 = 0
        rw [hzw]
        exact hclassOf_dL w)
  refine LinearEquiv.ofLinearMap (baseChangeCohMap L A) invMap ?_ ?_
  · apply LinearMap.ext
    intro u
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    have hinv_eq : invMap ((A.baseChange L).cls v hv) = classOf.baseChange L v := rfl
    change baseChangeCohMap L A (invMap ((A.baseChange L).cls v hv)) = (A.baseChange L).cls v hv
    rw [hinv_eq]
    have hred_closed : ∀ w : L ⊗[K] A.V, (A.baseChange L).d (red.baseChange L w) = 0 := fun w => by
      have h0 : (A.baseChange L).d ∘ₗ red.baseChange L = 0 := by
        change A.d.baseChange L ∘ₗ red.baseChange L = 0
        rw [← LinearMap.baseChange_comp]
        have hK : A.d ∘ₗ red = 0 := LinearMap.ext hred_d
        rw [hK, LinearMap.baseChange_zero]
      exact LinearMap.congr_fun h0 w
    have hcomp : ∀ w : L ⊗[K] A.V,
        baseChangeCohMap L A (classOf.baseChange L w) =
          (A.baseChange L).cls (red.baseChange L w) (hred_closed w) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul c y =>
        change baseChangeCohMap L A (c ⊗ₜ[K] A.cls (red y) (hred_d y)) =
          (A.baseChange L).cls (c ⊗ₜ[K] red y) _
        rw [baseChangeCohMap_tmul_cls]
      | add w₁ w₂ h₁ h₂ =>
        rw [map_add, map_add, h₁, h₂]
        exact GComplex.cls_congr (A.baseChange L) _ _ (map_add _ _ _).symm
    rw [hcomp v]
    refine (A.baseChange L).cls_eq_of_sub_eq_d _ _ (-(s.baseChange L v)) ?_
    have hred_eq : ∀ w : L ⊗[K] A.V, red.baseChange L w =
        w - A.d.baseChange L (s.baseChange L w) - s.baseChange L (A.d.baseChange L w) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul c y =>
        change c ⊗ₜ[K] (y - A.d (s y) - s (A.d y)) =
          c ⊗ₜ[K] y - c ⊗ₜ[K] A.d (s y) - c ⊗ₜ[K] s (A.d y)
        rw [TensorProduct.tmul_sub, TensorProduct.tmul_sub]
      | add v₁ v₂ h₁ h₂ =>
        simp only [map_add]
        rw [h₁, h₂]
        abel
    have hdv : A.d.baseChange L v = 0 := hv
    let v₀ : L ⊗[K] A.V := v
    change A.d.baseChange L (-(s.baseChange L v₀)) = red.baseChange L v₀ - v₀
    rw [hred_eq v₀, hdv, map_zero, sub_zero, map_neg, sub_sub_cancel_left]
  · apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul c u =>
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      change invMap (baseChangeCohMap L A (c ⊗ₜ[K] A.cls x hx)) = c ⊗ₜ[K] A.cls x hx
      rw [baseChangeCohMap_tmul_cls]
      change c ⊗ₜ[K] classOf x = c ⊗ₜ[K] A.cls x hx
      rw [hclassOf_cls x hx]
    | add t₁ t₂ h₁ h₂ =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]

@[simp] theorem baseChangeCohEquiv_tmul_cls {L : Type} [Field L] [Algebra K L]
    (A : GComplex K) (c : L) {x : A.V} (hx : A.d x = 0) :
    baseChangeCohEquiv L A (c ⊗ₜ[K] A.cls x hx) =
      (A.baseChange L).cls (c ⊗ₜ[K] x) (by rw [baseChange_d_tmul, hx, TensorProduct.tmul_zero]) :=
  baseChangeCohMap_tmul_cls A c hx

theorem mapH_baseChange {L : Type} [Field L] [Algebra K L]
    {A B : GComplex K} (φ : GComplex.Hom A B) (x : L ⊗[K] A.H) :
    (φ.baseChange L).mapH (baseChangeCohEquiv L A x) =
      baseChangeCohEquiv L B (φ.mapH.baseChange L x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c u =>
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    have hdv : A.d v = 0 := hv
    change (φ.baseChange L).mapH (baseChangeCohEquiv L A (c ⊗ₜ[K] A.cls v hdv)) =
      baseChangeCohEquiv L B (c ⊗ₜ[K] φ.mapH (A.cls v hdv))
    rw [baseChangeCohEquiv_tmul_cls, Hom.mapH_cls, Hom.mapH_cls, baseChangeCohEquiv_tmul_cls]
    exact GComplex.cls_congr (B.baseChange L) _ _ rfl
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, h₁, h₂]

theorem Hom.QuasiIso.baseChange {L : Type} [Field L] [Algebra K L]
    {A B : GComplex K} {φ : GComplex.Hom A B} (hφ : φ.QuasiIso) :
    (φ.baseChange L).QuasiIso := by
  have heq : (φ.baseChange L).mapH =
      (baseChangeCohEquiv L B).toLinearMap ∘ₗ φ.mapH.baseChange L ∘ₗ
        (baseChangeCohEquiv L A).symm.toLinearMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := (baseChangeCohEquiv L A).surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact mapH_baseChange φ x
  rw [GComplex.Hom.QuasiIso, heq]
  have hbij : Function.Bijective (φ.mapH.baseChange L) :=
    ((LinearEquiv.ofBijective φ.mapH hφ).baseChange K L _ _).bijective
  exact (baseChangeCohEquiv L B).bijective.comp
    (hbij.comp (baseChangeCohEquiv L A).symm.bijective)

private theorem tensor_basis_decomp {L : Type} [Field L] [Algebra K L]
    {M : Type} [AddCommGroup M] [Module K M]
    (b : Module.Basis (Module.Basis.ofVectorSpaceIndex K L) K L) (t : L ⊗[K] M) :
    ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex K L))
      (f : Module.Basis.ofVectorSpaceIndex K L → M),
      t = ∑ i ∈ s, b i ⊗ₜ[K] f i := by
  classical
  induction t using TensorProduct.inductionOn with
  | tmul c x =>
    refine ⟨(b.repr c).support, fun i => (b.repr c i) • x, ?_⟩
    have hc : c = ∑ i ∈ (b.repr c).support, b.repr c i • b i := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr c).symm
    conv_lhs => rw [hc]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.smul_tmul]
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨s₁, f₁, rfl⟩ := h₁
    obtain ⟨s₂, f₂, rfl⟩ := h₂
    refine ⟨s₁ ∪ s₂, fun i => (if i ∈ s₁ then f₁ i else 0) + (if i ∈ s₂ then f₂ i else 0), ?_⟩
    have hsum₁ : ∑ i ∈ s₁, b i ⊗ₜ[K] f₁ i =
        ∑ i ∈ s₁ ∪ s₂, b i ⊗ₜ[K] (if i ∈ s₁ then f₁ i else 0) := by
      rw [← Finset.sum_subset Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun i hi => by simp [hi]
      · intro i _ hi; simp [hi]
    have hsum₂ : ∑ i ∈ s₂, b i ⊗ₜ[K] f₂ i =
        ∑ i ∈ s₁ ∪ s₂, b i ⊗ₜ[K] (if i ∈ s₂ then f₂ i else 0) := by
      rw [← Finset.sum_subset Finset.subset_union_right]
      · refine Finset.sum_congr rfl fun i hi => by simp [hi]
      · intro i _ hi; simp [hi]
    rw [hsum₁, hsum₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => (TensorProduct.tmul_add _ _ _).symm

private theorem basis_tensor_coord_eq_zero {L : Type} [Field L] [Algebra K L]
    {M : Type} [AddCommGroup M] [Module K M]
    (b : Module.Basis (Module.Basis.ofVectorSpaceIndex K L) K L)
    (s : Finset (Module.Basis.ofVectorSpaceIndex K L))
    (f : Module.Basis.ofVectorSpaceIndex K L → M)
    (hsum : (∑ i ∈ s, b i ⊗ₜ[K] f i) = 0) :
    ∀ i ∈ s, f i = 0 := by
  classical
  intro j hj
  let proj : (L ⊗[K] M) →ₗ[K] M := (TensorProduct.lid K M).toLinearMap ∘ₗ (b.coord j).rTensor M
  have h0 : proj (∑ i ∈ s, b i ⊗ₜ[K] f i) = 0 := by rw [hsum, map_zero]
  rw [map_sum] at h0
  have hterm : ∀ i ∈ s, proj (b i ⊗ₜ[K] f i) = if i = j then f j else 0 := by
    intro i _
    change b.repr (b i) j • f i = if i = j then f j else 0
    rw [b.repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hij), hij]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s j] at h0
  simpa [hj] using h0

/-- `baseChangeCohEquiv` maps `L ⊗[K] A.Hdeg h q` onto `(A.baseChange L).Hdeg h q`. -/
theorem baseChangeCohEquiv_map_Hdeg (L : Type) [Field L] [Algebra K L] (A : GComplex K) (h q : ℤ) :
    (LinearMap.range ((A.Hdeg h q).subtype.baseChange L)).map
      (baseChangeCohEquiv L A).toLinearMap = (A.baseChange L).Hdeg h q := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul c u =>
      rcases u with ⟨_, ⟨⟨x, hx⟩, hdeg, rfl⟩⟩
      have hdx : A.d x = 0 := hx
      have hdcx : (A.baseChange L).d (c ⊗ₜ[K] x) = 0 := by
        rw [baseChange_d_tmul, hdx, TensorProduct.tmul_zero]
      change baseChangeCohEquiv L A (c ⊗ₜ[K] A.cls x hdx) ∈ (A.baseChange L).Hdeg h q
      rw [baseChangeCohEquiv_tmul_cls]
      exact ⟨⟨c ⊗ₜ[K] x, hdcx⟩, tmul_mem_baseChangeDeg c hdeg, rfl⟩
    | add t₁ t₂ h₁ h₂ =>
      change baseChangeCohEquiv L A ((A.Hdeg h q).subtype.baseChange L (t₁ + t₂)) ∈
        (A.baseChange L).Hdeg h q
      rw [map_add, map_add]
      exact Submodule.add_mem _ h₁ h₂
  · rintro _ ⟨⟨v, hv⟩, ⟨t, htv⟩, rfl⟩
    let b := Module.Basis.ofVectorSpace K L
    obtain ⟨s, f, rfl⟩ := tensor_basis_decomp b t
    have hv_eq : v = ∑ i ∈ s, b i ⊗ₜ[K] (f i).1 := by
      have h1 := htv.symm
      rw [map_sum] at h1
      exact h1
    have hdv : (∑ i ∈ s, b i ⊗ₜ[K] A.d (f i).1) = 0 := by
      have h0 : (A.baseChange L).d v = 0 := hv
      rw [hv_eq, map_sum] at h0
      exact h0
    have hdi : ∀ i ∈ s, A.d (f i).1 = 0 :=
      basis_tensor_coord_eq_zero b s (fun i => A.d (f i).1) hdv
    let w : L ⊗[K] A.H :=
      ∑ i ∈ s.attach, b i.1 ⊗ₜ[K] A.cls (f i.1).1 (hdi i.1 i.2)
    refine ⟨w, ?_, ?_⟩
    · refine ⟨∑ i ∈ s.attach, b i.1 ⊗ₜ[K]
        ⟨A.cls (f i.1).1 (hdi i.1 i.2), ⟨⟨(f i.1).1, hdi i.1 i.2⟩, (f i.1).2, rfl⟩⟩, ?_⟩
      rw [map_sum]
      rfl
    · change baseChangeCohEquiv L A w = (A.baseChange L).cls v hv
      simp only [w, map_sum, baseChangeCohEquiv_tmul_cls]
      have hsum_cls : ∀ (T : Finset {i // i ∈ s}),
          (∑ i ∈ T, (A.baseChange L).cls (b i.1 ⊗ₜ[K] (f i.1).1)
            (by rw [baseChange_d_tmul, hdi i.1 i.2, TensorProduct.tmul_zero])) =
          (A.baseChange L).cls (∑ i ∈ T, b i.1 ⊗ₜ[K] (f i.1).1)
            (by
              rw [map_sum]
              exact Finset.sum_eq_zero fun i _ => by
                rw [baseChange_d_tmul, hdi i.1 i.2, TensorProduct.tmul_zero]) := by
        classical
        intro T
        induction T using Finset.induction_on with
        | empty => rfl
        | insert a T ha ih =>
          rw [Finset.sum_insert ha, ih]
          exact GComplex.cls_congr (A.baseChange L) _ _
            (Finset.sum_insert (f := fun i : {i // i ∈ s} => (b i.1 ⊗ₜ[K] (f i.1).1 : L ⊗[K] A.V))
              ha).symm
      rw [hsum_cls s.attach]
      refine GComplex.cls_congr (A.baseChange L) _ _ ?_
      rw [hv_eq]
      exact Finset.sum_attach s (fun i => b i ⊗ₜ[K] (f i).1)

/-- Bidegree-`(h, q)` cohomology commutes with scalar extension:
`(L ⊗[K] A.Hdeg h q) ≃ₗ[L] (A.baseChange L).Hdeg h q`. -/
def baseChangeHdegEquiv (L : Type) [Field L] [Algebra K L] (A : GComplex K) (h q : ℤ) :
    (L ⊗[K] A.Hdeg h q) ≃ₗ[L] (A.baseChange L).Hdeg h q :=
  (LinearEquiv.ofInjective ((A.Hdeg h q).subtype.baseChange L)
    (Module.Flat.lTensor_preserves_injective_linearMap (A.Hdeg h q).subtype
      (Submodule.subtype_injective _))).trans <|
    (Submodule.equivMapOfInjective (baseChangeCohEquiv L A).toLinearMap
      (baseChangeCohEquiv L A).injective _).trans
      (LinearEquiv.ofEq _ _ (baseChangeCohEquiv_map_Hdeg L A h q))

theorem Hdeg_baseChange_eq_bot {L : Type} [Field L] [Algebra K L]
    {A : GComplex K} {h q : ℤ} (hbot : A.Hdeg h q = ⊥) :
    (A.baseChange L).Hdeg h q = ⊥ := by
  have : Subsingleton (A.Hdeg h q) := by
    rw [hbot]
    infer_instance
  have : Subsingleton (L ⊗[K] A.Hdeg h q) := inferInstance
  have : Subsingleton ((A.baseChange L).Hdeg h q) :=
    (baseChangeHdegEquiv L A h q).symm.toEquiv.subsingleton
  exact Submodule.subsingleton_iff_eq_bot.mp this

theorem finite_Hdeg_baseChange {L : Type} [Field L] [Algebra K L]
    {A : GComplex K} {h q : ℤ} [Module.Finite K (A.Hdeg h q)] :
    Module.Finite L ((A.baseChange L).Hdeg h q) :=
  Module.Finite.equiv (baseChangeHdegEquiv L A h q)

private def tensorFinEquiv (L : Type) [Field L] [Algebra K L] (n : ℕ) :
    (L ⊗[K] (Fin n → K)) ≃ₗ[L] (Fin n → L) :=
  LinearEquiv.ofLinearMap
    (LinearMap.liftBaseChange L
      { toFun := fun f i => algebraMap K L (f i)
        map_add' := fun f g => funext fun i => map_add _ _ _
        map_smul' := fun r f => funext fun i => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def, map_mul] })
    { toFun := fun g => ∑ i : Fin n, g i ⊗ₜ[K] Pi.single i (1 : K)
      map_add' := fun g₁ g₂ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => TensorProduct.add_tmul _ _ _
      map_smul' := fun c g => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (c * g i) ⊗ₜ[K] (Pi.single i (1 : K) : Fin n → K) =
          c • (g i ⊗ₜ[K] (Pi.single i (1 : K) : Fin n → K))
        rw [TensorProduct.smul_tmul', smul_eq_mul] }
    (LinearMap.ext fun g => funext fun j => by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
        LinearMap.liftBaseChange_tmul, LinearMap.id_apply]
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact (hj (Finset.mem_univ j)).elim)
    (LinearMap.ext fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul c f =>
        simp only [LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, LinearMap.coe_mk,
          AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, LinearMap.id_apply]
        have hf : f = ∑ i : Fin n, f i • Pi.single i (1 : K) := by
          ext j
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        conv_rhs => rw [hf, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
      | add t₁ t₂ h₁ h₂ =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at h₁ h₂ ⊢
        rw [h₁, h₂])

theorem finrank_Hdeg_baseChange (L : Type) [Field L] [Algebra K L]
    (A : GComplex K) (h q : ℤ) [Module.Finite K (A.Hdeg h q)] :
    Module.finrank L ((A.baseChange L).Hdeg h q) = Module.finrank K (A.Hdeg h q) := by
  rw [← (baseChangeHdegEquiv L A h q).finrank_eq]
  let eK := (Module.finBasis K (A.Hdeg h q)).equivFun
  let eL : (L ⊗[K] A.Hdeg h q) ≃ₗ[L] (Fin (Module.finrank K (A.Hdeg h q)) → L) :=
    (eK.baseChange K L _ _).trans (tensorFinEquiv L (Module.finrank K (A.Hdeg h q)))
  rw [eL.finrank_eq, Module.finrank_fin_fun]

/-! ### 3. Scalar restriction of bigraded complexes (for `DGCat.Generates`) -/

/-- Restrict scalars of a bigraded complex from `L` to `K`, keeping the underlying abelian group
and differential unchanged. -/
def restrictScalars {L : Type} [Field L] (A : GComplex L) (K : Type) [Field K]
    [Algebra K L] : GComplex K :=
  letI : Module K A.V := Module.compHom A.V (algebraMap K L)
  letI : IsScalarTower K L A.V := ⟨fun r a x => by rw [Algebra.smul_def]; exact mul_smul _ _ _⟩
  { V := A.V
    acg := A.acg
    mod := inferInstance
    deg := fun h q => (A.deg h q).restrictScalars K
    d := A.d.restrictScalars K
    sgn := A.sgn.restrictScalars K
    isInternal := A.isInternal
    d_sq := LinearMap.ext fun x => LinearMap.congr_fun A.d_sq x
    d_deg := fun h q x hx => A.d_deg h q x hx
    sgn_deg := fun h q x hx => A.sgn_deg h q x hx }

/-- Restrict scalars of a chain map from `L` to `K`. -/
def Hom.restrictScalars {L : Type} [Field L] {A B : GComplex L} (φ : GComplex.Hom A B)
    (K : Type) [Field K] [Algebra K L] :
    GComplex.Hom (A.restrictScalars K) (B.restrictScalars K) :=
  letI : Module K A.V := (A.restrictScalars K).mod
  letI : Module K B.V := (B.restrictScalars K).mod
  letI : IsScalarTower K L A.V := ⟨fun r a x => by rw [Algebra.smul_def]; exact mul_smul _ _ _⟩
  letI : IsScalarTower K L B.V := ⟨fun r a x => by rw [Algebra.smul_def]; exact mul_smul _ _ _⟩
  { f := φ.f.restrictScalars K
    comm := LinearMap.ext fun x => LinearMap.congr_fun φ.comm x
    deg_le := fun h q _ hx => φ.deg_le h q hx }

theorem Hom.quasiIso_restrictScalars_iff {L : Type} [Field L] {A B : GComplex L}
    (φ : GComplex.Hom A B) (K : Type) [Field K] [Algebra K L] :
    (φ.restrictScalars K).QuasiIso ↔ φ.QuasiIso :=
  Iff.rfl

end GComplex

/-! ### 4. Base change of dg categories, dg functors, and `Generates` -/

namespace DGCat

variable {K : Type} [Field K]

/-- Scalar extension `C.baseChange L` of a dg category along a field extension `K → L`. -/
def baseChange (L : Type) [Field L] [Algebra K L] (C : DGCat K) : DGCat L where
  Obj := C.Obj
  Hom a b := (C.Hom a b).baseChange L
  comp a b c := ((C.comp a b c).baseChange L).comp
    (GComplex.baseChangeTensorHom L (C.Hom b c) (C.Hom a b))
  id a := (1 : L) ⊗ₜ[K] C.id a
  id_deg a := GComplex.tmul_mem_baseChangeDeg 1 (C.id_deg a)
  id_closed a := by rw [GComplex.baseChange_d_tmul, C.id_closed, TensorProduct.tmul_zero]
  id_comp a b f := by
    induction f using TensorProduct.inductionOn with
    | add f₁ f₂ h₁ h₂ =>
      change ((C.comp a b b).baseChange L).f
        ((GComplex.baseChangeTensorHom L (C.Hom b b) (C.Hom a b)).f
          (((1 : L) ⊗ₜ[K] C.id b) ⊗ₜ[L] (f₁ + f₂))) = f₁ + f₂
      rw [TensorProduct.tmul_add, map_add, map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | tmul c x =>
      change ((C.comp a b b).baseChange L).f
        ((GComplex.baseChangeTensorHom L (C.Hom b b) (C.Hom a b)).f
          (((1 : L) ⊗ₜ[K] C.id b) ⊗ₜ[L] (c ⊗ₜ[K] x))) = c ⊗ₜ[K] x
      rw [GComplex.baseChangeTensorHom_tmul, one_mul, GComplex.Hom.baseChange_f_tmul, C.id_comp]
  comp_id a b f := by
    induction f using TensorProduct.inductionOn with
    | add f₁ f₂ h₁ h₂ =>
      change ((C.comp a a b).baseChange L).f
        ((GComplex.baseChangeTensorHom L (C.Hom a b) (C.Hom a a)).f
          ((f₁ + f₂) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] C.id a))) = f₁ + f₂
      rw [TensorProduct.add_tmul, map_add, map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | tmul c x =>
      change ((C.comp a a b).baseChange L).f
        ((GComplex.baseChangeTensorHom L (C.Hom a b) (C.Hom a a)).f
          ((c ⊗ₜ[K] x) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] C.id a))) = c ⊗ₜ[K] x
      rw [GComplex.baseChangeTensorHom_tmul, mul_one, GComplex.Hom.baseChange_f_tmul, C.comp_id]
  assoc a b c e f g h := by
    induction f using TensorProduct.inductionOn with
    | add f₁ f₂ hf₁ hf₂ =>
      change ((C.comp a b e).baseChange L).f
        ((GComplex.baseChangeTensorHom L _ _).f
          ((((C.comp b c e).baseChange L).f
            ((GComplex.baseChangeTensorHom L _ _).f (h ⊗ₜ[L] g))) ⊗ₜ[L] (f₁ + f₂))) =
        ((C.comp a c e).baseChange L).f
          ((GComplex.baseChangeTensorHom L _ _).f
            (h ⊗ₜ[L] (((C.comp a b c).baseChange L).f
              ((GComplex.baseChangeTensorHom L _ _).f (g ⊗ₜ[L] (f₁ + f₂))))))
      simp only [TensorProduct.tmul_add, map_add]
      exact congrArg₂ (· + ·) hf₁ hf₂
    | tmul cf xf =>
      induction g using TensorProduct.inductionOn with
      | add g₁ g₂ hg₁ hg₂ =>
        change ((C.comp a b e).baseChange L).f
          ((GComplex.baseChangeTensorHom L _ _).f
            ((((C.comp b c e).baseChange L).f
              ((GComplex.baseChangeTensorHom L _ _).f (h ⊗ₜ[L] (g₁ + g₂)))) ⊗ₜ[L]
                (cf ⊗ₜ[K] xf))) =
          ((C.comp a c e).baseChange L).f
            ((GComplex.baseChangeTensorHom L _ _).f
              (h ⊗ₜ[L] (((C.comp a b c).baseChange L).f
                ((GComplex.baseChangeTensorHom L _ _).f ((g₁ + g₂) ⊗ₜ[L] (cf ⊗ₜ[K] xf))))))
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add]
        exact congrArg₂ (· + ·) hg₁ hg₂
      | tmul cg xg =>
        induction h using TensorProduct.inductionOn with
        | add h₁ h₂ hh₁ hh₂ =>
          change ((C.comp a b e).baseChange L).f
            ((GComplex.baseChangeTensorHom L _ _).f
              ((((C.comp b c e).baseChange L).f
                ((GComplex.baseChangeTensorHom L _ _).f ((h₁ + h₂) ⊗ₜ[L] (cg ⊗ₜ[K] xg)))) ⊗ₜ[L]
                  (cf ⊗ₜ[K] xf))) =
            ((C.comp a c e).baseChange L).f
              ((GComplex.baseChangeTensorHom L _ _).f
                ((h₁ + h₂) ⊗ₜ[L] (((C.comp a b c).baseChange L).f
                  ((GComplex.baseChangeTensorHom L _ _).f
                    ((cg ⊗ₜ[K] xg) ⊗ₜ[L] (cf ⊗ₜ[K] xf))))))
          simp only [TensorProduct.add_tmul, map_add]
          exact congrArg₂ (· + ·) hh₁ hh₂
        | tmul ch xh =>
          have step : ∀ {u v w : C.Obj} (c₁ c₂ : L) (x₁ : (C.Hom v w).V) (x₂ : (C.Hom u v).V),
              ((C.comp u v w).baseChange L).f
                ((GComplex.baseChangeTensorHom L (C.Hom v w) (C.Hom u v)).f
                  ((c₁ ⊗ₜ[K] x₁) ⊗ₜ[L] (c₂ ⊗ₜ[K] x₂))) =
                (c₁ * c₂) ⊗ₜ[K] (C.comp u v w).f (x₁ ⊗ₜ[K] x₂) := by
            intro u v w c₁ c₂ x₁ x₂
            rw [GComplex.baseChangeTensorHom_tmul]
            rfl
          change ((C.comp a b e).baseChange L).f
            ((GComplex.baseChangeTensorHom L _ _).f
              ((((C.comp b c e).baseChange L).f
                ((GComplex.baseChangeTensorHom L _ _).f
                  ((ch ⊗ₜ[K] xh) ⊗ₜ[L] (cg ⊗ₜ[K] xg)))) ⊗ₜ[L] (cf ⊗ₜ[K] xf))) =
            ((C.comp a c e).baseChange L).f
              ((GComplex.baseChangeTensorHom L _ _).f
                ((ch ⊗ₜ[K] xh) ⊗ₜ[L]
                  (((C.comp a b c).baseChange L).f
                    ((GComplex.baseChangeTensorHom L _ _).f
                      ((cg ⊗ₜ[K] xg) ⊗ₜ[L] (cf ⊗ₜ[K] xf))))))
          rw [step ch cg xh xg, step (ch * cg) cf _ xf, step cg cf xg xf, step ch (cg * cf) xh _,
            mul_assoc, C.assoc]

/-- Scalar extension of a dg functor along a field extension `K → L`. -/
def DGFunctor.baseChange (L : Type) [Field L] [Algebra K L] {C D : DGCat K} (F : DGFunctor C D) :
    DGFunctor (C.baseChange L) (D.baseChange L) where
  obj := F.obj
  map a b := (F.map a b).baseChange L
  map_id a := by
    change (1 : L) ⊗ₜ[K] (F.map a a).f (C.id a) = (1 : L) ⊗ₜ[K] D.id (F.obj a)
    rw [F.map_id]
  map_comp a b c f g := by
    induction f using TensorProduct.inductionOn with
    | add f₁ f₂ hf₁ hf₂ =>
      change ((F.map a c).baseChange L).f
        (((C.comp a b c).baseChange L).f
          ((GComplex.baseChangeTensorHom L _ _).f (g ⊗ₜ[L] (f₁ + f₂)))) =
        ((D.comp (F.obj a) (F.obj b) (F.obj c)).baseChange L).f
          ((GComplex.baseChangeTensorHom L _ _).f
            ((((F.map b c).baseChange L).f g) ⊗ₜ[L]
              (((F.map a b).baseChange L).f (f₁ + f₂))))
      simp only [TensorProduct.tmul_add, map_add]
      exact congrArg₂ (· + ·) hf₁ hf₂
    | tmul cf xf =>
      induction g using TensorProduct.inductionOn with
      | add g₁ g₂ hg₁ hg₂ =>
        change ((F.map a c).baseChange L).f
          (((C.comp a b c).baseChange L).f
            ((GComplex.baseChangeTensorHom L _ _).f ((g₁ + g₂) ⊗ₜ[L] (cf ⊗ₜ[K] xf)))) =
          ((D.comp (F.obj a) (F.obj b) (F.obj c)).baseChange L).f
            ((GComplex.baseChangeTensorHom L _ _).f
              ((((F.map b c).baseChange L).f (g₁ + g₂)) ⊗ₜ[L]
                (((F.map a b).baseChange L).f (cf ⊗ₜ[K] xf))))
        simp only [TensorProduct.add_tmul, map_add]
        exact congrArg₂ (· + ·) hg₁ hg₂
      | tmul cg xg =>
        change ((F.map a c).baseChange L).f
          (((C.comp a b c).baseChange L).f
            ((GComplex.baseChangeTensorHom L _ _).f ((cg ⊗ₜ[K] xg) ⊗ₜ[L] (cf ⊗ₜ[K] xf)))) =
          ((D.comp (F.obj a) (F.obj b) (F.obj c)).baseChange L).f
            ((GComplex.baseChangeTensorHom L _ _).f
              ((((F.map b c).baseChange L).f (cg ⊗ₜ[K] xg)) ⊗ₜ[L]
                (((F.map a b).baseChange L).f (cf ⊗ₜ[K] xf))))
        rw [GComplex.baseChangeTensorHom_tmul]
        change (cg * cf) ⊗ₜ[K] (F.map a c).f ((C.comp a b c).f (xg ⊗ₜ[K] xf)) =
          ((D.comp (F.obj a) (F.obj b) (F.obj c)).baseChange L).f
            ((GComplex.baseChangeTensorHom L _ _).f
              ((cg ⊗ₜ[K] (F.map b c).f xg) ⊗ₜ[L] (cf ⊗ₜ[K] (F.map a b).f xf)))
        rw [GComplex.baseChangeTensorHom_tmul]
        change (cg * cf) ⊗ₜ[K] (F.map a c).f ((C.comp a b c).f (xg ⊗ₜ[K] xf)) =
          (cg * cf) ⊗ₜ[K] (D.comp (F.obj a) (F.obj b) (F.obj c)).f
            ((F.map b c).f xg ⊗ₜ[K] (F.map a b).f xf)
        rw [F.map_comp]

theorem DGFunctor.IsQuasiFullyFaithful.baseChange {L : Type} [Field L] [Algebra K L]
    {C D : DGCat K} {F : DGFunctor C D} (hF : F.IsQuasiFullyFaithful) :
    (F.baseChange L).IsQuasiFullyFaithful :=
  fun a b => (hF a b).baseChange

/-- Action chain map for restricting a right module over `C.baseChange L` to `C`. -/
def RightModule.restrictBaseChangeAct {L : Type} [Field L] [Algebra K L]
    {C : DGCat K} (M : (C.baseChange L).RightModule) (a b : C.Obj) :
    GComplex.Hom (((M.obj b).restrictScalars K).tensor (C.Hom a b))
      ((M.obj a).restrictScalars K) := by
  letI : Module K (M.obj a).V := ((M.obj a).restrictScalars K).mod
  letI : Module K (M.obj b).V := ((M.obj b).restrictScalars K).mod
  let bil : (M.obj b).V →ₗ[K] (C.Hom a b).V →ₗ[K] (M.obj a).V :=
    { toFun := fun x =>
        { toFun := fun f => (M.act a b).f (x ⊗ₜ[L] ((1 : L) ⊗ₜ[K] f))
          map_add' := fun f₁ f₂ => by
            have hadd : ((1 : L) ⊗ₜ[K] (f₁ + f₂) : L ⊗[K] (C.Hom a b).V) =
                ((1 : L) ⊗ₜ[K] f₁) + ((1 : L) ⊗ₜ[K] f₂) := TensorProduct.tmul_add _ _ _
            change (M.act a b).f (x ⊗ₜ[L] ((1 : L) ⊗ₜ[K] (f₁ + f₂))) = _
            rw [hadd, TensorProduct.tmul_add, map_add]
          map_smul' := fun r f => by
            have hsmul : ((1 : L) ⊗ₜ[K] (r • f) : L ⊗[K] (C.Hom a b).V) =
                (algebraMap K L r) • ((1 : L) ⊗ₜ[K] f) := by
              rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
              symm
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            change (M.act a b).f (x ⊗ₜ[L] ((1 : L) ⊗ₜ[K] (r • f))) =
              (algebraMap K L r) • (M.act a b).f (x ⊗ₜ[L] ((1 : L) ⊗ₜ[K] f))
            rw [hsmul, TensorProduct.tmul_smul, map_smul] }
      map_add' := fun x₁ x₂ => LinearMap.ext fun f => by
        change (M.act a b).f ((x₁ + x₂) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] f)) =
          (M.act a b).f (x₁ ⊗ₜ[L] ((1 : L) ⊗ₜ[K] f)) + (M.act a b).f (x₂ ⊗ₜ[L] ((1 : L) ⊗ₜ[K] f))
        exact (congrArg (M.act a b).f (TensorProduct.add_tmul _ _ _)).trans
          (map_add (M.act a b).f _ _)
      map_smul' := fun r x => LinearMap.ext fun f => by
        change (M.act a b).f (((algebraMap K L r) • x) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] f)) =
          (algebraMap K L r) • (M.act a b).f (x ⊗ₜ[L] ((1 : L) ⊗ₜ[K] f))
        exact (congrArg (M.act a b).f (TensorProduct.smul_tmul' _ _ _).symm).trans
          (map_smul (M.act a b).f _ _) }
  exact
    { f := TensorProduct.lift bil
      comm := by
        apply TensorProduct.ext'
        intro x f
        have h := LinearMap.congr_fun (M.act a b).comm (x ⊗ₜ[L] ((1 : L) ⊗ₜ[K] f))
        simp only [LinearMap.comp_apply, GComplex.tensor_d_tmul, map_add] at h
        exact h
      deg_le := fun h q => by
        refine GComplex.tensorDeg_le ((M.obj b).restrictScalars K) (C.Hom a b)
          fun h₁ q₁ x f hx hf => ?_
        exact (M.act a b).deg_le h q
          (GComplex.tmul_mem_tensorDeg (M.obj b) ((C.baseChange L).Hom a b)
            hx (GComplex.tmul_mem_baseChangeDeg (1 : L) hf) (by omega) (by omega)) }

/-- Restrict a right module over `C.baseChange L` to a right module over `C` by restricting scalars
on each value complex and acting through `f ↦ 1 ⊗ₜ f`. -/
def RightModule.restrictBaseChange {L : Type} [Field L] [Algebra K L]
    {C : DGCat K} (M : (C.baseChange L).RightModule) :
    C.RightModule where
  obj a := (M.obj a).restrictScalars K
  act a b := M.restrictBaseChangeAct a b
  act_id a x := M.act_id a x
  act_act a b c f g x := by
    change (M.act a b).f (((M.act b c).f (x ⊗ₜ[L] ((1 : L) ⊗ₜ[K] g))) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] f)) =
      (M.act a c).f (x ⊗ₜ[L] ((1 : L) ⊗ₜ[K] (C.comp a b c).f (g ⊗ₜ[K] f)))
    have h := M.act_act a b c ((1 : L) ⊗ₜ[K] f) ((1 : L) ⊗ₜ[K] g) x
    have hcomp : ((C.baseChange L).comp a b c).f (((1 : L) ⊗ₜ[K] g) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] f)) =
        (1 : L) ⊗ₜ[K] (C.comp a b c).f (g ⊗ₜ[K] f) := by
      change ((C.comp a b c).baseChange L).f
        ((GComplex.baseChangeTensorHom L _ _).f (((1 : L) ⊗ₜ[K] g) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] f))) = _
      rw [GComplex.baseChangeTensorHom_tmul, mul_one]
      rfl
    rw [hcomp] at h
    exact h

/-- Restrict a morphism of right modules over `C.baseChange L` to `C`. -/
def RightModule.Hom.restrictBaseChange {L : Type} [Field L] [Algebra K L]
    {C : DGCat K} {M M' : (C.baseChange L).RightModule} (φ : M.Hom M') :
    M.restrictBaseChange.Hom M'.restrictBaseChange where
  app a := (φ.app a).restrictScalars K
  natural a b f x := φ.natural a b ((1 : L) ⊗ₜ[K] f) x

/-- Generation of a dg category is preserved by scalar extension along a field extension `K → L`. -/
theorem Generates.baseChange {L : Type} [Field L] [Algebra K L]
    {C : DGCat K} {S : Set C.Obj} (hS : C.Generates S) :
    (C.baseChange L).Generates S := by
  intro M M' φ hφ c
  exact (GComplex.Hom.quasiIso_restrictScalars_iff (φ.app c) K).mp
    (hS M.restrictBaseChange M'.restrictBaseChange φ.restrictBaseChange
      (fun s hs => (GComplex.Hom.quasiIso_restrictScalars_iff (φ.app s) K).mpr (hφ s hs)) c)

end DGCat

end ExoticS4
