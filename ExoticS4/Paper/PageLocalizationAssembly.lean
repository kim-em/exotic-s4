module

public import ExoticS4.Paper.PageEndComparisonWiring
public import ExoticS4.Paper.PageQuotientFaithfulness
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.CategoryTheory.Triangulated.HomExact
import all ExoticS4.Lib.Annular.PerverseDG

/-! # Page localization and `DetectionPageSewing` fraction assembly

F 3148–3179, X 1998–2028. Bridge `PageFractionMap` with Mathlib's module
localization (`LocalizedModule`, `IsLocalizedModule`, `IsBaseChange`), establish
stability of `PageFractionMap` across finite direct sums, shifts, retracts,
five-lemma extensions, and thick triangulated envelopes, and wire
`PageEndComparisonWiring` and `PageQuotientFaithfulness` directly into
`DetectionPageSewing`, `PageQuotientComparison`, and `PageSourceFractions`.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Pretriangulated Preadditive Limits ZeroObject TauCeti MvPolynomial
open scoped TensorProduct

namespace ExoticS4

open Strict.LowerWidth

/-! ## Section 1: `PageFractionMap` localization isomorphisms and algebraic stability -/

namespace PageFractionMap

section Localization

variable {k : Type} [Field k] {R : Type} [CommRing R] {D : Submonoid R}
  {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {f : V →ₗ[k] W}

private theorem algebraMap_mul_mk_one (d : D) :
    algebraMap R (Localization D) d.val * Localization.mk 1 d = 1 := by
  rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul,
    Localization.mk_self]

private theorem mk_one_mul_algebraMap (d : D) :
    Localization.mk 1 d * algebraMap R (Localization D) d.val = 1 := by
  rw [mul_comm, algebraMap_mul_mk_one]

private theorem mk_smul_cancel {M : Type} [AddCommGroup M] [Module R M] (v : M) (d : D) :
    LocalizedModule.mk (d.val • v) d = LocalizedModule.mk v (1 : D) :=
  LocalizedModule.mk_eq.mpr ⟨1, by simp only [Submonoid.smul_def, one_smul]⟩

private theorem isLocalizedModule_map_mk {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (h : M →ₗ[R] N) (v : M) (d : D) :
    IsLocalizedModule.map D (LocalizedModule.mkLinearMap D M)
      (LocalizedModule.mkLinearMap D N) h (LocalizedModule.mk v d) =
      LocalizedModule.mk (h v) d := by
  apply (IsLocalizedModule.smul_inj (S := D) (LocalizedModule.mkLinearMap D N) d _ _).mp
  change d.val • IsLocalizedModule.map D (LocalizedModule.mkLinearMap D M)
      (LocalizedModule.mkLinearMap D N) h (LocalizedModule.mk v d) =
    d.val • LocalizedModule.mk (h v) d
  rw [← LinearMap.map_smul, LocalizedModule.smul'_mk, mk_smul_cancel,
    LocalizedModule.smul'_mk, mk_smul_cancel]
  exact IsLocalizedModule.map_apply D (LocalizedModule.mkLinearMap D M)
    (LocalizedModule.mkLinearMap D N) h v

/-- The `R`-module structure on `V` induced by `P.ordinaryAction`. -/
@[instance_reducible]
def ordinaryModule (P : PageFractionMap D f) : Module R V :=
  Module.compHom V P.ordinaryAction

/-- The `Localization D`-module structure on `W` induced by `P.fractionAction`. -/
@[instance_reducible]
def fractionModule (P : PageFractionMap D f) : Module (Localization D) W :=
  Module.compHom W P.fractionAction

/-- The `R`-module structure on `W` obtained by restricting `P.fractionAction`
along `algebraMap R (Localization D)`. -/
@[instance_reducible]
def targetRModule (P : PageFractionMap D f) : Module R W :=
  Module.compHom W (P.fractionAction.comp (algebraMap R (Localization D)))

/-- The `R`-action from `P.ordinaryAction` commutes with the `k`-action on `V`. -/
theorem smulCommClass_R_k_V (P : PageFractionMap D f) :
    let := P.ordinaryModule
    SMulCommClass R k V := by
  let := P.ordinaryModule
  exact ⟨fun r c v => (P.ordinaryAction r).map_smul c v⟩

/-- Compatibility tower `R → Localization D → End W` for `P.fractionAction`. -/
theorem isScalarTower_R_loc_W (P : PageFractionMap D f) :
    let := P.targetRModule
    let := P.fractionModule
    IsScalarTower R (Localization D) W := by
  let := P.targetRModule
  let := P.fractionModule
  refine ⟨fun r a w => ?_⟩
  rw [Algebra.smul_def]
  change P.fractionAction (algebraMap R (Localization D) r * a) w =
    P.fractionAction (algebraMap R (Localization D) r) (P.fractionAction a w)
  rw [map_mul, mul_apply_eq_comp]

/-- View the `k`-linear map `f` as an `R`-linear map for the actions in `P`. -/
def toRLinearMap (P : PageFractionMap D f) :
    let := P.ordinaryModule
    let := P.targetRModule
    V →ₗ[R] W :=
  let := P.ordinaryModule
  let := P.targetRModule
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun r v => (P.commute r v).symm }

/-- Every `PageFractionMap D f` exhibits `f` as a localization of modules
`IsLocalizedModule D` for the induced `R`-module structures (F 3148–3158). -/
theorem isLocalizedModule (P : PageFractionMap D f) :
    let := P.ordinaryModule
    let := P.targetRModule
    IsLocalizedModule D P.toRLinearMap := by
  let := P.ordinaryModule
  let := P.targetRModule
  refine
    { map_units := fun d => ?_
      surj := fun w => ?_
      exists_of_eq := fun {x y} hxy => ?_ }
  · have hu : IsUnit (P.fractionAction (algebraMap R (Localization D) d.val)) :=
      (IsLocalization.map_units (Localization D) d).map P.fractionAction
    have hbij : Function.Bijective (P.fractionAction (algebraMap R (Localization D) d.val)) :=
      (Module.End.isUnit_iff _).mp hu
    exact (Module.End.isUnit_iff (algebraMap R (Module.End R W) d.val)).mpr hbij
  · obtain ⟨d, v, hdv⟩ := P.clearDenominator w
    exact ⟨⟨v, d⟩, hdv⟩
  · have h0 : f (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hxy
    obtain ⟨d, hd⟩ := (P.torsion (x - y)).mp h0
    refine ⟨d, sub_eq_zero.mp ?_⟩
    change P.ordinaryAction d.val x - P.ordinaryAction d.val y = 0
    rwa [← map_sub]

/-- Every `PageFractionMap D f` exhibits `f` as a base change along
`R → Localization D` (F 3148–3158). -/
theorem isBaseChange (P : PageFractionMap D f) :
    let := P.ordinaryModule
    let := P.targetRModule
    let := P.fractionModule
    have := P.isScalarTower_R_loc_W
    IsBaseChange (Localization D) P.toRLinearMap := by
  let := P.ordinaryModule
  let := P.targetRModule
  let := P.fractionModule
  have := P.isScalarTower_R_loc_W
  have := P.isLocalizedModule
  exact (isLocalizedModule_iff_isBaseChange D (Localization D) P.toRLinearMap).mp inferInstance

/-- The `k`-module structure on `LocalizedModule D V` induced by `k` acting on
numerators `c • mk v d = mk (c • v) d`. -/
@[instance_reducible]
def localizedKModule (P : PageFractionMap D f) :
    let := P.ordinaryModule
    Module k (LocalizedModule D V) :=
  let := P.ordinaryModule
  have := P.smulCommClass_R_k_V
  let act (c : k) : V →ₗ[R] V :=
    { toFun := fun v => c • v
      map_add' := fun _ _ => smul_add c _ _
      map_smul' := fun r v => (smul_comm r c v).symm }
  let φ : k →+* Module.End ℤ (LocalizedModule D V) :=
    { toFun := fun c =>
        (IsLocalizedModule.map D (LocalizedModule.mkLinearMap D V)
          (LocalizedModule.mkLinearMap D V) (act c)).restrictScalars ℤ
      map_one' := by
        ext p
        induction p using LocalizedModule.induction_on with
        | h v d =>
          change IsLocalizedModule.map D (LocalizedModule.mkLinearMap D V)
            (LocalizedModule.mkLinearMap D V) (act 1) (LocalizedModule.mk v d) =
            LocalizedModule.mk v d
          rw [isLocalizedModule_map_mk]
          simp only [act, LinearMap.coe_mk, AddHom.coe_mk, one_smul]
      map_mul' := fun c₁ c₂ => by
        ext p
        induction p using LocalizedModule.induction_on with
        | h v d =>
          change IsLocalizedModule.map D (LocalizedModule.mkLinearMap D V)
            (LocalizedModule.mkLinearMap D V) (act (c₁ * c₂)) (LocalizedModule.mk v d) =
            IsLocalizedModule.map D (LocalizedModule.mkLinearMap D V)
              (LocalizedModule.mkLinearMap D V) (act c₁)
              (IsLocalizedModule.map D (LocalizedModule.mkLinearMap D V)
                (LocalizedModule.mkLinearMap D V) (act c₂) (LocalizedModule.mk v d))
          rw [isLocalizedModule_map_mk, isLocalizedModule_map_mk, isLocalizedModule_map_mk]
          simp only [act, LinearMap.coe_mk, AddHom.coe_mk, mul_smul]
      map_zero' := by
        ext p
        induction p using LocalizedModule.induction_on with
        | h v d =>
          change IsLocalizedModule.map D (LocalizedModule.mkLinearMap D V)
            (LocalizedModule.mkLinearMap D V) (act 0) (LocalizedModule.mk v d) = 0
          rw [isLocalizedModule_map_mk]
          simp only [act, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, LocalizedModule.zero_mk]
      map_add' := fun c₁ c₂ => by
        ext p
        induction p using LocalizedModule.induction_on with
        | h v d =>
          change IsLocalizedModule.map D (LocalizedModule.mkLinearMap D V)
            (LocalizedModule.mkLinearMap D V) (act (c₁ + c₂)) (LocalizedModule.mk v d) =
            IsLocalizedModule.map D (LocalizedModule.mkLinearMap D V)
              (LocalizedModule.mkLinearMap D V) (act c₁) (LocalizedModule.mk v d) +
            IsLocalizedModule.map D (LocalizedModule.mkLinearMap D V)
              (LocalizedModule.mkLinearMap D V) (act c₂) (LocalizedModule.mk v d)
          rw [isLocalizedModule_map_mk, isLocalizedModule_map_mk, isLocalizedModule_map_mk]
          simp only [act, LinearMap.coe_mk, AddHom.coe_mk, add_smul, LocalizedModule.mk_add_mk]
          apply LocalizedModule.mk_eq.mpr
          refine ⟨1, ?_⟩
          simp only [one_smul, Submonoid.smul_def, smul_add, mul_smul] }
  Module.compHom (LocalizedModule D V) φ

theorem localizedKModule_smul_mk (P : PageFractionMap D f) (c : k) (v : V) (d : D) :
    let := P.ordinaryModule
    let := P.localizedKModule
    c • LocalizedModule.mk v d = LocalizedModule.mk (c • v) d := by
  let := P.ordinaryModule
  let := P.localizedKModule
  unfold localizedKModule
  change IsLocalizedModule.map D (LocalizedModule.mkLinearMap D V)
    (LocalizedModule.mkLinearMap D V) _ (LocalizedModule.mk v d) = _
  rw [isLocalizedModule_map_mk]
  rfl

/-- The `k`-module structure on `Localization D ⊗[R] V` induced by `k` acting on
the right factor `V`. -/
@[instance_reducible]
def tensorKModule (P : PageFractionMap D f) :
    let := P.ordinaryModule
    Module k (Localization D ⊗[R] V) :=
  let := P.ordinaryModule
  let := P.localizedKModule
  (LocalizedModule.equivTensorProduct D V).symm.toAddEquiv.module k

theorem tensorKModule_smul_tmul (P : PageFractionMap D f) (c : k) (a : Localization D) (v : V) :
    let := P.ordinaryModule
    let := P.tensorKModule
    c • (a ⊗ₜ[R] v) = a ⊗ₜ[R] (c • v) := by
  let := P.ordinaryModule
  let := P.localizedKModule
  let := P.tensorKModule
  obtain ⟨⟨r, d⟩, rfl⟩ := IsLocalization.mk'_surjective D a
  rw [← Localization.mk_eq_mk']
  apply (LocalizedModule.equivTensorProduct D V).symm.injective
  change (LocalizedModule.equivTensorProduct D V).symm
      (LocalizedModule.equivTensorProduct D V
        (c • (LocalizedModule.equivTensorProduct D V).symm (Localization.mk r d ⊗ₜ[R] v))) = _
  rw [LinearEquiv.symm_apply_apply, LocalizedModule.equivTensorProduct_symm_apply_tmul,
    LocalizedModule.equivTensorProduct_symm_apply_tmul,
    LocalizedModule.smul'_mk, LocalizedModule.smul'_mk, P.localizedKModule_smul_mk]
  congr 1
  exact ((P.ordinaryAction r).map_smul c v).symm

/-- Exact `R`-linear localization equivalence `LocalizedModule D V ≃ₗ[R] W`
induced by `P : PageFractionMap D f` (F 3148–3158). -/
def localizedModuleEquivR (P : PageFractionMap D f) :
    let := P.ordinaryModule
    let := P.targetRModule
    LocalizedModule D V ≃ₗ[R] W :=
  let := P.ordinaryModule
  let := P.targetRModule
  have := P.isLocalizedModule
  IsLocalizedModule.iso D P.toRLinearMap

/-- Exact `Localization D`-linear equivalence `LocalizedModule D V ≃ₗ[Localization D] W`
induced by `P : PageFractionMap D f` (F 3148–3158). -/
def localizedModuleEquivLoc (P : PageFractionMap D f) :
    let := P.ordinaryModule
    let := P.targetRModule
    let := P.fractionModule
    have := P.isScalarTower_R_loc_W
    LocalizedModule D V ≃ₗ[Localization D] W :=
  let := P.ordinaryModule
  let := P.targetRModule
  let := P.fractionModule
  have := P.isScalarTower_R_loc_W
  have := P.isLocalizedModule
  (IsLocalizedModule.iso D P.toRLinearMap).extendScalarsOfIsLocalization D (Localization D)

/-- Exact `k`-linear localization isomorphism `LocalizedModule D V ≃ₗ[k] W`
induced by `P : PageFractionMap D f` (F 3148–3158). -/
def localizedModuleEquiv (P : PageFractionMap D f) :
    let := P.ordinaryModule
    let := P.localizedKModule
    LocalizedModule D V ≃ₗ[k] W :=
  let := P.ordinaryModule
  let := P.targetRModule
  let := P.fractionModule
  let := P.localizedKModule
  have := P.isLocalizedModule
  let e := P.localizedModuleEquivR
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun c p => by
      induction p using LocalizedModule.induction_on with
      | h v d =>
        have hmul : P.fractionAction (algebraMap R (Localization D) d.val)
            (e (c • LocalizedModule.mk v d)) =
            P.fractionAction (algebraMap R (Localization D) d.val)
              (c • e (LocalizedModule.mk v d)) := by
          have hd1 : d.val • LocalizedModule.mk (c • v) d =
              LocalizedModule.mk (c • v) 1 := by
            rw [LocalizedModule.smul'_mk]
            exact mk_smul_cancel (c • v) d
          have hd2 : d.val • LocalizedModule.mk v d = LocalizedModule.mk v 1 := by
            rw [LocalizedModule.smul'_mk]
            exact mk_smul_cancel v d
          rw [P.localizedKModule_smul_mk]
          change d.val • e (LocalizedModule.mk (c • v) d) =
            P.fractionAction (algebraMap R (Localization D) d.val)
              (c • e (LocalizedModule.mk v d))
          rw [← e.map_smul, hd1, (P.fractionAction _).map_smul]
          change e (LocalizedModule.mk (c • v) 1) = c • (d.val • e (LocalizedModule.mk v d))
          rw [← e.map_smul, hd2]
          have h1 : e (LocalizedModule.mk (c • v) 1) = f (c • v) :=
            IsLocalizedModule.iso_mk_one D P.toRLinearMap (c • v)
          have h2 : e (LocalizedModule.mk v 1) = f v :=
            IsLocalizedModule.iso_mk_one D P.toRLinearMap v
          rw [h1, h2, f.map_smul]
        have hu : IsUnit (P.fractionAction (algebraMap R (Localization D) d.val)) :=
          (IsLocalization.map_units (Localization D) d).map P.fractionAction
        exact ((Module.End.isUnit_iff _).mp hu).1 hmul }

theorem localizedModuleEquiv_mk (P : PageFractionMap D f) (v : V) (d : D) :
    let := P.ordinaryModule
    let := P.localizedKModule
    P.localizedModuleEquiv (LocalizedModule.mk v d) =
      P.fractionAction (Localization.mk 1 d) (f v) := by
  let := P.ordinaryModule
  let := P.targetRModule
  let := P.fractionModule
  let := P.localizedKModule
  have := P.isLocalizedModule
  have hu : IsUnit (P.fractionAction (algebraMap R (Localization D) d.val)) :=
    (IsLocalization.map_units (Localization D) d).map P.fractionAction
  apply ((Module.End.isUnit_iff _).mp hu).1
  have h1 : P.fractionAction (algebraMap R (Localization D) d.val)
      (P.localizedModuleEquiv (LocalizedModule.mk v d)) = f v := by
    change d.val • P.localizedModuleEquivR (LocalizedModule.mk v d) = f v
    rw [← P.localizedModuleEquivR.map_smul, LocalizedModule.smul'_mk, mk_smul_cancel]
    exact IsLocalizedModule.iso_mk_one D P.toRLinearMap v
  have h2 : P.fractionAction (algebraMap R (Localization D) d.val)
      (P.fractionAction (Localization.mk 1 d) (f v)) = f v := by
    rw [← mul_apply_eq_comp, ← map_mul, algebraMap_mul_mk_one, map_one, one_apply_eq_self]
  exact h1.trans h2.symm

/-- Exact `Localization D`-linear base-change isomorphism
`Localization D ⊗[R] V ≃ₗ[Localization D] W` induced by `P : PageFractionMap D f`
(F 3148–3158). -/
def tensorEquivLoc (P : PageFractionMap D f) :
    let := P.ordinaryModule
    let := P.targetRModule
    let := P.fractionModule
    have := P.isScalarTower_R_loc_W
    Localization D ⊗[R] V ≃ₗ[Localization D] W :=
  let := P.ordinaryModule
  let := P.targetRModule
  let := P.fractionModule
  have := P.isScalarTower_R_loc_W
  P.isBaseChange.equiv

/-- Exact `k`-linear base-change isomorphism `Localization D ⊗[R] V ≃ₗ[k] W`
induced by `P : PageFractionMap D f` (F 3148–3158). -/
def tensorEquiv (P : PageFractionMap D f) :
    let := P.ordinaryModule
    let := P.tensorKModule
    Localization D ⊗[R] V ≃ₗ[k] W :=
  let := P.ordinaryModule
  let := P.localizedKModule
  let := P.tensorKModule
  let eL : Localization D ⊗[R] V ≃ₗ[k] LocalizedModule D V :=
    { toFun := (LocalizedModule.equivTensorProduct D V).symm
      invFun := LocalizedModule.equivTensorProduct D V
      left_inv := (LocalizedModule.equivTensorProduct D V).apply_symm_apply
      right_inv := (LocalizedModule.equivTensorProduct D V).symm_apply_apply
      map_add' := (LocalizedModule.equivTensorProduct D V).symm.map_add
      map_smul' := fun c x => by
        change (LocalizedModule.equivTensorProduct D V).symm
            (LocalizedModule.equivTensorProduct D V
              (c • (LocalizedModule.equivTensorProduct D V).symm x)) = _
        exact LinearEquiv.symm_apply_apply _ _ }
  eL.trans P.localizedModuleEquiv

theorem tensorEquiv_tmul (P : PageFractionMap D f) (a : Localization D) (v : V) :
    let := P.ordinaryModule
    let := P.tensorKModule
    P.tensorEquiv (a ⊗ₜ[R] v) = P.fractionAction a (f v) := by
  let := P.ordinaryModule
  let := P.localizedKModule
  let := P.tensorKModule
  obtain ⟨⟨r, d⟩, rfl⟩ := IsLocalization.mk'_surjective D a
  rw [← Localization.mk_eq_mk']
  change P.localizedModuleEquiv
      ((LocalizedModule.equivTensorProduct D V).symm (Localization.mk r d ⊗ₜ[R] v)) = _
  rw [LocalizedModule.equivTensorProduct_symm_apply_tmul, LocalizedModule.smul'_mk,
    P.localizedModuleEquiv_mk]
  have hcomm : f (P.ordinaryAction r v) =
      P.fractionAction (algebraMap R (Localization D) r) (f v) := (P.commute r v).symm
  change P.fractionAction (Localization.mk 1 d) (f (P.ordinaryAction r v)) = _
  rw [hcomm, ← mul_apply_eq_comp, ← map_mul, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul, one_mul, mul_one]

/-- Construct a `PageFractionMap D f` from `IsLocalizedModule D` when `R` and
`Localization D` act compatibly with the `k`-module structures. -/
def ofIsLocalizedModule [Module R V] [Module R W] [Module (Localization D) W]
    [IsScalarTower R (Localization D) W] [SMulCommClass R k V]
    [SMulCommClass (Localization D) k W]
    (hR : ∀ (r : R) (v : V), f (r • v) = r • f v)
    (hLoc : IsLocalizedModule D
      ({ toFun := f, map_add' := f.map_add, map_smul' := hR } : V →ₗ[R] W)) :
    PageFractionMap D f where
  ordinaryAction :=
    { toFun := fun r =>
        { toFun := fun v => r • v
          map_add' := smul_add r
          map_smul' := fun c v => smul_comm r c v }
      map_one' := LinearMap.ext fun v => one_smul R v
      map_mul' := fun r₁ r₂ => LinearMap.ext fun v => mul_smul r₁ r₂ v
      map_zero' := LinearMap.ext fun v => zero_smul R v
      map_add' := fun r₁ r₂ => LinearMap.ext fun v => add_smul r₁ r₂ v }
  fractionAction :=
    { toFun := fun a =>
        { toFun := fun w => a • w
          map_add' := smul_add a
          map_smul' := fun c w => smul_comm a c w }
      map_one' := LinearMap.ext fun w => one_smul (Localization D) w
      map_mul' := fun a₁ a₂ => LinearMap.ext fun w => mul_smul a₁ a₂ w
      map_zero' := LinearMap.ext fun w => zero_smul (Localization D) w
      map_add' := fun a₁ a₂ => LinearMap.ext fun w => add_smul a₁ a₂ w }
  commute := fun r v => by
    change algebraMap R (Localization D) r • f v = f (r • v)
    rw [algebraMap_smul, hR]
  clearDenominator := fun w => by
    obtain ⟨⟨v, d⟩, hdv⟩ := hLoc.surj w
    refine ⟨d, v, ?_⟩
    change algebraMap R (Localization D) d.val • w = f v
    rw [algebraMap_smul]
    exact hdv
  torsion := fun v => by
    constructor
    · intro hv
      have hv' : ({ toFun := f, map_add' := f.map_add, map_smul' := hR } : V →ₗ[R] W) v =
          ({ toFun := f, map_add' := f.map_add, map_smul' := hR } : V →ₗ[R] W) 0 := by
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, map_zero] using hv
      obtain ⟨d, hd⟩ := hLoc.exists_of_eq hv'
      refine ⟨d, ?_⟩
      simpa only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Submonoid.smul_def, smul_zero] using hd
    · rintro ⟨d, hd⟩
      have hd' : d.val • v = 0 := hd
      have h0 : algebraMap R (Localization D) d.val • f v = 0 := by
        rw [algebraMap_smul, ← hR, hd', map_zero]
      obtain ⟨u, hu'⟩ := IsLocalization.map_units (Localization D) d
      have hu : (u : Localization D) • f v = 0 := hu'.symm ▸ h0
      have h1 := congrArg (u⁻¹ • ·) hu
      simpa only [Units.smul_def, smul_smul, Units.inv_mul, one_smul, smul_zero] using h1

/-- Given compatible ordinary and fraction actions for `f : V →ₗ[k] W`, construct
the canonical `R`-linear comparison map `LocalizedModule D V →ₗ[R] W`. -/
def canonicalLocalizedMap (ordinaryAction : R →+* Module.End k V)
    (fractionAction : Localization D →+* Module.End k W)
    (commute : ∀ r v, fractionAction (algebraMap R _ r) (f v) = f (ordinaryAction r v)) :
    let : Module R V := Module.compHom V ordinaryAction
    let : Module R W := Module.compHom W (fractionAction.comp (algebraMap R (Localization D)))
    LocalizedModule D V →ₗ[R] W :=
  let : Module R V := Module.compHom V ordinaryAction
  let : Module R W := Module.compHom W (fractionAction.comp (algebraMap R (Localization D)))
  let fR : V →ₗ[R] W :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r v => (commute r v).symm }
  IsLocalizedModule.lift D (LocalizedModule.mkLinearMap D V) fR fun d =>
    have hu : IsUnit (fractionAction (algebraMap R (Localization D) d.val)) :=
      (IsLocalization.map_units (Localization D) d).map fractionAction
    have hbij : Function.Bijective (fractionAction (algebraMap R (Localization D) d.val)) :=
      (Module.End.isUnit_iff _).mp hu
    (Module.End.isUnit_iff (algebraMap R (Module.End R W) d.val)).mpr hbij

theorem canonicalLocalizedMap_mk (ordinaryAction : R →+* Module.End k V)
    (fractionAction : Localization D →+* Module.End k W)
    (commute : ∀ r v, fractionAction (algebraMap R _ r) (f v) = f (ordinaryAction r v))
    (v : V) (d : D) :
    let : Module R V := Module.compHom V ordinaryAction
    canonicalLocalizedMap (D := D) (f := f) ordinaryAction fractionAction commute
        (LocalizedModule.mk v d) =
      fractionAction (Localization.mk 1 d) (f v) := by
  let : Module R V := Module.compHom V ordinaryAction
  let : Module R W := Module.compHom W (fractionAction.comp (algebraMap R (Localization D)))
  have hu : IsUnit (fractionAction (algebraMap R (Localization D) d.val)) :=
    (IsLocalization.map_units (Localization D) d).map fractionAction
  apply ((Module.End.isUnit_iff _).mp hu).1
  have h1 : fractionAction (algebraMap R (Localization D) d.val)
      (canonicalLocalizedMap (D := D) (f := f) ordinaryAction fractionAction commute
        (LocalizedModule.mk v d)) = f v := by
    change d.val • canonicalLocalizedMap (D := D) (f := f) ordinaryAction fractionAction commute
        (LocalizedModule.mk v d) = f v
    rw [← LinearMap.map_smul, LocalizedModule.smul'_mk, mk_smul_cancel]
    exact IsLocalizedModule.lift_apply D (LocalizedModule.mkLinearMap D V) _ _ v
  have h2 : fractionAction (algebraMap R (Localization D) d.val)
      (fractionAction (Localization.mk 1 d) (f v)) = f v := by
    rw [← mul_apply_eq_comp, ← map_mul, algebraMap_mul_mk_one, map_one, one_apply_eq_self]
  exact h1.trans h2.symm

/-- For compatible ordinary and fraction actions, `clearDenominator ∧ torsion`
holds if and only if the canonical map `LocalizedModule D V →ₗ[R] W` is
bijective (F 3148–3158). -/
theorem bijective_canonicalLocalizedMap_iff (ordinaryAction : R →+* Module.End k V)
    (fractionAction : Localization D →+* Module.End k W)
    (commute : ∀ r v, fractionAction (algebraMap R _ r) (f v) = f (ordinaryAction r v)) :
    Function.Bijective
        (canonicalLocalizedMap (D := D) (f := f) ordinaryAction fractionAction commute) ↔
      (∀ w, ∃ (d : D) (v : V), fractionAction (algebraMap R _ d.val) w = f v) ∧
      (∀ v, f v = 0 ↔ ∃ d : D, ordinaryAction d.val v = 0) := by
  let : Module R V := Module.compHom V ordinaryAction
  let : Module R W := Module.compHom W (fractionAction.comp (algebraMap R (Localization D)))
  let φ := canonicalLocalizedMap (D := D) (f := f) ordinaryAction fractionAction commute
  constructor
  · intro hBij
    refine ⟨fun w => ?_, fun v => ?_⟩
    · obtain ⟨p, hp⟩ := hBij.2 w
      induction p using LocalizedModule.induction_on with
      | h v d =>
        refine ⟨d, v, ?_⟩
        rw [← hp, canonicalLocalizedMap_mk, ← mul_apply_eq_comp, ← map_mul,
          algebraMap_mul_mk_one, map_one, one_apply_eq_self]
    · constructor
      · intro hv
        have hp : φ (LocalizedModule.mk v 1) = φ 0 := by
          rw [canonicalLocalizedMap_mk, hv, map_zero, map_zero]
        have hmk : LocalizedModule.mk v (1 : D) = LocalizedModule.mk (0 : V) 1 := by
          simpa only [LocalizedModule.zero_mk] using hBij.1 hp
        obtain ⟨c, hc⟩ := LocalizedModule.mk_eq.mp hmk
        refine ⟨c, ?_⟩
        change c.val • v = 0
        simpa only [Submonoid.smul_def, Submonoid.coe_one, one_smul, smul_zero] using hc
      · rintro ⟨d, hd⟩
        have hu : IsUnit (fractionAction (algebraMap R (Localization D) d.val)) :=
          (IsLocalization.map_units (Localization D) d).map fractionAction
        apply ((Module.End.isUnit_iff _).mp hu).1
        rw [commute, hd, map_zero, map_zero]
  · rintro ⟨hClear, hTor⟩
    constructor
    · intro p₁ p₂ hEq
      have hsub : φ (p₁ - p₂) = 0 := by rw [map_sub, hEq, sub_self]
      apply sub_eq_zero.mp
      generalize hp : p₁ - p₂ = q at hsub ⊢
      induction q using LocalizedModule.induction_on with
      | h v d =>
        rw [canonicalLocalizedMap_mk] at hsub
        have hu : IsUnit (fractionAction (Localization.mk 1 d)) :=
          (isUnit_iff_exists_inv.mpr ⟨_, mk_one_mul_algebraMap d⟩).map fractionAction
        have hv : f v = 0 := ((Module.End.isUnit_iff _).mp hu).1 (hsub.trans (map_zero _).symm)
        obtain ⟨c, hc⟩ := (hTor v).mp hv
        have hc' : c.val • v = 0 := hc
        rw [← LocalizedModule.zero_mk 1]
        apply LocalizedModule.mk_eq.mpr
        refine ⟨c, ?_⟩
        simpa only [Submonoid.smul_def, Submonoid.coe_one, one_smul, smul_zero] using hc'
    · intro w
      obtain ⟨d, v, hdv⟩ := hClear w
      refine ⟨LocalizedModule.mk v d, ?_⟩
      rw [canonicalLocalizedMap_mk, ← hdv, ← mul_apply_eq_comp, ← map_mul,
        mk_one_mul_algebraMap, map_one, one_apply_eq_self]

/-- Construct a `PageFractionMap D f` from bijectivity of the canonical
localized map `LocalizedModule D V →ₗ[R] W` (F 3148–3158). -/
def ofBijectiveLocalized (ordinaryAction : R →+* Module.End k V)
    (fractionAction : Localization D →+* Module.End k W)
    (commute : ∀ r v, fractionAction (algebraMap R _ r) (f v) = f (ordinaryAction r v))
    (hBij : Function.Bijective
      (canonicalLocalizedMap (D := D) (f := f) ordinaryAction fractionAction commute)) :
    PageFractionMap D f :=
  let h := (bijective_canonicalLocalizedMap_iff ordinaryAction fractionAction commute).mp hBij
  { ordinaryAction := ordinaryAction
    fractionAction := fractionAction
    commute := commute
    clearDenominator := h.1
    torsion := h.2 }

end Localization

/-! ### Stability of `PageFractionMap` under zero, equivalences, direct sums, retracts, and cones -/

section Stability

variable {k : Type} [Field k] {R : Type} [CommRing R] {D : Submonoid R}

/-- The zero map between subsingleton `k`-modules trivially admits a
`PageFractionMap D`. -/
def zero {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Subsingleton V] [Subsingleton W] (f : V →ₗ[k] W) :
    PageFractionMap D f where
  ordinaryAction :=
    { toFun := fun _ => 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_zero' := Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _ }
  fractionAction :=
    { toFun := fun _ => 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_zero' := Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _ }
  commute := fun _ _ => Subsingleton.elim _ _
  clearDenominator := fun _ => ⟨1, 0, Subsingleton.elim _ _⟩
  torsion := fun _ => ⟨fun _ => ⟨1, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

/-- Transport a `PageFractionMap D` along `k`-linear equivalences (in particular,
along shifts and isomorphisms of objects). -/
def ofLinearEquiv {V W V' W' : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    {f : V →ₗ[k] W} {f' : V' →ₗ[k] W'} (P : PageFractionMap D f)
    (eV : V' ≃ₗ[k] V) (eW : W' ≃ₗ[k] W) (hcomm : ∀ v', eW (f' v') = f (eV v')) :
    PageFractionMap D f' where
  ordinaryAction :=
    { toFun := fun r => eV.symm.toLinearMap.comp ((P.ordinaryAction r).comp eV.toLinearMap)
      map_one' := LinearMap.ext fun v' => by simp
      map_mul' := fun r₁ r₂ => LinearMap.ext fun v' => by simp
      map_zero' := LinearMap.ext fun v' => by simp
      map_add' := fun r₁ r₂ => LinearMap.ext fun v' => by simp }
  fractionAction :=
    { toFun := fun a => eW.symm.toLinearMap.comp ((P.fractionAction a).comp eW.toLinearMap)
      map_one' := LinearMap.ext fun w' => by simp
      map_mul' := fun a₁ a₂ => LinearMap.ext fun w' => by simp
      map_zero' := LinearMap.ext fun w' => by simp
      map_add' := fun a₁ a₂ => LinearMap.ext fun w' => by simp }
  commute := fun r v' => by
    apply eW.injective
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hcomm]
    exact P.commute r (eV v')
  clearDenominator := fun w' => by
    obtain ⟨d, v, hdv⟩ := P.clearDenominator (eW w')
    refine ⟨d, eV.symm v, ?_⟩
    apply eW.injective
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hcomm]
    exact hdv
  torsion := fun v' => by
    constructor
    · intro hv'
      have h0 : f (eV v') = 0 := by rw [← hcomm, hv', map_zero]
      obtain ⟨d, hd⟩ := (P.torsion (eV v')).mp h0
      refine ⟨d, ?_⟩
      simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, hd, map_zero]
    · rintro ⟨d, hd⟩
      have hd' : P.ordinaryAction d.val (eV v') = 0 := by
        apply eV.symm.injective
        simpa only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, map_zero] using hd
      have h0 := (P.torsion (eV v')).mpr ⟨d, hd'⟩
      apply eW.injective
      rw [hcomm, h0, map_zero]

/-- Stability of `PageFractionMap D` under binary direct sums. -/
def prod {V₁ W₁ V₂ W₂ : Type}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup W₁] [Module k W₁]
    [AddCommGroup V₂] [Module k V₂] [AddCommGroup W₂] [Module k W₂]
    {f₁ : V₁ →ₗ[k] W₁} {f₂ : V₂ →ₗ[k] W₂}
    (P₁ : PageFractionMap D f₁) (P₂ : PageFractionMap D f₂) :
    PageFractionMap D (f₁.prodMap f₂) where
  ordinaryAction :=
    { toFun := fun r => (P₁.ordinaryAction r).prodMap (P₂.ordinaryAction r)
      map_one' := LinearMap.ext fun _ => by simp
      map_mul' := fun _ _ => LinearMap.ext fun _ => by simp
      map_zero' := LinearMap.ext fun _ => by simp
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp }
  fractionAction :=
    { toFun := fun a => (P₁.fractionAction a).prodMap (P₂.fractionAction a)
      map_one' := LinearMap.ext fun _ => by simp
      map_mul' := fun _ _ => LinearMap.ext fun _ => by simp
      map_zero' := LinearMap.ext fun _ => by simp
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp }
  commute := fun r v => Prod.ext (P₁.commute r v.1) (P₂.commute r v.2)
  clearDenominator := fun w => by
    obtain ⟨d₁, v₁, h₁⟩ := P₁.clearDenominator w.1
    obtain ⟨d₂, v₂, h₂⟩ := P₂.clearDenominator w.2
    refine ⟨d₁ * d₂, (P₁.ordinaryAction d₂.val v₁, P₂.ordinaryAction d₁.val v₂), ?_⟩
    apply Prod.ext
    · change P₁.fractionAction (algebraMap R (Localization D) (d₁.val * d₂.val)) w.1 =
        f₁ (P₁.ordinaryAction d₂.val v₁)
      rw [mul_comm, map_mul, map_mul, mul_apply_eq_comp, h₁, P₁.commute]
    · change P₂.fractionAction (algebraMap R (Localization D) (d₁.val * d₂.val)) w.2 =
        f₂ (P₂.ordinaryAction d₁.val v₂)
      rw [map_mul, map_mul, mul_apply_eq_comp, h₂, P₂.commute]
  torsion := fun v => by
    constructor
    · intro hv
      obtain ⟨d₁, h₁⟩ := (P₁.torsion v.1).mp (congrArg Prod.fst hv)
      obtain ⟨d₂, h₂⟩ := (P₂.torsion v.2).mp (congrArg Prod.snd hv)
      refine ⟨d₁ * d₂, Prod.ext ?_ ?_⟩
      · change P₁.ordinaryAction (d₁.val * d₂.val) v.1 = 0
        rw [mul_comm, map_mul, mul_apply_eq_comp, h₁, map_zero]
      · change P₂.ordinaryAction (d₁.val * d₂.val) v.2 = 0
        rw [map_mul, mul_apply_eq_comp, h₂, map_zero]
    · rintro ⟨d, hd⟩
      exact Prod.ext
        ((P₁.torsion v.1).mpr ⟨d, congrArg Prod.fst hd⟩)
        ((P₂.torsion v.2).mpr ⟨d, congrArg Prod.snd hd⟩)

/-- Stability of `PageFractionMap D` under arbitrary finite direct sums. -/
def pi {ι : Type} [Fintype ι] {V W : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    {f : ∀ i, V i →ₗ[k] W i} (P : ∀ i, PageFractionMap D (f i)) :
    PageFractionMap D (LinearMap.pi fun i => (f i).comp (LinearMap.proj i)) where
  ordinaryAction :=
    { toFun := fun r => LinearMap.pi fun i => ((P i).ordinaryAction r).comp (LinearMap.proj i)
      map_one' := LinearMap.ext fun _ => funext fun _ => by simp
      map_mul' := fun _ _ => LinearMap.ext fun _ => funext fun _ => by simp
      map_zero' := LinearMap.ext fun _ => funext fun _ => by simp
      map_add' := fun _ _ => LinearMap.ext fun _ => funext fun _ => by simp }
  fractionAction :=
    { toFun := fun a => LinearMap.pi fun i => ((P i).fractionAction a).comp (LinearMap.proj i)
      map_one' := LinearMap.ext fun _ => funext fun _ => by simp
      map_mul' := fun _ _ => LinearMap.ext fun _ => funext fun _ => by simp
      map_zero' := LinearMap.ext fun _ => funext fun _ => by simp
      map_add' := fun _ _ => LinearMap.ext fun _ => funext fun _ => by simp }
  commute := fun r v => funext fun i => (P i).commute r (v i)
  clearDenominator := fun w => by
    classical
    choose d v hdv using fun i => (P i).clearDenominator (w i)
    refine ⟨∏ i : ι, d i,
      fun i => (P i).ordinaryAction (∏ j ∈ Finset.univ.erase i, (d j).val) (v i), ?_⟩
    funext i
    dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.pi_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
    have hcoe : (↑(∏ j : ι, d j) : R) = ∏ j : ι, (d j).val :=
      map_prod D.subtype (fun j => d j) Finset.univ
    have hprod : (∏ j : ι, (d j).val) =
        (∏ j ∈ Finset.univ.erase i, (d j).val) * (d i).val := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j => (d j).val) (Finset.mem_univ i)]
    rw [hcoe, hprod, map_mul, map_mul, mul_apply_eq_comp, hdv i, (P i).commute]
  torsion := fun v => by
    classical
    constructor
    · intro hv
      choose d hd using fun i => ((P i).torsion (v i)).mp (congrFun hv i)
      refine ⟨∏ i : ι, d i, funext fun i => ?_⟩
      dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.pi_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, Pi.zero_apply]
      have hcoe : (↑(∏ j : ι, d j) : R) = ∏ j : ι, (d j).val :=
        map_prod D.subtype (fun j => d j) Finset.univ
      have hprod : (∏ j : ι, (d j).val) =
          (∏ j ∈ Finset.univ.erase i, (d j).val) * (d i).val := by
        rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j => (d j).val) (Finset.mem_univ i)]
      rw [hcoe, hprod, map_mul, mul_apply_eq_comp, hd i, map_zero]
    · rintro ⟨d, hd⟩
      funext i
      exact ((P i).torsion (v i)).mpr ⟨d, congrFun hd i⟩

/-- Stability of `PageFractionMap D` under equivariant retracts. -/
def ofRetract {V W V' W' : Type}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    {f : V →ₗ[k] W} {f' : V' →ₗ[k] W'} (P : PageFractionMap D f)
    (ordinaryAction' : R →+* Module.End k V')
    (fractionAction' : Localization D →+* Module.End k W')
    (commute' : ∀ r v', fractionAction' (algebraMap R _ r) (f' v') = f' (ordinaryAction' r v'))
    (iV : V' →ₗ[k] V) (rV : V →ₗ[k] V') (hrV : ∀ v', rV (iV v') = v')
    (iW : W' →ₗ[k] W) (rW : W →ₗ[k] W') (hrW : ∀ w', rW (iW w') = w')
    (hi : ∀ v', iW (f' v') = f (iV v')) (hr : ∀ v, rW (f v) = f' (rV v))
    (hiR : ∀ r v', iV (ordinaryAction' r v') = P.ordinaryAction r (iV v'))
    (hiWLoc : ∀ a w', iW (fractionAction' a w') = P.fractionAction a (iW w')) :
    PageFractionMap D f' where
  ordinaryAction := ordinaryAction'
  fractionAction := fractionAction'
  commute := commute'
  clearDenominator := fun w' => by
    obtain ⟨d, v, hdv⟩ := P.clearDenominator (iW w')
    refine ⟨d, rV v, ?_⟩
    have h1 := congrArg rW hdv
    rw [← hiWLoc, hrW, hr] at h1
    exact h1
  torsion := fun v' => by
    constructor
    · intro hv'
      have h0 : f (iV v') = 0 := by rw [← hi, hv', map_zero]
      obtain ⟨d, hd⟩ := (P.torsion (iV v')).mp h0
      refine ⟨d, ?_⟩
      have h1 := congrArg rV hd
      rw [← hiR, hrV, map_zero] at h1
      exact h1
    · rintro ⟨d, hd⟩
      have hd' : P.ordinaryAction d.val (iV v') = 0 := by rw [← hiR, hd, map_zero]
      have h0 := (P.torsion (iV v')).mpr ⟨d, hd'⟩
      have h1 := congrArg rW h0
      rw [← hi, hrW, map_zero] at h1
      exact h1

/-- **Five-lemma stability of `PageFractionMap D`**: in a commuting ladder of
5-term exact sequences of `R`-equivariant / `Localization D`-equivariant
`k`-linear maps, if the four outer vertical maps carry `PageFractionMap D`
structures with the given actions, then so does the middle map (F 3148–3179). -/
def ofFiveLemma {V₁ V₂ V₃ V₄ V₅ W₁ W₂ W₃ W₄ W₅ : Type}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    [AddCommGroup V₃] [Module k V₃] [AddCommGroup V₄] [Module k V₄]
    [AddCommGroup V₅] [Module k V₅]
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    [AddCommGroup W₃] [Module k W₃] [AddCommGroup W₄] [Module k W₄]
    [AddCommGroup W₅] [Module k W₅]
    (u₁ : V₁ →ₗ[k] V₂) (u₂ : V₂ →ₗ[k] V₃) (u₃ : V₃ →ₗ[k] V₄) (u₄ : V₄ →ₗ[k] V₅)
    (v₁ : W₁ →ₗ[k] W₂) (v₂ : W₂ →ₗ[k] W₃) (v₃ : W₃ →ₗ[k] W₄) (v₄ : W₄ →ₗ[k] W₅)
    {f₁ : V₁ →ₗ[k] W₁} {f₂ : V₂ →ₗ[k] W₂} {f₃ : V₃ →ₗ[k] W₃}
    {f₄ : V₄ →ₗ[k] W₄} {f₅ : V₅ →ₗ[k] W₅}
    (P₁ : PageFractionMap D f₁) (P₂ : PageFractionMap D f₂)
    (actV₃ : R →+* Module.End k V₃) (actW₃ : Localization D →+* Module.End k W₃)
    (hcomm₃ : ∀ r x, actW₃ (algebraMap R _ r) (f₃ x) = f₃ (actV₃ r x))
    (P₄ : PageFractionMap D f₄) (P₅ : PageFractionMap D f₅)
    (hu₁ : ∀ r x, u₁ (P₁.ordinaryAction r x) = P₂.ordinaryAction r (u₁ x))
    (hu₂ : ∀ r x, u₂ (P₂.ordinaryAction r x) = actV₃ r (u₂ x))
    (hu₃ : ∀ r x, u₃ (actV₃ r x) = P₄.ordinaryAction r (u₃ x))
    (hu₄ : ∀ r x, u₄ (P₄.ordinaryAction r x) = P₅.ordinaryAction r (u₄ x))
    (hv₁ : ∀ r w, v₁ (P₁.fractionAction (algebraMap R _ r) w) =
      P₂.fractionAction (algebraMap R _ r) (v₁ w))
    (hv₂ : ∀ r w, v₂ (P₂.fractionAction (algebraMap R _ r) w) =
      actW₃ (algebraMap R _ r) (v₂ w))
    (hv₃ : ∀ r w, v₃ (actW₃ (algebraMap R _ r) w) =
      P₄.fractionAction (algebraMap R _ r) (v₃ w))
    (hv₄ : ∀ r w, v₄ (P₄.fractionAction (algebraMap R _ r) w) =
      P₅.fractionAction (algebraMap R _ r) (v₄ w))
    (hsq₁ : ∀ x, f₂ (u₁ x) = v₁ (f₁ x))
    (hsq₂ : ∀ x, f₃ (u₂ x) = v₂ (f₂ x))
    (hsq₃ : ∀ x, f₄ (u₃ x) = v₃ (f₃ x))
    (hsq₄ : ∀ x, f₅ (u₄ x) = v₄ (f₄ x))
    (hexV₁ : Function.Exact u₁ u₂) (hexV₂ : Function.Exact u₂ u₃) (hexV₃ : Function.Exact u₃ u₄)
    (hexW₁ : Function.Exact v₁ v₂) (hexW₂ : Function.Exact v₂ v₃) (hexW₃ : Function.Exact v₃ v₄) :
    PageFractionMap D f₃ := by
  let : Module R V₁ := P₁.ordinaryModule
  let : Module R V₂ := P₂.ordinaryModule
  let : Module R V₃ := Module.compHom V₃ actV₃
  let : Module R V₄ := P₄.ordinaryModule
  let : Module R V₅ := P₅.ordinaryModule
  let : Module R W₁ := P₁.targetRModule
  let : Module R W₂ := P₂.targetRModule
  let : Module R W₃ := Module.compHom W₃ (actW₃.comp (algebraMap R (Localization D)))
  let : Module R W₄ := P₄.targetRModule
  let : Module R W₅ := P₅.targetRModule
  let u₁R : V₁ →ₗ[R] V₂ := { toFun := u₁, map_add' := u₁.map_add, map_smul' := hu₁ }
  let u₂R : V₂ →ₗ[R] V₃ := { toFun := u₂, map_add' := u₂.map_add, map_smul' := hu₂ }
  let u₃R : V₃ →ₗ[R] V₄ := { toFun := u₃, map_add' := u₃.map_add, map_smul' := hu₃ }
  let u₄R : V₄ →ₗ[R] V₅ := { toFun := u₄, map_add' := u₄.map_add, map_smul' := hu₄ }
  let lu₁ := IsLocalizedModule.map D (LocalizedModule.mkLinearMap D V₁)
    (LocalizedModule.mkLinearMap D V₂) u₁R
  let lu₂ := IsLocalizedModule.map D (LocalizedModule.mkLinearMap D V₂)
    (LocalizedModule.mkLinearMap D V₃) u₂R
  let lu₃ := IsLocalizedModule.map D (LocalizedModule.mkLinearMap D V₃)
    (LocalizedModule.mkLinearMap D V₄) u₃R
  let lu₄ := IsLocalizedModule.map D (LocalizedModule.mkLinearMap D V₄)
    (LocalizedModule.mkLinearMap D V₅) u₄R
  let φ₁ := canonicalLocalizedMap (D := D) (f := f₁) P₁.ordinaryAction P₁.fractionAction P₁.commute
  let φ₂ := canonicalLocalizedMap (D := D) (f := f₂) P₂.ordinaryAction P₂.fractionAction P₂.commute
  let φ₃ := canonicalLocalizedMap (D := D) (f := f₃) actV₃ actW₃ hcomm₃
  let φ₄ := canonicalLocalizedMap (D := D) (f := f₄) P₄.ordinaryAction P₄.fractionAction P₄.commute
  let φ₅ := canonicalLocalizedMap (D := D) (f := f₅) P₅.ordinaryAction P₅.fractionAction P₅.commute
  have hBij₁ : Function.Bijective φ₁ :=
    (bijective_canonicalLocalizedMap_iff P₁.ordinaryAction P₁.fractionAction P₁.commute).mpr
      ⟨P₁.clearDenominator, P₁.torsion⟩
  have hBij₂ : Function.Bijective φ₂ :=
    (bijective_canonicalLocalizedMap_iff P₂.ordinaryAction P₂.fractionAction P₂.commute).mpr
      ⟨P₂.clearDenominator, P₂.torsion⟩
  have hBij₄ : Function.Bijective φ₄ :=
    (bijective_canonicalLocalizedMap_iff P₄.ordinaryAction P₄.fractionAction P₄.commute).mpr
      ⟨P₄.clearDenominator, P₄.torsion⟩
  have hBij₅ : Function.Bijective φ₅ :=
    (bijective_canonicalLocalizedMap_iff P₅.ordinaryAction P₅.fractionAction P₅.commute).mpr
      ⟨P₅.clearDenominator, P₅.torsion⟩
  have hcomm_sq : ∀ {A B C₁ C₂ : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
      [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
      (aA : R →+* Module.End k A) (aB : R →+* Module.End k B)
      (b₁ : Localization D →+* Module.End k C₁) (b₂ : Localization D →+* Module.End k C₂)
      (gA : A →ₗ[k] C₁) (gB : B →ₗ[k] C₂)
      (hgA : ∀ r x, b₁ (algebraMap R _ r) (gA x) = gA (aA r x))
      (hgB : ∀ r x, b₂ (algebraMap R _ r) (gB x) = gB (aB r x))
      (u : A →ₗ[k] B) (v : C₁ →ₗ[k] C₂)
      (hu : ∀ r x, u (aA r x) = aB r (u x))
      (hv : ∀ r w, v (b₁ (algebraMap R _ r) w) = b₂ (algebraMap R _ r) (v w))
      (hsq : ∀ x, gB (u x) = v (gA x)),
      let : Module R A := Module.compHom A aA
      let : Module R B := Module.compHom B aB
      let uR : A →ₗ[R] B := { toFun := u, map_add' := u.map_add, map_smul' := hu }
      (canonicalLocalizedMap (D := D) (f := gB) aB b₂ hgB).toAddMonoidHom.comp
          (IsLocalizedModule.map D (LocalizedModule.mkLinearMap D A)
            (LocalizedModule.mkLinearMap D B) uR).toAddMonoidHom =
        v.toAddMonoidHom.comp
          (canonicalLocalizedMap (D := D) (f := gA) aA b₁ hgA).toAddMonoidHom := by
    intro A B C₁ C₂ _ _ _ _ _ _ _ _ aA aB b₁ b₂ gA gB hgA hgB u v hu hv hsq
    let : Module R A := Module.compHom A aA
    let : Module R B := Module.compHom B aB
    ext p
    induction p using LocalizedModule.induction_on with
    | h x d =>
      have hu2 : IsUnit (b₂ (algebraMap R (Localization D) d.val)) :=
        (IsLocalization.map_units (Localization D) d).map b₂
      apply ((Module.End.isUnit_iff _).mp hu2).1
      change b₂ (algebraMap R (Localization D) d.val)
          (canonicalLocalizedMap (D := D) (f := gB) aB b₂ hgB
            (IsLocalizedModule.map D (LocalizedModule.mkLinearMap D A)
              (LocalizedModule.mkLinearMap D B) _ (LocalizedModule.mk x d))) =
        b₂ (algebraMap R (Localization D) d.val)
          (v (canonicalLocalizedMap (D := D) (f := gA) aA b₁ hgA (LocalizedModule.mk x d)))
      rw [isLocalizedModule_map_mk]
      change b₂ (algebraMap R (Localization D) d.val)
          (canonicalLocalizedMap (D := D) (f := gB) aB b₂ hgB (LocalizedModule.mk (u x) d)) =
        b₂ (algebraMap R (Localization D) d.val)
          (v (canonicalLocalizedMap (D := D) (f := gA) aA b₁ hgA (LocalizedModule.mk x d)))
      rw [canonicalLocalizedMap_mk, canonicalLocalizedMap_mk, ← hv d.val,
        ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul,
        algebraMap_mul_mk_one, map_one, map_one, one_apply_eq_self, one_apply_eq_self, hsq x]
  have hBij₃ : Function.Bijective φ₃ :=
    AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      lu₁.toAddMonoidHom lu₂.toAddMonoidHom lu₃.toAddMonoidHom lu₄.toAddMonoidHom
      v₁.toAddMonoidHom v₂.toAddMonoidHom v₃.toAddMonoidHom v₄.toAddMonoidHom
      φ₁.toAddMonoidHom φ₂.toAddMonoidHom φ₃.toAddMonoidHom φ₄.toAddMonoidHom φ₅.toAddMonoidHom
      (hcomm_sq P₁.ordinaryAction P₂.ordinaryAction P₁.fractionAction P₂.fractionAction
        f₁ f₂ P₁.commute P₂.commute u₁ v₁ hu₁ hv₁ hsq₁).symm
      (hcomm_sq P₂.ordinaryAction actV₃ P₂.fractionAction actW₃
        f₂ f₃ P₂.commute hcomm₃ u₂ v₂ hu₂ hv₂ hsq₂).symm
      (hcomm_sq actV₃ P₄.ordinaryAction actW₃ P₄.fractionAction
        f₃ f₄ hcomm₃ P₄.commute u₃ v₃ hu₃ hv₃ hsq₃).symm
      (hcomm_sq P₄.ordinaryAction P₅.ordinaryAction P₄.fractionAction P₅.fractionAction
        f₄ f₅ P₄.commute P₅.commute u₄ v₄ hu₄ hv₄ hsq₄).symm
      (LocalizedModule.map_exact D u₁R u₂R hexV₁)
      (LocalizedModule.map_exact D u₂R u₃R hexV₂)
      (LocalizedModule.map_exact D u₃R u₄R hexV₃)
      hexW₁ hexW₂ hexW₃ hBij₁.2 hBij₂ hBij₄ hBij₅.1
  exact ofBijectiveLocalized actV₃ actW₃ hcomm₃ hBij₃

end Stability

end PageFractionMap

/-! ## Section 2: Thick-envelope propagation of `PageFractionMap` in pretriangulated categories -/

section TriangulatedPropagation

variable {k : Type} [Field k] {R : Type} [CommRing R] (D : Submonoid R)
  {𝒞 𝒟 : Type*} [Category.{0} 𝒞] [Category.{0} 𝒟]
  [Preadditive 𝒞] [Preadditive 𝒟] [Linear k 𝒞] [Linear k 𝒟]
  [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  (F : 𝒞 ⥤ 𝒟) [F.Additive] [F.Linear k] [F.CommShift ℤ] [F.IsTriangulated]
  (B : 𝒞) (ρ : R →+* End B)

/-- Postcomposition action of `R` on `A ⟶ B⟦j⟧` via `ρ : R →+* End B`. -/
def targetHomAction (A : 𝒞) (j : ℤ) : R →+* Module.End k (A ⟶ B⟦j⟧) where
  toFun r :=
    { toFun := fun x => x ≫ (ρ r).asHom⟦j⟧'
      map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c _ => Linear.smul_comp _ _ _ c _ _ }
  map_one' := LinearMap.ext fun x => by
    change x ≫ (ρ 1).asHom⟦j⟧' = x
    rw [map_one, End.one_asHom, (shiftFunctor 𝒞 j).map_id, Category.comp_id]
  map_mul' r₁ r₂ := LinearMap.ext fun x => by
    change x ≫ (ρ (r₁ * r₂)).asHom⟦j⟧' = (x ≫ (ρ r₂).asHom⟦j⟧') ≫ (ρ r₁).asHom⟦j⟧'
    simp only [map_mul, End.mul_asHom, Functor.map_comp, Category.assoc]
  map_zero' := LinearMap.ext fun x => by
    change x ≫ (ρ 0).asHom⟦j⟧' = 0
    simp only [map_zero, End.zero_asHom, Functor.map_zero, comp_zero]
  map_add' r₁ r₂ := LinearMap.ext fun x => by
    change x ≫ (ρ (r₁ + r₂)).asHom⟦j⟧' = x ≫ (ρ r₁).asHom⟦j⟧' + x ≫ (ρ r₂).asHom⟦j⟧'
    simp only [map_add, End.add_asHom, Functor.map_add, Preadditive.comp_add]

omit [Preadditive 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟] [F.Additive] [F.IsTriangulated] in
private theorem map_shift_rho_isIso
    (hIso : ∀ d : D, IsIso (F.map (ρ d.val).asHom)) (j : ℤ) (d : D) :
    IsIso (F.map ((ρ d.val).asHom⟦j⟧')) := by
  have := hIso d
  have hnat : F.map ((ρ d.val).asHom⟦j⟧') =
      (F.commShiftIso j).hom.app B ≫ (F.map (ρ d.val).asHom)⟦j⟧' ≫
        (F.commShiftIso j).inv.app B := by
    rw [← F.commShiftIso_hom_naturality_assoc (ρ d.val).asHom j, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  rw [hnat]
  infer_instance

/-- Postcomposition action of `Localization D` on `F.obj A ⟶ F.obj (B⟦j⟧)`
obtained by inverting `F.map ((ρ d.val).asHom⟦j⟧')`. -/
def targetHomFractionAction (hIso : ∀ d : D, IsIso (F.map (ρ d.val).asHom)) (A : 𝒞) (j : ℤ) :
    Localization D →+* Module.End k (F.obj A ⟶ F.obj (B⟦j⟧)) :=
  let base : R →+* Module.End k (F.obj A ⟶ F.obj (B⟦j⟧)) :=
    { toFun := fun r =>
        { toFun := fun g => g ≫ F.map ((ρ r).asHom⟦j⟧')
          map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
          map_smul' := fun c _ => Linear.smul_comp _ _ _ c _ _ }
      map_one' := LinearMap.ext fun g => by
        change g ≫ F.map ((ρ 1).asHom⟦j⟧') = g
        rw [map_one, End.one_asHom, (shiftFunctor 𝒞 j).map_id, F.map_id, Category.comp_id]
      map_mul' := fun r₁ r₂ => LinearMap.ext fun g => by
        change g ≫ F.map ((ρ (r₁ * r₂)).asHom⟦j⟧') =
          (g ≫ F.map ((ρ r₂).asHom⟦j⟧')) ≫ F.map ((ρ r₁).asHom⟦j⟧')
        simp only [map_mul, End.mul_asHom, Functor.map_comp, Category.assoc]
      map_zero' := LinearMap.ext fun g => by
        change g ≫ F.map ((ρ 0).asHom⟦j⟧') = 0
        simp only [map_zero, End.zero_asHom, Functor.map_zero, comp_zero]
      map_add' := fun r₁ r₂ => LinearMap.ext fun g => by
        change g ≫ F.map ((ρ (r₁ + r₂)).asHom⟦j⟧') =
          g ≫ F.map ((ρ r₁).asHom⟦j⟧') + g ≫ F.map ((ρ r₂).asHom⟦j⟧')
        simp only [map_add, End.add_asHom, Functor.map_add, Preadditive.comp_add] }
  let unitAt (d : D) : (Module.End k (F.obj A ⟶ F.obj (B⟦j⟧)))ˣ :=
    have := map_shift_rho_isIso D F B ρ hIso j d
    { val := base d.val
      inv :=
        { toFun := fun g => g ≫ inv (F.map ((ρ d.val).asHom⟦j⟧'))
          map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
          map_smul' := fun c _ => Linear.smul_comp _ _ _ c _ _ }
      val_inv := LinearMap.ext fun g => by
        change (g ≫ inv (F.map ((ρ d.val).asHom⟦j⟧'))) ≫ F.map ((ρ d.val).asHom⟦j⟧') = g
        rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      inv_val := LinearMap.ext fun g => by
        change (g ≫ F.map ((ρ d.val).asHom⟦j⟧')) ≫ inv (F.map ((ρ d.val).asHom⟦j⟧')) = g
        rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] }
  let fD : D →* (Module.End k (F.obj A ⟶ F.obj (B⟦j⟧)))ˣ :=
    { toFun := unitAt
      map_one' := Units.ext (by simp [unitAt])
      map_mul' := fun d₁ d₂ => Units.ext (by simp [unitAt]) }
  OreLocalization.universalHom base fD (fun _ => rfl)

omit [Linear k 𝒞] [Functor.Linear k F] in
theorem targetHomFractionAction_algebraMap
    (hIso : ∀ d : D, IsIso (F.map (ρ d.val).asHom)) (A : 𝒞) (j : ℤ) (r : R)
    (g : F.obj A ⟶ F.obj (B⟦j⟧)) :
    targetHomFractionAction (k := k) D F B ρ hIso A j (algebraMap R (Localization D) r) g =
      g ≫ F.map ((ρ r).asHom⟦j⟧') := by
  unfold targetHomFractionAction
  have hnum : algebraMap R (Localization D) r = OreLocalization.numeratorHom r := rfl
  rw [hnum, OreLocalization.universalHom_commutes]
  rfl

theorem targetHomAction_commute
    (hIso : ∀ d : D, IsIso (F.map (ρ d.val).asHom)) (A : 𝒞) (j : ℤ) (r : R) (x : A ⟶ B⟦j⟧) :
    targetHomFractionAction (k := k) D F B ρ hIso A j (algebraMap R (Localization D) r)
        (F.mapLinearMap (R := k) x) =
      F.mapLinearMap (R := k) (targetHomAction (k := k) B ρ A j r x) := by
  rw [targetHomFractionAction_algebraMap]
  exact (F.map_comp x ((ρ r).asHom⟦j⟧')).symm

/-- Build the canonical target `PageFractionMap D` on `F.mapLinearMap` for
`(A, B⟦j⟧)` from target fraction clearing and target torsion. -/
def targetHomPageFractionMap
    (hIso : ∀ d : D, IsIso (F.map (ρ d.val).asHom)) (A : 𝒞) (j : ℤ)
    (hClear : ∀ g : F.obj A ⟶ F.obj (B⟦j⟧), ∃ (d : D) (x : A ⟶ B⟦j⟧),
      g ≫ F.map ((ρ d.val).asHom⟦j⟧') = F.map x)
    (hTor : ∀ x : A ⟶ B⟦j⟧, F.map x = 0 → ∃ d : D, x ≫ (ρ d.val).asHom⟦j⟧' = 0) :
    PageFractionMap D (F.mapLinearMap (R := k) : (A ⟶ B⟦j⟧) →ₗ[k] (F.obj A ⟶ F.obj (B⟦j⟧))) where
  ordinaryAction := targetHomAction (k := k) B ρ A j
  fractionAction := targetHomFractionAction (k := k) D F B ρ hIso A j
  commute := targetHomAction_commute (k := k) D F B ρ hIso A j
  clearDenominator := fun g => by
    obtain ⟨d, x, hx⟩ := hClear g
    exact ⟨d, x, (targetHomFractionAction_algebraMap (k := k) D F B ρ hIso A j d.val g).trans hx⟩
  torsion := fun x => by
    refine ⟨hTor x, fun ⟨d, hd⟩ => ?_⟩
    have hd' : x ≫ (ρ d.val).asHom⟦j⟧' = 0 := hd
    have := map_shift_rho_isIso D F B ρ hIso j d
    apply (cancel_mono (F.map ((ρ d.val).asHom⟦j⟧'))).mp
    change F.map x ≫ F.map ((ρ d.val).asHom⟦j⟧') = 0 ≫ F.map ((ρ d.val).asHom⟦j⟧')
    rw [← F.map_comp, hd', F.map_zero, zero_comp]

/-- Objects `A : 𝒞` on which `F.mapLinearMap : (A ⟶ B⟦j⟧) →ₗ[k] (F.obj A ⟶ F.obj (B⟦j⟧))`
admits the canonical target `PageFractionMap D` for every shift `j : ℤ`. -/
def targetFractionObjects : ObjectProperty 𝒞 := fun A =>
  ∀ j : ℤ,
    (∀ g : F.obj A ⟶ F.obj (B⟦j⟧), ∃ (d : D) (x : A ⟶ B⟦j⟧),
      g ≫ F.map ((ρ d.val).asHom⟦j⟧') = F.map x) ∧
    (∀ x : A ⟶ B⟦j⟧, F.map x = 0 → ∃ d : D, x ≫ (ρ d.val).asHom⟦j⟧' = 0)

/-- Extract the `PageFractionMap D` on `(A ⟶ B⟦j⟧)` from membership in
`targetFractionObjects`. -/
def targetFractionObjects.pageFractionMap
    (hIso : ∀ d : D, IsIso (F.map (ρ d.val).asHom)) {A : 𝒞}
    (hA : targetFractionObjects D F B ρ A) (j : ℤ) :
    PageFractionMap D (F.mapLinearMap (R := k) : (A ⟶ B⟦j⟧) →ₗ[k] (F.obj A ⟶ F.obj (B⟦j⟧))) :=
  targetHomPageFractionMap (k := k) D F B ρ hIso A j (hA j).1 (hA j).2

instance : (targetFractionObjects D F B ρ).ContainsZero where
  exists_zero := ⟨0, isZero_zero 𝒞, fun _ =>
    ⟨fun _ => ⟨1, 0, (F.map_isZero (isZero_zero 𝒞)).eq_of_src _ _⟩,
      fun _ _ => ⟨1, (isZero_zero 𝒞).eq_of_src _ _⟩⟩⟩

instance : (targetFractionObjects D F B ρ).IsClosedUnderIsomorphisms where
  of_iso e hA j := by
    refine ⟨fun g => ?_, fun x hx => ?_⟩
    · obtain ⟨d, x, hx⟩ := (hA j).1 (F.map e.hom ≫ g)
      refine ⟨d, e.inv ≫ x, ?_⟩
      rw [F.map_comp, ← hx, ← Category.assoc, ← Category.assoc, ← F.map_comp,
        e.inv_hom_id, F.map_id, Category.id_comp]
    · obtain ⟨d, hd⟩ := (hA j).2 (e.hom ≫ x) (by rw [F.map_comp, hx, comp_zero])
      refine ⟨d, ?_⟩
      calc
        x ≫ (ρ d.val).asHom⟦j⟧' = e.inv ≫ (e.hom ≫ x) ≫ (ρ d.val).asHom⟦j⟧' := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
        _ = 0 := by rw [hd, comp_zero]

instance : (targetFractionObjects D F B ρ).IsStableUnderRetracts where
  of_retract r hA j := by
    refine ⟨fun g => ?_, fun x hx => ?_⟩
    · obtain ⟨d, x, hx⟩ := (hA j).1 (F.map r.r ≫ g)
      refine ⟨d, r.i ≫ x, ?_⟩
      rw [F.map_comp, ← hx, ← Category.assoc, ← Category.assoc, ← F.map_comp,
        r.retract, F.map_id, Category.id_comp]
    · obtain ⟨d, hd⟩ := (hA j).2 (r.r ≫ x) (by rw [F.map_comp, hx, comp_zero])
      refine ⟨d, ?_⟩
      calc
        x ≫ (ρ d.val).asHom⟦j⟧' = r.i ≫ (r.r ≫ x) ≫ (ρ d.val).asHom⟦j⟧' := by
          rw [← Category.assoc, ← Category.assoc, r.retract, Category.id_comp]
        _ = 0 := by rw [hd, comp_zero]

instance : (targetFractionObjects D F B ρ).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun A hA j => by
    let eA : A ≅ (A⟦a⟧)⟦-a⟧ := ((shiftFunctorCompIsoId 𝒞 a (-a) (add_neg_cancel a)).app A).symm
    let eB : (B⟦j⟧)⟦-a⟧ ≅ B⟦j + (-a)⟧ := (shiftFunctorAdd 𝒞 j (-a)).symm.app B
    have heB_nat (r : R) :
        ((ρ r).asHom⟦j⟧')⟦-a⟧' ≫ eB.hom = eB.hom ≫ (ρ r).asHom⟦j + (-a)⟧' :=
      (shiftFunctorAdd 𝒞 j (-a)).inv.naturality (ρ r).asHom
    refine ⟨fun g => ?_, fun x hx => ?_⟩
    · let g' : F.obj A ⟶ F.obj (B⟦j + (-a)⟧) :=
        F.map eA.hom ≫ (F.commShiftIso (-a)).hom.app (A⟦a⟧) ≫
          g⟦-a⟧' ≫ (F.commShiftIso (-a)).inv.app (B⟦j⟧) ≫ F.map eB.hom
      obtain ⟨d, y, hy⟩ := (hA (j + (-a))).1 g'
      let x₀ : (A⟦a⟧)⟦-a⟧ ⟶ (B⟦j⟧)⟦-a⟧ := eA.inv ≫ y ≫ eB.inv
      obtain ⟨x, hx⟩ := (shiftEquiv 𝒞 (-a)).functor.map_surjective x₀
      refine ⟨d, x, ?_⟩
      have hcomm_nat : (F.map ((ρ d.val).asHom⟦j⟧'))⟦-a⟧' ≫
          (F.commShiftIso (-a)).inv.app (B⟦j⟧) =
          (F.commShiftIso (-a)).inv.app (B⟦j⟧) ≫ F.map (((ρ d.val).asHom⟦j⟧')⟦-a⟧') :=
        F.commShiftIso_inv_naturality ((ρ d.val).asHom⟦j⟧') (-a)
      have hstep : (g ≫ F.map ((ρ d.val).asHom⟦j⟧'))⟦-a⟧' = (F.map x)⟦-a⟧' := by
        apply (cancel_epi ((F.commShiftIso (-a)).hom.app (A⟦a⟧))).mp
        apply (cancel_epi (F.map eA.hom)).mp
        apply (cancel_mono ((F.commShiftIso (-a)).inv.app (B⟦j⟧))).mp
        apply (cancel_mono (F.map eB.hom)).mp
        simp only [Category.assoc]
        calc
          F.map eA.hom ≫ (F.commShiftIso (-a)).hom.app (A⟦a⟧) ≫
              (g ≫ F.map ((ρ d.val).asHom⟦j⟧'))⟦-a⟧' ≫
              (F.commShiftIso (-a)).inv.app (B⟦j⟧) ≫ F.map eB.hom
              = F.map eA.hom ≫ (F.commShiftIso (-a)).hom.app (A⟦a⟧) ≫
                  g⟦-a⟧' ≫ ((F.map ((ρ d.val).asHom⟦j⟧'))⟦-a⟧' ≫
                  (F.commShiftIso (-a)).inv.app (B⟦j⟧)) ≫ F.map eB.hom := by
                simp only [Functor.map_comp, Category.assoc]
          _ = F.map eA.hom ≫ (F.commShiftIso (-a)).hom.app (A⟦a⟧) ≫
                g⟦-a⟧' ≫ (F.commShiftIso (-a)).inv.app (B⟦j⟧) ≫
                F.map (((ρ d.val).asHom⟦j⟧')⟦-a⟧') ≫ F.map eB.hom := by
                rw [hcomm_nat, Category.assoc]
          _ = g' ≫ F.map ((ρ d.val).asHom⟦j + (-a)⟧') := by
                simp only [g', Category.assoc, ← F.map_comp, heB_nat]
          _ = F.map y := hy
          _ = F.map (eA.hom ≫ x₀ ≫ eB.hom) := by
                simp only [x₀, Category.assoc, Iso.inv_hom_id, Category.comp_id,
                  Iso.hom_inv_id_assoc]
          _ = F.map eA.hom ≫ F.map (x⟦-a⟧') ≫ F.map eB.hom := by
                rw [← hx]
                simp only [Functor.map_comp]
                rfl
          _ = F.map eA.hom ≫ (F.commShiftIso (-a)).hom.app (A⟦a⟧) ≫
                (F.map x)⟦-a⟧' ≫ (F.commShiftIso (-a)).inv.app (B⟦j⟧) ≫ F.map eB.hom := by
                rw [F.commShiftIso_inv_naturality_assoc x (-a),
                  Iso.hom_inv_id_app_assoc]
      exact (shiftEquiv 𝒟 (-a)).functor.map_injective hstep
    · let y : A ⟶ B⟦j + (-a)⟧ := eA.hom ≫ x⟦-a⟧' ≫ eB.hom
      have hy0 : F.map y = 0 := by
        have hx' : F.map (x⟦-a⟧') = 0 := by
          apply (cancel_mono ((F.commShiftIso (-a)).hom.app (B⟦j⟧))).mp
          rw [F.commShiftIso_hom_naturality x (-a), hx, Functor.map_zero, comp_zero, zero_comp]
        simp only [y, F.map_comp, hx', zero_comp, comp_zero]
      obtain ⟨d, hd⟩ := (hA (j + (-a))).2 y hy0
      refine ⟨d, (shiftEquiv 𝒞 (-a)).functor.map_injective ?_⟩
      change (x ≫ (ρ d.val).asHom⟦j⟧')⟦-a⟧' = (0 : A⟦a⟧ ⟶ B⟦j⟧)⟦-a⟧'
      rw [Functor.map_comp, Functor.map_zero]
      apply (cancel_epi eA.hom).mp
      apply (cancel_mono eB.hom).mp
      rw [comp_zero, zero_comp, Category.assoc, Category.assoc, heB_nat]
      simpa only [y, Category.assoc] using hd⟩

include k in
private theorem targetFractionObjects_isTriangulatedClosed₂
    (hIso : ∀ d : D, IsIso (F.map (ρ d.val).asHom)) :
    (targetFractionObjects D F B ρ).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ j => by
    have h₁' : targetFractionObjects D F B ρ (T.obj₁⟦(1 : ℤ)⟧) :=
      ((targetFractionObjects D F B ρ).prop_shift_iff _ _).1
        ((targetFractionObjects D F B ρ).le_shift (1 : ℤ) _ h₁)
    have h₃' : targetFractionObjects D F B ρ (T.obj₃⟦(-1 : ℤ)⟧) :=
      ((targetFractionObjects D F B ρ).prop_shift_iff _ _).1
        ((targetFractionObjects D F B ρ).le_shift (-1 : ℤ) _ h₃)
    let u₁ : (T.obj₁⟦(1 : ℤ)⟧ ⟶ B⟦j⟧) →ₗ[k] (T.obj₃ ⟶ B⟦j⟧) :=
      { toFun := fun f => T.mor₃ ≫ f
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _ }
    let u₂ : (T.obj₃ ⟶ B⟦j⟧) →ₗ[k] (T.obj₂ ⟶ B⟦j⟧) :=
      { toFun := fun f => T.mor₂ ≫ f
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _ }
    let u₃ : (T.obj₂ ⟶ B⟦j⟧) →ₗ[k] (T.obj₁ ⟶ B⟦j⟧) :=
      { toFun := fun f => T.mor₁ ≫ f
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _ }
    let u₄ : (T.obj₁ ⟶ B⟦j⟧) →ₗ[k] (T.obj₃⟦(-1 : ℤ)⟧ ⟶ B⟦j⟧) :=
      { toFun := fun f => T.invRotate.mor₁ ≫ f
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _ }
    let v₁ : (F.obj (T.obj₁⟦(1 : ℤ)⟧) ⟶ F.obj (B⟦j⟧)) →ₗ[k] (F.obj T.obj₃ ⟶ F.obj (B⟦j⟧)) :=
      { toFun := fun g => F.map T.mor₃ ≫ g
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _ }
    let v₂ : (F.obj T.obj₃ ⟶ F.obj (B⟦j⟧)) →ₗ[k] (F.obj T.obj₂ ⟶ F.obj (B⟦j⟧)) :=
      { toFun := fun g => F.map T.mor₂ ≫ g
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _ }
    let v₃ : (F.obj T.obj₂ ⟶ F.obj (B⟦j⟧)) →ₗ[k] (F.obj T.obj₁ ⟶ F.obj (B⟦j⟧)) :=
      { toFun := fun g => F.map T.mor₁ ≫ g
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _ }
    let v₄ : (F.obj T.obj₁ ⟶ F.obj (B⟦j⟧)) →ₗ[k]
        (F.obj (T.obj₃⟦(-1 : ℤ)⟧) ⟶ F.obj (B⟦j⟧)) :=
      { toFun := fun g => F.map T.invRotate.mor₁ ≫ g
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun _ _ => Linear.comp_smul _ _ _ _ _ _ }
    let hP₂ := PageFractionMap.ofFiveLemma
      u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄
      (targetFractionObjects.pageFractionMap (k := k) D F B ρ hIso h₁' j)
      (targetFractionObjects.pageFractionMap (k := k) D F B ρ hIso h₃ j)
      (targetHomAction (k := k) B ρ T.obj₂ j)
      (targetHomFractionAction (k := k) D F B ρ hIso T.obj₂ j)
      (targetHomAction_commute (k := k) D F B ρ hIso T.obj₂ j)
      (targetFractionObjects.pageFractionMap (k := k) D F B ρ hIso h₁ j)
      (targetFractionObjects.pageFractionMap (k := k) D F B ρ hIso h₃' j)
      (fun _ _ => (Category.assoc _ _ _).symm)
      (fun _ _ => (Category.assoc _ _ _).symm)
      (fun _ _ => (Category.assoc _ _ _).symm)
      (fun _ _ => (Category.assoc _ _ _).symm)
      (fun r w => by
        change F.map T.mor₃ ≫ targetHomFractionAction (k := k) D F B ρ hIso _ j _ w =
          targetHomFractionAction (k := k) D F B ρ hIso _ j _ (F.map T.mor₃ ≫ w)
        simp only [targetHomFractionAction_algebraMap, Category.assoc])
      (fun r w => by
        change F.map T.mor₂ ≫ targetHomFractionAction (k := k) D F B ρ hIso _ j _ w =
          targetHomFractionAction (k := k) D F B ρ hIso _ j _ (F.map T.mor₂ ≫ w)
        simp only [targetHomFractionAction_algebraMap, Category.assoc])
      (fun r w => by
        change F.map T.mor₁ ≫ targetHomFractionAction (k := k) D F B ρ hIso _ j _ w =
          targetHomFractionAction (k := k) D F B ρ hIso _ j _ (F.map T.mor₁ ≫ w)
        simp only [targetHomFractionAction_algebraMap, Category.assoc])
      (fun r w => by
        change F.map T.invRotate.mor₁ ≫ targetHomFractionAction (k := k) D F B ρ hIso _ j _ w =
          targetHomFractionAction (k := k) D F B ρ hIso _ j _ (F.map T.invRotate.mor₁ ≫ w)
        simp only [targetHomFractionAction_algebraMap, Category.assoc])
      (fun x => F.map_comp T.mor₃ x)
      (fun x => F.map_comp T.mor₂ x)
      (fun x => F.map_comp T.mor₁ x)
      (fun x => F.map_comp T.invRotate.mor₁ x)
      (Triangle.exact_leftComp (rot_of_distTriang T hT) (B⟦j⟧))
      (Triangle.exact_leftComp hT (B⟦j⟧))
      (Triangle.exact_leftComp (inv_rot_of_distTriang T hT) (B⟦j⟧))
      (Triangle.exact_leftComp (F.map_distinguished _ (rot_of_distTriang T hT)) (F.obj (B⟦j⟧)))
      (Triangle.exact_leftComp (F.map_distinguished T hT) (F.obj (B⟦j⟧)))
      (Triangle.exact_leftComp (F.map_distinguished _ (inv_rot_of_distTriang T hT)) (F.obj (B⟦j⟧)))
    refine ⟨fun g => ?_, fun x hx => ?_⟩
    · obtain ⟨d, x, hx⟩ := hP₂.clearDenominator g
      exact ⟨d, x,
        (targetHomFractionAction_algebraMap (k := k) D F B ρ hIso T.obj₂ j d.val g).symm.trans hx⟩
    · exact (hP₂.torsion x).mp hx

include k in
/-- **Thick-envelope propagation of `PageFractionMap`**: if the canonical target
`PageFractionMap D` holds on morphisms from every generator in `P` to all shifts
`B⟦j⟧`, then it automatically holds on morphisms from every object in the thick
triangulated envelope `P.triangEnvelope` to all shifts `B⟦j⟧` (F 3148–3179). -/
theorem targetFractionObjects_triangEnvelope
    (hIso : ∀ d : D, IsIso (F.map (ρ d.val).asHom)) {P : ObjectProperty 𝒞}
    (hP : P ≤ targetFractionObjects D F B ρ) :
    P.triangEnvelope ≤ targetFractionObjects D F B ρ := by
  have := targetFractionObjects_isTriangulatedClosed₂ (k := k) D F B ρ hIso
  have : (targetFractionObjects D F B ρ).IsTriangulated := {}
  exact P.triangEnvelope_le_iff.mpr hP

/-- Direct `PageFractionMap D` constructor for any object `A ∈ P.triangEnvelope`
once target fractions are verified on generators `P` (F 3148–3179). -/
def targetPageFractionMapOfTriangEnvelope
    (hIso : ∀ d : D, IsIso (F.map (ρ d.val).asHom)) {P : ObjectProperty 𝒞}
    (hP : P ≤ targetFractionObjects D F B ρ) {A : 𝒞} (hA : P.triangEnvelope A) (j : ℤ) :
    PageFractionMap D (F.mapLinearMap (R := k) : (A ⟶ B⟦j⟧) →ₗ[k] (F.obj A ⟶ F.obj (B⟦j⟧))) :=
  targetFractionObjects.pageFractionMap (k := k) D F B ρ hIso
    (targetFractionObjects_triangEnvelope (k := k) D F B ρ hIso hP A hA) j

end TriangulatedPropagation

/-! ## Section 3: DG-functor hull transport and full `DetectionPageSewing` assembly -/

section DGHullCohomology

variable {k : Type} [Field k]

private abbrev dgHull (D : DGCat k) :=
  (DGTwistedObject.oneSided k (DGCat.InternalTranslate D)).FullSubcategory

private def dgHullObj (D : DGCat k) (X : D.Obj) (q : ℤ) : dgHull D :=
  let t : DGCat.InternalTranslate D := ⟨X, q⟩
  let m := (DGAdditiveClosure.embedding k).obj ((DGShiftClosure.ι k).obj t)
  ⟨DGHomotopyCategory.of k (DGTwistedObject.ofObj k m),
    (DGTwistedObject.oneSided_of_iff _).2 (DGTwistedObject.isOneSided_ofObj _)⟩

private def dgHullOfCycle (D : DGCat k) (X : D.Obj) (q : ℤ)
    (u : (D.Hom X X).ZeroCycle) : dgHullObj D X q ⟶ dgHullObj D X q :=
  let f := DGCat.InternalTranslate.homOfZeroCycle u.val.val u.val.property u.property q
  ObjectProperty.homMk ((DGTwistedObject.embedding k).mapDGHomotopyCategory.map
    ((DGAdditiveClosure.embedding k).mapDGHomotopyCategory.map
      ((DGShiftClosure.ι k).mapDGHomotopyCategory.map f)))

private abbrev dgPureObj (D : DGCat k) (X : D.Obj) (q s : ℤ) :
    DGTwistedObject k (DGAdditiveClosure (DGShiftClosure (DGCat.InternalTranslate D))) :=
  DGTwistedObject.ofObj k
    ⟨PUnit, fun _ => (⟨⟨X, q⟩, (0 : ℤ) + s⟩ : DGShiftClosure (DGCat.InternalTranslate D))⟩

private theorem dgShifted_ofObj_eq (D : DGCat k) (X : D.Obj) (q s : ℤ) :
    (DGTwistedObject.shiftFunctor k s).obj
      (DGTwistedObject.ofObj k
        ((DGAdditiveClosure.embedding k).obj
          ((DGShiftClosure.ι k).obj (⟨X, q⟩ : DGCat.InternalTranslate D)))) =
      dgPureObj D X q s :=
  DGTwistedObject.shiftFunctor_obj_ofObj s _

private def dgHullShiftIso (D : DGCat k) (X : D.Obj) (q s : ℤ) :
    ((dgHullObj D X q)⟦s⟧).obj ≅ DGHomotopyCategory.of k (dgPureObj D X q s) :=
  ((DGTwistedObject.oneSided k (DGCat.InternalTranslate D)).ι.commShiftIso s).app
    (dgHullObj D X q) ≪≫
    eqToIso (by
      change ((dgHullObj D X q).obj)⟦s⟧ = _
      rw [dgHullObj, DGTwistedObject.shiftFunctor_obj_of]
      exact congrArg (DGHomotopyCategory.of k) (dgShifted_ofObj_eq D X q s))

private def dgItCompEquiv (D : DGCat k) (X Y : DGCat.InternalTranslate D) (n : ℤ) :
    DGHom k n X Y ≃ₗ[k] DGCat.InternalTranslate.component X Y n :=
  LinearEquiv.refl k _

private theorem dgIt_d_val (D : DGCat k) {X Y : DGCat.InternalTranslate D} {m l : ℤ}
    (hml : m + 1 = l) (x : DGHom k m X Y) :
    (dgItCompEquiv D X Y l (((dgHomComplex k X Y).d m l).hom x)).val =
      Y.shift.negOnePow • (D.Hom X.base Y.base).d (dgItCompEquiv D X Y m x).val := by
  subst hml
  change (((DGCat.InternalTranslate.homCochain X Y).d m (m + 1)).hom
    (dgItCompEquiv D X Y m x)).val = _
  simp only [DGCat.InternalTranslate.homCochain, CochainComplex.of_d, ModuleCat.hom_ofHom]
  rfl

private theorem dgIt_comp_val (D : DGCat k) {X Y Z : DGCat.InternalTranslate D} {p q n : ℤ}
    (h : p + q = n) (f : DGHom k p X Y) (g : DGHom k q Y Z) :
    (dgItCompEquiv D X Z n (dgComp k f g h)).val =
      (p * q).negOnePow • D.compL X.base Y.base Z.base
        (dgItCompEquiv D Y Z q g).val (dgItCompEquiv D X Y p f).val := by
  rw [(DGCat.InternalTranslate.dgData D).dgComp_toDGCategory]
  rfl

private def dgPureHomEquiv (D : DGCat k) (X Y : D.Obj) (q r s j n : ℤ) :
    DGHom k n (dgPureObj D X q s) (dgPureObj D Y r j) ≃ₗ[k]
      DGCat.InternalTranslate.component (⟨X, q⟩ : DGCat.InternalTranslate D)
        ⟨Y, r⟩ (n + ((0 + j) - (0 + s))) where
  toFun f :=
    dgItCompEquiv D ⟨X, q⟩ ⟨Y, r⟩ (n + ((0 + j) - (0 + s)))
      (DGShiftClosure.dgHomEquiv k _ _ n
        (DGAdditiveClosure.dgHomEquiv k _ _ n
          (DGTwistedObject.dgHomEquiv k _ _ n f) PUnit.unit PUnit.unit))
  invFun x :=
    (DGTwistedObject.dgHomEquiv k _ _ n).symm
      ((DGAdditiveClosure.dgHomEquiv k _ _ n).symm fun _ _ =>
        (DGShiftClosure.dgHomEquiv k _ _ n).symm
          ((dgItCompEquiv D ⟨X, q⟩ ⟨Y, r⟩ (n + ((0 + j) - (0 + s)))).symm x))
  left_inv f := by
    apply (DGTwistedObject.dgHomEquiv k _ _ n).injective
    apply DGAdditiveClosure.dgHom_ext k
    intro i₁ i₂
    cases i₁; cases i₂
    simp
  right_inv x := by simp
  map_add' f₁ f₂ := by simp
  map_smul' c f := by simp

private theorem dgPureHomEquiv_d (D : DGCat k) (X Y : D.Obj) (q r s j n : ℤ)
    (f : DGHom k n (dgPureObj D X q s) (dgPureObj D Y r j)) :
    (dgPureHomEquiv D X Y q r s j (n + 1) (dgDifferential k n f)).val =
      ((j - s).negOnePow * r.negOnePow) •
        (D.Hom X Y).d (dgPureHomEquiv D X Y q r s j n f).val := by
  change (dgItCompEquiv D ⟨X, q⟩ ⟨Y, r⟩ (n + 1 + ((0 + j) - (0 + s)))
    (DGShiftClosure.dgHomEquiv k _ _ (n + 1)
      (DGAdditiveClosure.dgHomEquiv k _ _ (n + 1)
        (DGTwistedObject.dgHomEquiv k _ _ (n + 1) (dgDifferential k n f))
        PUnit.unit PUnit.unit))).val = _
  rw [DGTwistedObject.dgHomEquiv_dgDifferential]
  change (dgItCompEquiv D ⟨X, q⟩ ⟨Y, r⟩ (n + 1 + ((0 + j) - (0 + s)))
    (DGShiftClosure.dgHomEquiv k _ _ (n + 1)
      (DGAdditiveClosure.dgHomEquiv k _ _ (n + 1)
        (dgDifferential k n (DGTwistedObject.dgHomEquiv k _ _ n f) +
          n.negOnePow • dgComp k (DGTwistedObject.dgHomEquiv k _ _ n f) 0 rfl -
          dgComp k 0 (DGTwistedObject.dgHomEquiv k _ _ n f) (add_comm 1 n))
        PUnit.unit PUnit.unit))).val = _
  rw [dgComp_zero, zero_dgComp, smul_zero, add_zero, sub_zero,
    DGAdditiveClosure.dgHomEquiv_dgDifferential, DGShiftClosure.dgHomEquiv_dgDifferential,
    map_zsmul_unit]
  have hd := dgIt_d_val D (X := ⟨X, q⟩) (Y := ⟨Y, r⟩)
    (m := n + ((0 + j) - (0 + s))) (l := n + 1 + ((0 + j) - (0 + s))) (by omega)
    (DGShiftClosure.dgHomEquiv k _ _ n
      (DGAdditiveClosure.dgHomEquiv k _ _ n
        (DGTwistedObject.dgHomEquiv k _ _ n f) PUnit.unit PUnit.unit))
  have hval : (((0 + j) - (0 + s)).negOnePow •
      dgItCompEquiv D ⟨X, q⟩ ⟨Y, r⟩ (n + 1 + ((0 + j) - (0 + s)))
        (((dgHomComplex k _ _).d _ _).hom
          (DGShiftClosure.dgHomEquiv k _ _ n
            (DGAdditiveClosure.dgHomEquiv k _ _ n
              (DGTwistedObject.dgHomEquiv k _ _ n f) PUnit.unit PUnit.unit)))).val =
      ((0 + j) - (0 + s)).negOnePow •
        (dgItCompEquiv D ⟨X, q⟩ ⟨Y, r⟩ (n + 1 + ((0 + j) - (0 + s)))
          (((dgHomComplex k _ _).d _ _).hom
            (DGShiftClosure.dgHomEquiv k _ _ n
              (DGAdditiveClosure.dgHomEquiv k _ _ n
                (DGTwistedObject.dgHomEquiv k _ _ n f) PUnit.unit PUnit.unit)))).val := by
    simp only [Units.smul_def, AddSubgroupClass.coe_zsmul]
  refine hval.trans ?_
  rw [hd, smul_smul]
  exact congrArg (· • _) (by simp)

private theorem dgPureHomEquiv_closed (D : DGCat k) {X Y : D.Obj} {q r s j : ℤ}
    {f : DGHom k 0 (dgPureObj D X q s) (dgPureObj D Y r j)}
    (hf : f ∈ dgCycles k (dgPureObj D X q s) (dgPureObj D Y r j)) :
    (D.Hom X Y).d (dgPureHomEquiv D X Y q r s j 0 f).val = 0 := by
  have h0 : (dgPureHomEquiv D X Y q r s j (0 + 1) (dgDifferential k 0 f)).val = 0 := by
    rw [(mem_dgCycles k).mp hf, map_zero]
    rfl
  rw [dgPureHomEquiv_d D X Y q r s j 0 f] at h0
  exact (smul_eq_zero_iff_eq ((j - s).negOnePow * r.negOnePow)).mp h0

private theorem dgPureHomEquiv_mem_boundaries (D : DGCat k) {X Y : D.Obj} {q r s j : ℤ}
    {f : DGHom k 0 (dgPureObj D X q s) (dgPureObj D Y r j)}
    (hf : f ∈ dgCycles k (dgPureObj D X q s) (dgPureObj D Y r j)) :
    f ∈ dgBoundaries k (dgPureObj D X q s) (dgPureObj D Y r j) ↔
      (D.Hom X Y).cls (dgPureHomEquiv D X Y q r s j 0 f).val
        (dgPureHomEquiv_closed D hf) = 0 := by
  let E := D.Hom X Y
  let u : ℤˣ := (j - s).negOnePow * r.negOnePow
  rw [mem_dgBoundaries]
  constructor
  · rintro ⟨h, rfl⟩
    apply (E.cls_eq_zero_iff_exists _ _).mpr
    refine ⟨u • (dgPureHomEquiv D X Y q r s j (-1) h).val, ?_⟩
    rw [Units.smul_def, map_zsmul, ← Units.smul_def]
    exact (dgPureHomEquiv_d D X Y q r s j (-1) h).symm
  · intro h0
    obtain ⟨z, hz⟩ := (E.cls_eq_zero_iff_exists _ _).mp h0
    obtain ⟨l, hl, hdl⟩ := E.exists_primitive_of_mem_deg
      (dgPureHomEquiv D X Y q r s j 0 f).property z hz
    have hl' : l ∈ DGCat.InternalTranslate.component
        (⟨X, q⟩ : DGCat.InternalTranslate D) ⟨Y, r⟩ (-1 + ((0 + j) - (0 + s))) := by
      change l ∈ E.deg (-1 + ((0 + j) - (0 + s)) - (q - r)) (q - r)
      rwa [show -1 + ((0 + j) - (0 + s)) - (q - r) =
        (0 + ((0 + j) - (0 + s)) - (q - r)) - 1 by omega]
    let h := (dgPureHomEquiv D X Y q r s j (-1)).symm (u⁻¹ • ⟨l, hl'⟩)
    refine ⟨h, (dgPureHomEquiv D X Y q r s j 0).injective (Subtype.ext ?_)⟩
    refine (dgPureHomEquiv_d D X Y q r s j (-1) h).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    change u • E.d (u⁻¹ • l) = _
    have hm : E.d (u⁻¹ • l) = u⁻¹ • E.d l := by
      rw [Units.smul_def, Units.smul_def, map_zsmul]
    rw [hm, smul_smul, mul_inv_cancel, one_smul, hdl]

private def dgPureHomToCohomology (D : DGCat k) (X Y : D.Obj) (q r s j : ℤ) :
    (DGHomotopyCategory.of k (dgPureObj D X q s) ⟶
      DGHomotopyCategory.of k (dgPureObj D Y r j)) →ₗ[k] (D.Hom X Y).H :=
  let E := D.Hom X Y
  let toClass (f : DGHomotopyCategory.of k (dgPureObj D X q s) ⟶
      DGHomotopyCategory.of k (dgPureObj D Y r j)) : E.H :=
    let h := DGHomotopyCategory.exists_homOf_eq k f
    E.cls (dgPureHomEquiv D X Y q r s j 0 h.choose).val
      (dgPureHomEquiv_closed D h.choose_spec.choose)
  have eq_of_homOf : ∀ {f : DGHomotopyCategory.of k (dgPureObj D X q s) ⟶
      DGHomotopyCategory.of k (dgPureObj D Y r j)}
      (g : DGHom k 0 (dgPureObj D X q s) (dgPureObj D Y r j))
      (hg : g ∈ dgCycles k _ _),
      DGHomotopyCategory.homOf k g hg = f →
      toClass f = E.cls (dgPureHomEquiv D X Y q r s j 0 g).val
        (dgPureHomEquiv_closed D hg) := by
    intro f g hg hgf
    let h := DGHomotopyCategory.exists_homOf_eq k f
    have hdiff : h.choose - g ∈ dgBoundaries k _ _ :=
      (DGHomotopyCategory.homOf_eq_iff k h.choose_spec.choose hg).mp
        (h.choose_spec.choose_spec.trans hgf.symm)
    have hsub : E.cls (dgPureHomEquiv D X Y q r s j 0 (h.choose - g)).val
        (dgPureHomEquiv_closed D ((dgCycles k _ _).sub_mem h.choose_spec.choose hg)) = 0 :=
      (dgPureHomEquiv_mem_boundaries D ((dgCycles k _ _).sub_mem h.choose_spec.choose hg)).mp
        hdiff
    apply sub_eq_zero.mp
    refine Eq.trans ?_ hsub
    refine ((Submodule.mkQ (E.coboundaries.comap E.cocycles.subtype)).map_sub
      ⟨_, dgPureHomEquiv_closed D h.choose_spec.choose⟩
      ⟨_, dgPureHomEquiv_closed D hg⟩).symm.trans ?_
    exact E.cls_congr _ _ (by simp [map_sub])
  { toFun := toClass
    map_add' := fun f₁ f₂ => by
      obtain ⟨g₁, hg₁, he₁⟩ := DGHomotopyCategory.exists_homOf_eq k f₁
      obtain ⟨g₂, hg₂, he₂⟩ := DGHomotopyCategory.exists_homOf_eq k f₂
      have hadd : DGHomotopyCategory.homOf k (g₁ + g₂) ((dgCycles k _ _).add_mem hg₁ hg₂) =
          f₁ + f₂ := by
        rw [DGHomotopyCategory.homOf_add k g₁ g₂ hg₁ hg₂, he₁, he₂]
      rw [eq_of_homOf (g₁ + g₂) _ hadd, eq_of_homOf g₁ hg₁ he₁, eq_of_homOf g₂ hg₂ he₂]
      refine Eq.trans ?_
        ((Submodule.mkQ (E.coboundaries.comap E.cocycles.subtype)).map_add
          ⟨_, dgPureHomEquiv_closed D hg₁⟩ ⟨_, dgPureHomEquiv_closed D hg₂⟩)
      exact E.cls_congr _ _ (by simp [map_add])
    map_smul' := fun c f => by
      obtain ⟨g, hg, he⟩ := DGHomotopyCategory.exists_homOf_eq k f
      have hsmul : DGHomotopyCategory.homOf k (c • g) ((dgCycles k _ _).smul_mem c hg) =
          c • f := by
        rw [DGHomotopyCategory.homOf_smul k c g hg, he]
      rw [eq_of_homOf (c • g) _ hsmul, eq_of_homOf g hg he]
      change E.cls _ _ = c • E.cls _ _
      refine Eq.trans ?_
        ((Submodule.mkQ (E.coboundaries.comap E.cocycles.subtype)).map_smul c
          ⟨_, dgPureHomEquiv_closed D hg⟩)
      exact E.cls_congr _ _ (by simp [map_smul]) }

private theorem dgPureHomToCohomology_homOf (D : DGCat k) (X Y : D.Obj) (q r s j : ℤ)
    (g : DGHom k 0 (dgPureObj D X q s) (dgPureObj D Y r j)) (hg : g ∈ dgCycles k _ _) :
    dgPureHomToCohomology D X Y q r s j (DGHomotopyCategory.homOf k g hg) =
      (D.Hom X Y).cls (dgPureHomEquiv D X Y q r s j 0 g).val (dgPureHomEquiv_closed D hg) := by
  let E := D.Hom X Y
  let h := DGHomotopyCategory.exists_homOf_eq k (DGHomotopyCategory.homOf k g hg)
  have hdiff : h.choose - g ∈ dgBoundaries k _ _ :=
    (DGHomotopyCategory.homOf_eq_iff k h.choose_spec.choose hg).mp h.choose_spec.choose_spec
  have hsub : E.cls (dgPureHomEquiv D X Y q r s j 0 (h.choose - g)).val
      (dgPureHomEquiv_closed D ((dgCycles k _ _).sub_mem h.choose_spec.choose hg)) = 0 :=
    (dgPureHomEquiv_mem_boundaries D ((dgCycles k _ _).sub_mem h.choose_spec.choose hg)).mp hdiff
  apply sub_eq_zero.mp
  refine Eq.trans ?_ hsub
  refine ((Submodule.mkQ (E.coboundaries.comap E.cocycles.subtype)).map_sub
    ⟨_, dgPureHomEquiv_closed D h.choose_spec.choose⟩
    ⟨_, dgPureHomEquiv_closed D hg⟩).symm.trans ?_
  exact E.cls_congr _ _ (by simp [map_sub])

private theorem dgPureHomToCohomology_mem_Hdeg (D : DGCat k) (X Y : D.Obj) (q r s j : ℤ)
    (f : DGHomotopyCategory.of k (dgPureObj D X q s) ⟶
      DGHomotopyCategory.of k (dgPureObj D Y r j)) :
    dgPureHomToCohomology D X Y q r s j f ∈
      (D.Hom X Y).Hdeg ((j - s) - (q - r)) (q - r) := by
  obtain ⟨g, hg, rfl⟩ := DGHomotopyCategory.exists_homOf_eq k f
  rw [dgPureHomToCohomology_homOf]
  apply GComplex.cls_mem_Hdeg
  simpa only [DGCat.InternalTranslate.component, zero_add] using
    (dgPureHomEquiv D X Y q r s j 0 g).property

private theorem dgPureHomToCohomology_injective (D : DGCat k) (X Y : D.Obj) (q r s j : ℤ) :
    Function.Injective (dgPureHomToCohomology D X Y q r s j) := by
  intro f₁ f₂ h
  apply sub_eq_zero.mp
  have h0 : dgPureHomToCohomology D X Y q r s j (f₁ - f₂) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨g, hg, hgf⟩ := DGHomotopyCategory.exists_homOf_eq k (f₁ - f₂)
  rw [← hgf, dgPureHomToCohomology_homOf] at h0
  exact hgf.symm.trans ((DGHomotopyCategory.homOf_eq_zero_iff k hg).mpr
    ((dgPureHomEquiv_mem_boundaries D hg).mpr h0))

private theorem dgPureHomToCohomology_surjective_Hdeg (D : DGCat k) (X Y : D.Obj) (q r s j : ℤ)
    {ξ : (D.Hom X Y).H} (hξ : ξ ∈ (D.Hom X Y).Hdeg ((j - s) - (q - r)) (q - r)) :
    ∃ f : DGHomotopyCategory.of k (dgPureObj D X q s) ⟶
      DGHomotopyCategory.of k (dgPureObj D Y r j),
      dgPureHomToCohomology D X Y q r s j f = ξ := by
  let E := D.Hom X Y
  obtain ⟨x, hx, hdeg, rfl⟩ := E.exists_cls_of_mem_Hdeg hξ
  have hx' : x ∈ DGCat.InternalTranslate.component
      (⟨X, q⟩ : DGCat.InternalTranslate D) ⟨Y, r⟩ (0 + ((0 + j) - (0 + s))) := by
    simpa only [DGCat.InternalTranslate.component, zero_add] using hdeg
  let g := (dgPureHomEquiv D X Y q r s j 0).symm ⟨x, hx'⟩
  have hg : g ∈ dgCycles k (dgPureObj D X q s) (dgPureObj D Y r j) := by
    rw [mem_dgCycles]
    apply (dgPureHomEquiv D X Y q r s j (0 + 1)).injective
    apply Subtype.ext
    rw [dgPureHomEquiv_d D X Y q r s j 0, LinearEquiv.apply_symm_apply, hx, smul_zero, map_zero]
    rfl
  refine ⟨DGHomotopyCategory.homOf k g hg, ?_⟩
  rw [dgPureHomToCohomology_homOf]
  exact E.cls_congr _ _ (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _))

private def dgPureCycle (D : DGCat k) (X : D.Obj) (q s : ℤ)
    (z : (D.Hom X X).ZeroCycle) : DGHom k 0 (dgPureObj D X q s) (dgPureObj D X q s) :=
  (dgPureHomEquiv D X X q q s s 0).symm
    ⟨z.val.val, by simpa [DGCat.InternalTranslate.component] using z.property⟩

private theorem dgPureCycle_val (D : DGCat k) (X : D.Obj) (q s : ℤ)
    (z : (D.Hom X X).ZeroCycle) :
    (dgPureHomEquiv D X X q q s s 0 (dgPureCycle D X q s z)).val = z.val.val := by
  simp [dgPureCycle]

private theorem dgPureCycle_mem_dgCycles (D : DGCat k) (X : D.Obj) (q s : ℤ)
    (z : (D.Hom X X).ZeroCycle) :
    dgPureCycle D X q s z ∈ dgCycles k (dgPureObj D X q s) (dgPureObj D X q s) := by
  rw [mem_dgCycles]
  apply (dgPureHomEquiv D X X q q s s (0 + 1)).injective
  apply Subtype.ext
  rw [dgPureHomEquiv_d D X X q q s s 0, dgPureCycle_val, z.val.property, smul_zero, map_zero]
  rfl

private theorem dgMapPureObj_eq {C₁ C₂ : DGCat k} (F : DGCat.DGFunctor C₁ C₂)
    (X : C₁.Obj) (q s : ℤ) :
    F.perverseFunctor.mapDGTwistedComplex.obj (dgPureObj C₁ X q s) =
      dgPureObj C₂ (F.obj X) q s := by
  change (⟨_, F.perverseFunctor.mapDGShiftClosure.mapDGAdditiveClosure.dgMap 1 0, _⟩ :
      DGTwistedObject k _) =
    ⟨_, 0, _⟩
  congr 1
  exact map_zero _

private def dgMapPureObjIso {C₁ C₂ : DGCat k} (F : DGCat.DGFunctor C₁ C₂)
    (X : C₁.Obj) (q s : ℤ) :
    (F.perverseFiniteFunctor.obj ((dgHullObj C₁ X q)⟦s⟧)).obj ≅
      DGHomotopyCategory.of k (dgPureObj C₂ (F.obj X) q s) :=
  F.perverseFunctor.mapDGTwistedComplex.mapDGHomotopyCategory.mapIso (dgHullShiftIso C₁ X q s) ≪≫
    eqToIso (congrArg (DGHomotopyCategory.of k) (dgMapPureObj_eq F X q s))

private theorem dgPureHom_map_val {C₁ C₂ : DGCat k} (F : DGCat.DGFunctor C₁ C₂)
    (X Y : C₁.Obj) (q r s j : ℤ)
    (g : DGHom k 0 (dgPureObj C₁ X q s) (dgPureObj C₁ Y r j))
    (hg : g ∈ dgCycles k _ _) :
    let hX := dgMapPureObj_eq F X q s
    let hY := dgMapPureObj_eq F Y r j
    let f₂ : DGHomotopyCategory.of k (dgPureObj C₂ (F.obj X) q s) ⟶
        DGHomotopyCategory.of k (dgPureObj C₂ (F.obj Y) r j) :=
      eqToHom (congrArg (DGHomotopyCategory.of k) hX).symm ≫
        F.perverseFunctor.mapDGTwistedComplex.mapDGHomotopyCategory.map
          (DGHomotopyCategory.homOf k g hg) ≫
        eqToHom (congrArg (DGHomotopyCategory.of k) hY)
    dgPureHomToCohomology C₂ (F.obj X) (F.obj Y) q r s j f₂ =
      (F.map X Y).mapH
        (dgPureHomToCohomology C₁ X Y q r s j (DGHomotopyCategory.homOf k g hg)) := by
  intro hX hY f₂
  let g' : DGHom k 0 (dgPureObj C₂ (F.obj X) q s) (dgPureObj C₂ (F.obj Y) r j) :=
    (dgPureHomEquiv C₂ (F.obj X) (F.obj Y) q r s j 0).symm
      ⟨(F.map X Y).f (dgPureHomEquiv C₁ X Y q r s j 0 g).val,
        (F.map X Y).deg_le _ _ (dgPureHomEquiv C₁ X Y q r s j 0 g).property⟩
  have hg' : g' ∈ dgCycles k (dgPureObj C₂ (F.obj X) q s) (dgPureObj C₂ (F.obj Y) r j) := by
    rw [mem_dgCycles]
    apply (dgPureHomEquiv C₂ (F.obj X) (F.obj Y) q r s j (0 + 1)).injective
    apply Subtype.ext
    rw [dgPureHomEquiv_d C₂ (F.obj X) (F.obj Y) q r s j 0, LinearEquiv.apply_symm_apply, map_zero]
    change ((j - s).negOnePow * r.negOnePow) •
      (C₂.Hom (F.obj X) (F.obj Y)).d ((F.map X Y).f (dgPureHomEquiv C₁ X Y q r s j 0 g).val) = 0
    rw [← (F.map X Y).comm_apply, dgPureHomEquiv_closed C₁ hg, map_zero, smul_zero]
  have hf₂_eq : f₂ = DGHomotopyCategory.homOf k g' hg' := by
    dsimp only [f₂]
    rw [EnrichedFunctor.mapDGHomotopyCategory_map_homOf]
    have hconj : ∀ {E : Type 1} [DGCategory k E] {P₁ P₂ Q₁ Q₂ : E}
        (eP : P₁ = P₂) (eQ : Q₁ = Q₂) (x : DGHom k 0 P₁ Q₁) (hx : x ∈ dgCycles k P₁ Q₁)
        (y : DGHom k 0 P₂ Q₂) (hy : y ∈ dgCycles k P₂ Q₂), HEq x y →
        eqToHom (congrArg (DGHomotopyCategory.of k) eP).symm ≫
            DGHomotopyCategory.homOf k x hx ≫
            eqToHom (congrArg (DGHomotopyCategory.of k) eQ) =
          DGHomotopyCategory.homOf k y hy := by
      intro E _ P₁ P₂ Q₁ Q₂ eP eQ x hx y hy hxy
      subst eP; subst eQ
      cases eq_of_heq hxy
      simp
    refine hconj hX hY _ _ g' hg' ?_
    have htw : ∀ {E : Type 1} [DGCategory k E] {P₁ P₂ Q₁ Q₂ : DGTwistedObject k E}
        (eP : P₁ = P₂) (eQ : Q₁ = Q₂) (x : DGHom k 0 P₁ Q₁) (y : DGHom k 0 P₂ Q₂),
        HEq (DGTwistedObject.dgHomEquiv k P₁ Q₁ 0 x) (DGTwistedObject.dgHomEquiv k P₂ Q₂ 0 y) →
        HEq x y := by
      intro E _ P₁ P₂ Q₁ Q₂ eP eQ x y hxy
      subst eP; subst eQ
      exact heq_of_eq ((DGTwistedObject.dgHomEquiv k P₁ Q₁ 0).injective (eq_of_heq hxy))
    refine htw hX hY _ _ (heq_of_eq ?_)
    apply DGAdditiveClosure.dgHom_ext k
    intro i₁ i₂
    obtain rfl : i₁ = PUnit.unit := rfl
    obtain rfl : i₂ = PUnit.unit := rfl
    apply (DGShiftClosure.dgHomEquiv k _ _ 0).injective
    apply (dgItCompEquiv C₂ ⟨F.obj X, q⟩ ⟨F.obj Y, r⟩ (0 + ((0 + j) - (0 + s)))).injective
    apply Subtype.ext
    erw [EnrichedFunctor.dgHomEquiv_dgMap_mapDGTwistedObject,
      EnrichedFunctor.dgMap_mapDGAdditiveClosure,
      EnrichedFunctor.dgHomEquiv_mapDGAdditiveClosureHom,
      EnrichedFunctor.dgMap_mapDGShiftClosure,
      EnrichedFunctor.dgHomEquiv_mapDGShiftClosureHom]
    change (F.perverseFunctor.dgMap (X := (⟨X, q⟩ : DGCat.InternalTranslate C₁))
        (Y := (⟨Y, r⟩ : DGCat.InternalTranslate C₁))
        (0 + ((0 + j) - (0 + s))) _).val =
      (dgPureHomEquiv C₂ (F.obj X) (F.obj Y) q r s j 0 g').val
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg Subtype.val ((EnrichedFunctor.dgMap_apply _ _).trans rfl)
  rw [hf₂_eq, dgPureHomToCohomology_homOf, dgPureHomToCohomology_homOf, GComplex.Hom.mapH_cls]
  exact (C₂.Hom (F.obj X) (F.obj Y)).cls_congr _ _
    (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _))

private def geoShiftedHullHomToCohomology {C₁ C₂ : DGCat k} (F : DGCat.DGFunctor C₁ C₂)
    (X Y : C₁.Obj) (q r s j : ℤ) :
    (F.perverseFiniteFunctor.obj ((dgHullObj C₁ X q)⟦s⟧) ⟶
      F.perverseFiniteFunctor.obj ((dgHullObj C₁ Y r)⟦j⟧)) →ₗ[k]
      (C₂.Hom (F.obj X) (F.obj Y)).H where
  toFun g := dgPureHomToCohomology C₂ (F.obj X) (F.obj Y) q r s j
    ((dgMapPureObjIso F X q s).inv ≫ g.hom ≫ (dgMapPureObjIso F Y r j).hom)
  map_add' g₁ g₂ := by
    have hcomp : (dgMapPureObjIso F X q s).inv ≫ (g₁ + g₂).hom ≫ (dgMapPureObjIso F Y r j).hom =
        ((dgMapPureObjIso F X q s).inv ≫ g₁.hom ≫ (dgMapPureObjIso F Y r j).hom) +
        ((dgMapPureObjIso F X q s).inv ≫ g₂.hom ≫ (dgMapPureObjIso F Y r j).hom) := by
      change (dgMapPureObjIso F X q s).inv ≫ (g₁.hom + g₂.hom) ≫ (dgMapPureObjIso F Y r j).hom = _
      simp only [Preadditive.add_comp, Preadditive.comp_add]
    rw [hcomp, map_add]
  map_smul' c g := by
    have hcomp : (dgMapPureObjIso F X q s).inv ≫ (c • g).hom ≫ (dgMapPureObjIso F Y r j).hom =
        c • ((dgMapPureObjIso F X q s).inv ≫ g.hom ≫ (dgMapPureObjIso F Y r j).hom) := by
      change (dgMapPureObjIso F X q s).inv ≫ (c • g.hom) ≫ (dgMapPureObjIso F Y r j).hom = _
      simp only [Linear.smul_comp, Linear.comp_smul]
    rw [hcomp, map_smul]
    rfl

private def ordShiftedHullHomToCohomology (D : DGCat k) (X Y : D.Obj) (q r s j : ℤ) :
    ((dgHullObj D X q)⟦s⟧ ⟶ (dgHullObj D Y r)⟦j⟧) →ₗ[k] (D.Hom X Y).H where
  toFun f := dgPureHomToCohomology D X Y q r s j
    ((dgHullShiftIso D X q s).inv ≫ f.hom ≫ (dgHullShiftIso D Y r j).hom)
  map_add' f₁ f₂ := by
    have hcomp : (dgHullShiftIso D X q s).inv ≫ (f₁ + f₂).hom ≫ (dgHullShiftIso D Y r j).hom =
        ((dgHullShiftIso D X q s).inv ≫ f₁.hom ≫ (dgHullShiftIso D Y r j).hom) +
        ((dgHullShiftIso D X q s).inv ≫ f₂.hom ≫ (dgHullShiftIso D Y r j).hom) := by
      change (dgHullShiftIso D X q s).inv ≫ (f₁.hom + f₂.hom) ≫ (dgHullShiftIso D Y r j).hom = _
      simp only [Preadditive.add_comp, Preadditive.comp_add]
    rw [hcomp, map_add]
  map_smul' c f := by
    have hcomp : (dgHullShiftIso D X q s).inv ≫ (c • f).hom ≫ (dgHullShiftIso D Y r j).hom =
        c • ((dgHullShiftIso D X q s).inv ≫ f.hom ≫ (dgHullShiftIso D Y r j).hom) := by
      change (dgHullShiftIso D X q s).inv ≫ (c • f.hom) ≫ (dgHullShiftIso D Y r j).hom = _
      simp only [Linear.smul_comp, Linear.comp_smul]
    rw [hcomp, map_smul]
    rfl

private theorem ordShiftedHullHomToCohomology_mem_Hdeg (D : DGCat k) (X Y : D.Obj) (q r s j : ℤ)
    (f : (dgHullObj D X q)⟦s⟧ ⟶ (dgHullObj D Y r)⟦j⟧) :
    ordShiftedHullHomToCohomology D X Y q r s j f ∈
      (D.Hom X Y).Hdeg ((j - s) - (q - r)) (q - r) :=
  dgPureHomToCohomology_mem_Hdeg D X Y q r s j _

private theorem ordShiftedHullHomToCohomology_injective (D : DGCat k) (X Y : D.Obj) (q r s j : ℤ) :
    Function.Injective (ordShiftedHullHomToCohomology D X Y q r s j) := by
  intro f₁ f₂ h
  have hp := dgPureHomToCohomology_injective D X Y q r s j h
  apply ObjectProperty.hom_ext
  exact (cancel_mono (dgHullShiftIso D Y r j).hom).mp
    ((cancel_epi (dgHullShiftIso D X q s).inv).mp hp)

private theorem ordShiftedHullHomToCohomology_surjective_Hdeg (D : DGCat k) (X Y : D.Obj)
    (q r s j : ℤ) {ξ : (D.Hom X Y).H}
    (hξ : ξ ∈ (D.Hom X Y).Hdeg ((j - s) - (q - r)) (q - r)) :
    ∃ f : (dgHullObj D X q)⟦s⟧ ⟶ (dgHullObj D Y r)⟦j⟧,
      ordShiftedHullHomToCohomology D X Y q r s j f = ξ := by
  obtain ⟨p, hp⟩ := dgPureHomToCohomology_surjective_Hdeg D X Y q r s j hξ
  refine ⟨ObjectProperty.homMk ((dgHullShiftIso D X q s).hom ≫ p ≫ (dgHullShiftIso D Y r j).inv),
    ?_⟩
  change dgPureHomToCohomology D X Y q r s j _ = ξ
  simpa only [ObjectProperty.homMk_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id] using hp

private theorem geoShiftedHullHomToCohomology_mem_Hdeg {C₁ C₂ : DGCat k}
    (F : DGCat.DGFunctor C₁ C₂) (X Y : C₁.Obj) (q r s j : ℤ)
    (g : F.perverseFiniteFunctor.obj ((dgHullObj C₁ X q)⟦s⟧) ⟶
      F.perverseFiniteFunctor.obj ((dgHullObj C₁ Y r)⟦j⟧)) :
    geoShiftedHullHomToCohomology F X Y q r s j g ∈
      (C₂.Hom (F.obj X) (F.obj Y)).Hdeg ((j - s) - (q - r)) (q - r) :=
  dgPureHomToCohomology_mem_Hdeg C₂ (F.obj X) (F.obj Y) q r s j _

private theorem geoShiftedHullHomToCohomology_injective {C₁ C₂ : DGCat k}
    (F : DGCat.DGFunctor C₁ C₂) (X Y : C₁.Obj) (q r s j : ℤ) :
    Function.Injective (geoShiftedHullHomToCohomology F X Y q r s j) := by
  intro g₁ g₂ h
  have hp := dgPureHomToCohomology_injective C₂ (F.obj X) (F.obj Y) q r s j h
  apply ObjectProperty.hom_ext
  exact (cancel_mono (dgMapPureObjIso F Y r j).hom).mp
    ((cancel_epi (dgMapPureObjIso F X q s).inv).mp hp)

private theorem geoShiftedHullHomToCohomology_natural {C₁ C₂ : DGCat k}
    (F : DGCat.DGFunctor C₁ C₂) (X Y : C₁.Obj) (q r s j : ℤ)
    (f : (dgHullObj C₁ X q)⟦s⟧ ⟶ (dgHullObj C₁ Y r)⟦j⟧) :
    geoShiftedHullHomToCohomology F X Y q r s j (F.perverseFiniteFunctor.map f) =
      (F.map X Y).mapH (ordShiftedHullHomToCohomology C₁ X Y q r s j f) := by
  let p := (dgHullShiftIso C₁ X q s).inv ≫ f.hom ≫ (dgHullShiftIso C₁ Y r j).hom
  obtain ⟨g, hg, hgp⟩ := DGHomotopyCategory.exists_homOf_eq k p
  have hmap : (dgMapPureObjIso F X q s).inv ≫ (F.perverseFiniteFunctor.map f).hom ≫
      (dgMapPureObjIso F Y r j).hom =
      eqToHom (congrArg (DGHomotopyCategory.of k) (dgMapPureObj_eq F X q s)).symm ≫
        F.perverseFunctor.mapDGTwistedComplex.mapDGHomotopyCategory.map
          (DGHomotopyCategory.homOf k g hg) ≫
        eqToHom (congrArg (DGHomotopyCategory.of k) (dgMapPureObj_eq F Y r j)) := by
    rw [hgp]
    simp only [dgMapPureObjIso, Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom,
      Functor.mapIso_inv, Functor.mapIso_hom, p, Functor.map_comp, Category.assoc]
    rfl
  change dgPureHomToCohomology C₂ (F.obj X) (F.obj Y) q r s j _ =
    (F.map X Y).mapH (dgPureHomToCohomology C₁ X Y q r s j p)
  rw [hmap, ← hgp]
  exact dgPureHom_map_val F X Y q r s j g hg

private theorem dgPureHomToCohomology_comp_pureCycle_right (D : DGCat k)
    (X Y : D.Obj) (q r s j : ℤ) (z : (D.Hom Y Y).ZeroCycle)
    (p : DGHomotopyCategory.of k (dgPureObj D X q s) ⟶
      DGHomotopyCategory.of k (dgPureObj D Y r j)) :
    dgPureHomToCohomology D X Y q r s j
        (p ≫ DGHomotopyCategory.homOf k (dgPureCycle D Y r j z)
          (dgPureCycle_mem_dgCycles D Y r j z)) =
      (D.comp X Y Y).mapH₂ ((D.Hom Y Y).cls z.val.val z.val.property)
        (dgPureHomToCohomology D X Y q r s j p) := by
  obtain ⟨g, hg, rfl⟩ := DGHomotopyCategory.exists_homOf_eq k p
  rw [DGHomotopyCategory.homOf_comp k g (dgPureCycle D Y r j z) hg
      (dgPureCycle_mem_dgCycles D Y r j z),
    dgPureHomToCohomology_homOf, dgPureHomToCohomology_homOf]
  have hcomp : (dgPureHomEquiv D X Y q r s j 0 (dgCompZero k g (dgPureCycle D Y r j z))).val =
      D.compL X Y Y z.val.val (dgPureHomEquiv D X Y q r s j 0 g).val := by
    change (dgItCompEquiv D ⟨X, q⟩ ⟨Y, r⟩ (0 + ((0 + j) - (0 + s)))
      (DGShiftClosure.dgHomEquiv k _ _ 0
        (DGAdditiveClosure.dgHomEquiv k _ _ 0
          (DGTwistedObject.dgHomEquiv k _ _ 0 (dgCompZero k g (dgPureCycle D Y r j z)))
          PUnit.unit PUnit.unit))).val = _
    rw [dgCompZero_def, DGTwistedObject.dgHomEquiv_dgComp, DGAdditiveClosure.dgHomEquiv_dgComp,
      Fintype.sum_unique, DGShiftClosure.dgHomEquiv_dgComp, map_zsmul_unit]
    have hs1 : (((0 + j) - (0 + j)) * (0 + ((0 + j) - (0 + s)))).negOnePow = 1 := by simp
    rw [hs1, one_smul, dgIt_comp_val]
    have hs2 : ((0 + ((0 + j) - (0 + s))) * (0 + ((0 + j) - (0 + j)))).negOnePow = 1 := by simp
    rw [hs2, one_smul]
    exact congrArg (fun u => D.compL X Y Y u _) (dgPureCycle_val D Y r j z)
  have hcls := (D.comp X Y Y).mapH₂_cls z.val.property (dgPureHomEquiv_closed D hg)
  exact (GComplex.cls_congr _ _ _ hcomp).trans hcls.symm

private theorem dgPureHomToCohomology_comp_pureCycle_left (D : DGCat k)
    (X Y : D.Obj) (q r s j : ℤ) (z : (D.Hom X X).ZeroCycle)
    (p : DGHomotopyCategory.of k (dgPureObj D X q s) ⟶
      DGHomotopyCategory.of k (dgPureObj D Y r j)) :
    dgPureHomToCohomology D X Y q r s j
        (DGHomotopyCategory.homOf k (dgPureCycle D X q s z)
          (dgPureCycle_mem_dgCycles D X q s z) ≫ p) =
      (D.comp X X Y).mapH₂ (dgPureHomToCohomology D X Y q r s j p)
        ((D.Hom X X).cls z.val.val z.val.property) := by
  obtain ⟨g, hg, rfl⟩ := DGHomotopyCategory.exists_homOf_eq k p
  rw [DGHomotopyCategory.homOf_comp k (dgPureCycle D X q s z) g
      (dgPureCycle_mem_dgCycles D X q s z) hg,
    dgPureHomToCohomology_homOf, dgPureHomToCohomology_homOf]
  have hcomp : (dgPureHomEquiv D X Y q r s j 0 (dgCompZero k (dgPureCycle D X q s z) g)).val =
      D.compL X X Y (dgPureHomEquiv D X Y q r s j 0 g).val z.val.val := by
    change (dgItCompEquiv D ⟨X, q⟩ ⟨Y, r⟩ (0 + ((0 + j) - (0 + s)))
      (DGShiftClosure.dgHomEquiv k _ _ 0
        (DGAdditiveClosure.dgHomEquiv k _ _ 0
          (DGTwistedObject.dgHomEquiv k _ _ 0 (dgCompZero k (dgPureCycle D X q s z) g))
          PUnit.unit PUnit.unit))).val = _
    rw [dgCompZero_def, DGTwistedObject.dgHomEquiv_dgComp, DGAdditiveClosure.dgHomEquiv_dgComp,
      Fintype.sum_unique, DGShiftClosure.dgHomEquiv_dgComp, map_zsmul_unit]
    have hs1 : (((0 + j) - (0 + s)) * (0 + ((0 + s) - (0 + s)))).negOnePow = 1 := by simp
    rw [hs1, one_smul, dgIt_comp_val]
    have hs2 : ((0 + ((0 + s) - (0 + s))) * (0 + ((0 + j) - (0 + s)))).negOnePow = 1 := by simp
    rw [hs2, one_smul]
    exact congrArg (D.compL X X Y _) (dgPureCycle_val D X q s z)
  have hcls := (D.comp X X Y).mapH₂_cls (dgPureHomEquiv_closed D hg) z.val.property
  exact (GComplex.cls_congr _ _ _ hcomp).trans hcls.symm

private theorem dgPureHom_hullOfCycle_shift (D : DGCat k) (X : D.Obj) (q s : ℤ)
    (z : (D.Hom X X).ZeroCycle) :
    (dgHullShiftIso D X q s).inv ≫ ((dgHullOfCycle D X q z)⟦s⟧').hom ≫
        (dgHullShiftIso D X q s).hom =
      DGHomotopyCategory.homOf k (dgPureCycle D X q s z) (dgPureCycle_mem_dgCycles D X q s z) := by
  let P := DGTwistedObject.oneSided k (DGCat.InternalTranslate D)
  have heq : ((dgHullObj D X q).obj)⟦s⟧ = DGHomotopyCategory.of k (dgPureObj D X q s) := by
    rw [dgHullObj, DGTwistedObject.shiftFunctor_obj_of]
    exact congrArg (DGHomotopyCategory.of k) (dgShifted_ofObj_eq D X q s)
  have hnat' : ((P.ι.commShiftIso s).app (dgHullObj D X q)).inv ≫
      ((dgHullOfCycle D X q z)⟦s⟧').hom ≫
      ((P.ι.commShiftIso s).app (dgHullObj D X q)).hom ≫ eqToHom heq =
      (dgHullOfCycle D X q z).hom⟦s⟧' ≫ eqToHom heq := by
    have hn := (P.ι.commShiftIso s).hom.naturality (dgHullOfCycle D X q z)
    dsimp only [Functor.comp_map, ObjectProperty.ι_map] at hn
    change (P.ι.commShiftIso s).inv.app (dgHullObj D X q) ≫
      ((dgHullOfCycle D X q z)⟦s⟧').hom ≫
      (P.ι.commShiftIso s).hom.app (dgHullObj D X q) ≫ eqToHom heq = _
    rw [← Category.assoc ((dgHullOfCycle D X q z)⟦s⟧').hom, hn,
      Category.assoc, Iso.inv_hom_id_app_assoc]
  have hpure : (dgHullShiftIso D X q s).inv ≫ ((dgHullOfCycle D X q z)⟦s⟧').hom ≫
      (dgHullShiftIso D X q s).hom =
      eqToHom heq.symm ≫ (dgHullOfCycle D X q z).hom⟦s⟧' ≫ eqToHom heq := by
    simp only [dgHullShiftIso, Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom,
      Category.assoc]
    exact congrArg (eqToHom heq.symm ≫ ·) hnat'
  rw [hpure]
  unfold dgHullOfCycle DGCat.InternalTranslate.homOfZeroCycle
  dsimp only [ObjectProperty.homMk_hom]
  rw [EnrichedFunctor.mapDGHomotopyCategory_map_homOf,
    EnrichedFunctor.mapDGHomotopyCategory_map_homOf,
    EnrichedFunctor.mapDGHomotopyCategory_map_homOf,
    DGTwistedObject.shiftFunctor_map_homOf]
  have hconj : ∀ {E : Type 1} [DGCategory k E] {P₁ P₂ : E} (eP : P₁ = P₂)
      (x : DGHom k 0 P₁ P₁) (hx : x ∈ dgCycles k P₁ P₁)
      (y : DGHom k 0 P₂ P₂) (hy : y ∈ dgCycles k P₂ P₂), HEq x y →
      eqToHom (congrArg (DGHomotopyCategory.of k) eP).symm ≫
          DGHomotopyCategory.homOf k x hx ≫
          eqToHom (congrArg (DGHomotopyCategory.of k) eP) =
        DGHomotopyCategory.homOf k y hy := by
    intro E _ P₁ P₂ eP x hx y hy hxy
    subst eP
    cases eq_of_heq hxy
    simp
  refine hconj (dgShifted_ofObj_eq D X q s) _ _ (dgPureCycle D X q s z)
    (dgPureCycle_mem_dgCycles D X q s z) ?_
  have htw : ∀ {E : Type 1} [DGCategory k E] {P₁ P₂ : DGTwistedObject k E}
      (eP : P₁ = P₂) (x : DGHom k 0 P₁ P₁) (y : DGHom k 0 P₂ P₂),
      HEq (DGTwistedObject.dgHomEquiv k P₁ P₁ 0 x) (DGTwistedObject.dgHomEquiv k P₂ P₂ 0 y) →
      HEq x y := by
    intro E _ P₁ P₂ eP x y hxy
    subst eP
    exact heq_of_eq ((DGTwistedObject.dgHomEquiv k P₁ P₁ 0).injective (eq_of_heq hxy))
  refine htw (dgShifted_ofObj_eq D X q s) _ _ (heq_of_eq ?_)
  apply DGAdditiveClosure.dgHom_ext k
  intro i₁ i₂
  obtain rfl : i₁ = PUnit.unit := rfl
  obtain rfl : i₂ = PUnit.unit := rfl
  apply (DGShiftClosure.dgHomEquiv k _ _ 0).injective
  apply (dgItCompEquiv D ⟨X, q⟩ ⟨X, q⟩ (0 + ((0 + s) - (0 + s)))).injective
  apply Subtype.ext
  erw [DGTwistedObject.dgHomEquiv_dgMap_shiftFunctor, DGTwistedObject.dgMap_embedding,
    DGTwistedObject.dgHomEquiv_embeddingHomEquiv, DGAdditiveClosure.dgMap_embedding,
    DGAdditiveClosure.dgHomEquiv_embeddingHomEquiv, DGShiftClosure.dgMap_ι,
    DGShiftClosure.dgHomEquiv_shiftHomEquiv, DGShiftClosure.dgHomEquiv_ιHomEquiv]
  simp only [← castDeg_def]
  have hcast : ∀ {U V : DGCat.InternalTranslate D} {m n : ℤ} (h : m = n) (x : DGHom k m U V),
      (dgItCompEquiv D U V n (castDeg k h x)).val = (dgItCompEquiv D U V m x).val := by
    intro U V m n h x; subst h; simp [castDeg_self]
  exact ((hcast _ _).trans (hcast _ _)).trans (dgPureCycle_val D X q s z).symm

private theorem geoShiftedHullHomToCohomology_postcomp_zeroCycle {C₁ C₂ : DGCat k}
    (F : DGCat.DGFunctor C₁ C₂) (X Y : C₁.Obj) (q r s j : ℤ) (z : (C₁.Hom Y Y).ZeroCycle)
    (g : F.perverseFiniteFunctor.obj ((dgHullObj C₁ X q)⟦s⟧) ⟶
      F.perverseFiniteFunctor.obj ((dgHullObj C₁ Y r)⟦j⟧)) :
    geoShiftedHullHomToCohomology F X Y q r s j
        (g ≫ F.perverseFiniteFunctor.map ((dgHullOfCycle C₁ Y r z)⟦j⟧')) =
      (C₂.comp (F.obj X) (F.obj Y) (F.obj Y)).mapH₂
        ((F.map Y Y).mapH ((C₁.Hom Y Y).cls z.val.val z.val.property))
        (geoShiftedHullHomToCohomology F X Y q r s j g) := by
  let z₂ : (C₂.Hom (F.obj Y) (F.obj Y)).ZeroCycle := z.map (F.map Y Y)
  have hmapZ : (dgMapPureObjIso F Y r j).inv ≫
      (F.perverseFiniteFunctor.map ((dgHullOfCycle C₁ Y r z)⟦j⟧')).hom ≫
      (dgMapPureObjIso F Y r j).hom =
      DGHomotopyCategory.homOf k (dgPureCycle C₂ (F.obj Y) r j z₂)
        (dgPureCycle_mem_dgCycles C₂ (F.obj Y) r j z₂) := by
    apply dgPureHomToCohomology_injective C₂ (F.obj Y) (F.obj Y) r r j j
    have h1 : dgPureHomToCohomology C₂ (F.obj Y) (F.obj Y) r r j j
        ((dgMapPureObjIso F Y r j).inv ≫
          (F.perverseFiniteFunctor.map ((dgHullOfCycle C₁ Y r z)⟦j⟧')).hom ≫
          (dgMapPureObjIso F Y r j).hom) =
        (F.map Y Y).mapH (ordShiftedHullHomToCohomology C₁ Y Y r r j j
          ((dgHullOfCycle C₁ Y r z)⟦j⟧')) :=
      geoShiftedHullHomToCohomology_natural F Y Y r r j j ((dgHullOfCycle C₁ Y r z)⟦j⟧')
    rw [h1, dgPureHomToCohomology_homOf]
    change (F.map Y Y).mapH (dgPureHomToCohomology C₁ Y Y r r j j _) = _
    rw [dgPureHom_hullOfCycle_shift C₁ Y r j z, dgPureHomToCohomology_homOf, GComplex.Hom.mapH_cls]
    exact (C₂.Hom (F.obj Y) (F.obj Y)).cls_congr _ _
      (by rw [dgPureCycle_val, dgPureCycle_val]; rfl)
  change dgPureHomToCohomology C₂ (F.obj X) (F.obj Y) q r s j
      ((dgMapPureObjIso F X q s).inv ≫
        (g.hom ≫ (F.perverseFiniteFunctor.map ((dgHullOfCycle C₁ Y r z)⟦j⟧')).hom) ≫
        (dgMapPureObjIso F Y r j).hom) = _
  have hsplit : (dgMapPureObjIso F X q s).inv ≫
      (g.hom ≫ (F.perverseFiniteFunctor.map ((dgHullOfCycle C₁ Y r z)⟦j⟧')).hom) ≫
      (dgMapPureObjIso F Y r j).hom =
      ((dgMapPureObjIso F X q s).inv ≫ g.hom ≫ (dgMapPureObjIso F Y r j).hom) ≫
        ((dgMapPureObjIso F Y r j).inv ≫
          (F.perverseFiniteFunctor.map ((dgHullOfCycle C₁ Y r z)⟦j⟧')).hom ≫
          (dgMapPureObjIso F Y r j).hom) := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [hsplit, hmapZ]
  refine (dgPureHomToCohomology_comp_pureCycle_right C₂ (F.obj X) (F.obj Y) q r s j z₂ _).trans ?_
  rw [GComplex.Hom.mapH_cls]
  rfl

private theorem geoShiftedHullHomToCohomology_precomp_zeroCycle {C₁ C₂ : DGCat k}
    (F : DGCat.DGFunctor C₁ C₂) (X Y : C₁.Obj) (q r s j : ℤ) (z : (C₁.Hom X X).ZeroCycle)
    (g : F.perverseFiniteFunctor.obj ((dgHullObj C₁ X q)⟦s⟧) ⟶
      F.perverseFiniteFunctor.obj ((dgHullObj C₁ Y r)⟦j⟧)) :
    geoShiftedHullHomToCohomology F X Y q r s j
        (F.perverseFiniteFunctor.map ((dgHullOfCycle C₁ X q z)⟦s⟧') ≫ g) =
      (C₂.comp (F.obj X) (F.obj X) (F.obj Y)).mapH₂
        (geoShiftedHullHomToCohomology F X Y q r s j g)
        ((F.map X X).mapH ((C₁.Hom X X).cls z.val.val z.val.property)) := by
  let z₂ : (C₂.Hom (F.obj X) (F.obj X)).ZeroCycle := z.map (F.map X X)
  have hmapZ : (dgMapPureObjIso F X q s).inv ≫
      (F.perverseFiniteFunctor.map ((dgHullOfCycle C₁ X q z)⟦s⟧')).hom ≫
      (dgMapPureObjIso F X q s).hom =
      DGHomotopyCategory.homOf k (dgPureCycle C₂ (F.obj X) q s z₂)
        (dgPureCycle_mem_dgCycles C₂ (F.obj X) q s z₂) := by
    apply dgPureHomToCohomology_injective C₂ (F.obj X) (F.obj X) q q s s
    have h1 : dgPureHomToCohomology C₂ (F.obj X) (F.obj X) q q s s
        ((dgMapPureObjIso F X q s).inv ≫
          (F.perverseFiniteFunctor.map ((dgHullOfCycle C₁ X q z)⟦s⟧')).hom ≫
          (dgMapPureObjIso F X q s).hom) =
        (F.map X X).mapH (ordShiftedHullHomToCohomology C₁ X X q q s s
          ((dgHullOfCycle C₁ X q z)⟦s⟧')) :=
      geoShiftedHullHomToCohomology_natural F X X q q s s ((dgHullOfCycle C₁ X q z)⟦s⟧')
    rw [h1, dgPureHomToCohomology_homOf]
    change (F.map X X).mapH (dgPureHomToCohomology C₁ X X q q s s _) = _
    rw [dgPureHom_hullOfCycle_shift C₁ X q s z, dgPureHomToCohomology_homOf, GComplex.Hom.mapH_cls]
    exact (C₂.Hom (F.obj X) (F.obj X)).cls_congr _ _
      (by rw [dgPureCycle_val, dgPureCycle_val]; rfl)
  change dgPureHomToCohomology C₂ (F.obj X) (F.obj Y) q r s j
      ((dgMapPureObjIso F X q s).inv ≫
        ((F.perverseFiniteFunctor.map ((dgHullOfCycle C₁ X q z)⟦s⟧')).hom ≫ g.hom) ≫
        (dgMapPureObjIso F Y r j).hom) = _
  have hsplit : (dgMapPureObjIso F X q s).inv ≫
      ((F.perverseFiniteFunctor.map ((dgHullOfCycle C₁ X q z)⟦s⟧')).hom ≫ g.hom) ≫
      (dgMapPureObjIso F Y r j).hom =
      ((dgMapPureObjIso F X q s).inv ≫
          (F.perverseFiniteFunctor.map ((dgHullOfCycle C₁ X q z)⟦s⟧')).hom ≫
          (dgMapPureObjIso F X q s).hom) ≫
        ((dgMapPureObjIso F X q s).inv ≫ g.hom ≫ (dgMapPureObjIso F Y r j).hom) := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [hsplit, hmapZ]
  refine (dgPureHomToCohomology_comp_pureCycle_left C₂ (F.obj X) (F.obj Y) q r s j z₂ _).trans ?_
  rw [GComplex.Hom.mapH_cls]
  rfl

private theorem ordShiftedHullHomToCohomology_postcomp_zeroCycle (D : DGCat k)
    (X Y : D.Obj) (q r s j : ℤ) (z : (D.Hom Y Y).ZeroCycle)
    (f : (dgHullObj D X q)⟦s⟧ ⟶ (dgHullObj D Y r)⟦j⟧) :
    ordShiftedHullHomToCohomology D X Y q r s j (f ≫ (dgHullOfCycle D Y r z)⟦j⟧') =
      (D.comp X Y Y).mapH₂ ((D.Hom Y Y).cls z.val.val z.val.property)
        (ordShiftedHullHomToCohomology D X Y q r s j f) := by
  change dgPureHomToCohomology D X Y q r s j
      ((dgHullShiftIso D X q s).inv ≫ (f.hom ≫ ((dgHullOfCycle D Y r z)⟦j⟧').hom) ≫
        (dgHullShiftIso D Y r j).hom) = _
  have hsplit : (dgHullShiftIso D X q s).inv ≫ (f.hom ≫ ((dgHullOfCycle D Y r z)⟦j⟧').hom) ≫
      (dgHullShiftIso D Y r j).hom =
      ((dgHullShiftIso D X q s).inv ≫ f.hom ≫ (dgHullShiftIso D Y r j).hom) ≫
        ((dgHullShiftIso D Y r j).inv ≫ ((dgHullOfCycle D Y r z)⟦j⟧').hom ≫
          (dgHullShiftIso D Y r j).hom) := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [hsplit, dgPureHom_hullOfCycle_shift D Y r j z]
  exact dgPureHomToCohomology_comp_pureCycle_right D X Y q r s j z _

private theorem ordShiftedHullHomToCohomology_precomp_zeroCycle (D : DGCat k)
    (X Y : D.Obj) (q r s j : ℤ) (z : (D.Hom X X).ZeroCycle)
    (f : (dgHullObj D X q)⟦s⟧ ⟶ (dgHullObj D Y r)⟦j⟧) :
    ordShiftedHullHomToCohomology D X Y q r s j ((dgHullOfCycle D X q z)⟦s⟧' ≫ f) =
      (D.comp X X Y).mapH₂ (ordShiftedHullHomToCohomology D X Y q r s j f)
        ((D.Hom X X).cls z.val.val z.val.property) := by
  change dgPureHomToCohomology D X Y q r s j
      ((dgHullShiftIso D X q s).inv ≫ (((dgHullOfCycle D X q z)⟦s⟧').hom ≫ f.hom) ≫
        (dgHullShiftIso D Y r j).hom) = _
  have hsplit : (dgHullShiftIso D X q s).inv ≫ (((dgHullOfCycle D X q z)⟦s⟧').hom ≫ f.hom) ≫
      (dgHullShiftIso D Y r j).hom =
      ((dgHullShiftIso D X q s).inv ≫ ((dgHullOfCycle D X q z)⟦s⟧').hom ≫
          (dgHullShiftIso D X q s).hom) ≫
        ((dgHullShiftIso D X q s).inv ≫ f.hom ≫ (dgHullShiftIso D Y r j).hom) := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [hsplit, dgPureHom_hullOfCycle_shift D X q s z]
  exact dgPureHomToCohomology_comp_pureCycle_left D X Y q r s j z _

end DGHullCohomology

namespace DetectionPageSewing

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
  (C : DetectionPageSewing S loops lifts)

local notation "Tests" => SweepAlgebra.oneColorDenominators loops.atPin

/-! ### Weight-zero polynomial subring and endomorphism ring action -/

/-- The commutative subring of weight-zero homogeneous polynomials in
`MvPolynomial (loops.Words × ℤ) ℚ` (F 3124–3153). -/
def weightZeroSubring (loops : BasedPageLoops pin) :
    Subring (MvPolynomial (loops.Words × ℤ) ℚ) where
  carrier := {p | p.IsWeightedHomogeneous Prod.snd 0}
  zero_mem' := MvPolynomial.isWeightedHomogeneous_zero _ _ _
  one_mem' := MvPolynomial.isWeightedHomogeneous_one _ _
  add_mem' := fun ha hb => ha.add hb
  neg_mem' := fun {a} ha =>
    show (-a).IsWeightedHomogeneous Prod.snd 0 from by
      have hneg : -a = MvPolynomial.C (-1 : ℚ) * a := by simp
      rw [hneg]
      simpa only [zero_add] using (MvPolynomial.isWeightedHomogeneous_C Prod.snd (-1 : ℚ)).mul ha
  mul_mem' := fun {a b} ha hb =>
    show (a * b).IsWeightedHomogeneous Prod.snd 0 from by
      simpa only [add_zero] using ha.mul hb

/-- The multiplicative submonoid of admitted one-color denominators viewed
inside `weightZeroSubring loops` (F 3124–3153). -/
def weightZeroTests (loops : BasedPageLoops pin) : Submonoid (weightZeroSubring loops) where
  carrier := {p | p.val ∈ SweepAlgebra.oneColorDenominators loops.atPin}
  one_mem' := (SweepAlgebra.oneColorDenominators loops.atPin).one_mem
  mul_mem' := fun ha hb => (SweepAlgebra.oneColorDenominators loops.atPin).mul_mem ha hb

/-- Multiplicative equivalence between `weightZeroTests loops` and
`SweepAlgebra.oneColorDenominators loops.atPin`. -/
def weightZeroTestsEquiv (loops : BasedPageLoops pin) :
    weightZeroTests loops ≃* SweepAlgebra.oneColorDenominators loops.atPin where
  toFun d := ⟨d.val.val, d.property⟩
  invFun d := ⟨⟨d.val, d.property.1⟩, d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

omit [CharZero k] in
private theorem transfer_Hdeg {A B : GComplex k} (e : A = B) {x : A.H} {y : B.H}
    (h : HEq x y) {m n : ℤ} (hx : x ∈ A.Hdeg m n) : y ∈ B.Hdeg m n :=
  match e, h with | rfl, .rfl => hx

omit [CharZero k] in
private theorem hproj_of_mem_Hdeg (A : GComplex k) {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    A.HProj (h, q) ξ = ξ := by
  obtain ⟨x, hx, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [GComplex.HProj_cls]
  exact A.cls_congr _ _ (A.proj_of_mem (h, q) hdeg)

private theorem hullOfCycle_eq_dg (b : S.Tuple) (r : ℤ)
    (u : (C.ordinary.Hom (C.tuple b) (C.tuple b)).ZeroCycle) :
    C.hullOfCycle b r u = dgHullOfCycle C.ordinary (C.tuple b) r u :=
  rfl

private theorem weightZeroClass_degree (b : S.Tuple) (p : weightZeroSubring loops) :
    let t := C.tuple b
    let E := C.ordinary.Hom t t
    (C.targetFractions b b).ordinaryAction p.val
        (E.cls (C.ordinary.id t) (C.ordinary.id_closed t)) ∈ E.Hdeg 0 0 := by
  let t := C.tuple b
  let E := C.ordinary.Hom t t
  let grading (m : ℤ) := E.Hdeg (-2 * m) (2 * m)
  let F := (C.targetFractions b b).ordinaryAction
  have hX (w : loops.Words × ℤ) (j : ℤ) (x : E.H) (hx : x ∈ grading j) :
      F (MvPolynomial.X w) x ∈ grading (w.2 + j) := by
    have hdeg : C.ordinaryCoeff b w ∈ E.Hdeg (-2 * w.2) (2 * w.2) :=
      transfer_Hdeg (congrArg (fun u => C.ordinary.Hom u u) (C.placedObject b w.1.1))
        (C.ordinaryCoeff_eq b w.1 w.2).symm
        (((C.place b w.1.1).map _ _).mapH_mem_Hdeg ((C.reading b w.1).coeff_deg w.2))
    simpa only [F, C.target_X, grading, mul_add] using
      (C.ordinary.comp t t t).mapH₂_mem_Hdeg hdeg hx
  have hmul : ∀ {f g : MvPolynomial (loops.Words × ℤ) ℚ} {a₁ a₂ : ℤ},
      (∀ j x, x ∈ grading j → F f x ∈ grading (a₁ + j)) →
      (∀ j x, x ∈ grading j → F g x ∈ grading (a₂ + j)) →
      ∀ j x, x ∈ grading j → F (f * g) x ∈ grading (a₁ + a₂ + j) := by
    intro f g a₁ a₂ hf hg j x hx
    rw [map_mul, mul_apply_eq_comp, add_assoc]
    exact hf (a₂ + j) _ (hg j x hx)
  have hzero : ∀ j x, x ∈ grading j →
      F (MvPolynomial.monomial (0 : (loops.Words × ℤ) →₀ ℕ) 1) x ∈
        grading (Finsupp.weight Prod.snd (0 : (loops.Words × ℤ) →₀ ℕ) + j) := by
    intro j x hx
    simpa only [map_zero, zero_add, MvPolynomial.monomial_zero', map_one,
      one_apply_eq_self] using hx
  have hadd : ∀ (d₁ d₂ : (loops.Words × ℤ) →₀ ℕ),
      (∀ j x, x ∈ grading j →
        F (MvPolynomial.monomial d₁ 1) x ∈ grading (Finsupp.weight Prod.snd d₁ + j)) →
      (∀ j x, x ∈ grading j →
        F (MvPolynomial.monomial d₂ 1) x ∈ grading (Finsupp.weight Prod.snd d₂ + j)) →
      ∀ j x, x ∈ grading j →
        F (MvPolynomial.monomial (d₁ + d₂) 1) x ∈
          grading (Finsupp.weight Prod.snd (d₁ + d₂) + j) := by
    intro d₁ d₂ h₁ h₂ j x hx
    have hmon : MvPolynomial.monomial (d₁ + d₂) (1 : ℚ) =
        MvPolynomial.monomial d₁ 1 * MvPolynomial.monomial d₂ 1 := by
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon, map_add]
    exact hmul h₁ h₂ j x hx
  have hsingle (w : loops.Words × ℤ) : ∀ j x, x ∈ grading j →
      F (MvPolynomial.monomial (Finsupp.single w 1) 1) x ∈
        grading (Finsupp.weight Prod.snd (Finsupp.single w 1) + j) := by
    intro j x hx
    simpa only [Finsupp.weight_single, one_smul, MvPolynomial.X] using hX w j x hx
  have hmono : ∀ (d : (loops.Words × ℤ) →₀ ℕ) (j : ℤ) (x : E.H),
      x ∈ grading j →
        F (MvPolynomial.monomial d 1) x ∈ grading (Finsupp.weight Prod.snd d + j) :=
    fun d => Finsupp.induction_linear d hzero hadd fun w m =>
      Nat.recOn m (by simpa only [Nat.zero_eq, Finsupp.single_zero] using hzero) fun n hn => by
        simpa only [Nat.succ_eq_add_one, Finsupp.single_add] using hadd _ _ hn (hsingle w)
  have hconst (r : ℚ) : F (MvPolynomial.C r) = algebraMap k _ (algebraMap ℚ k r) :=
    DFunLike.congr_fun (RingHom.ext_rat (F.comp MvPolynomial.C)
      ((algebraMap k (Module.End k E.H)).comp (algebraMap ℚ k))) r
  have hhom : ∀ (j : ℤ) (x : E.H), x ∈ grading j → F p.val x ∈ grading (0 + j) :=
    p.property.induction_on (motive := fun q _ => ∀ j x, x ∈ grading j → F q x ∈ grading (0 + j))
      (fun j _ _ => by simp)
      (fun _ _ _ _ h₁ h₂ j x hx => by
        simpa only [map_add, LinearMap.add_apply] using (grading _).add_mem (h₁ j x hx) (h₂ j x hx))
      (fun d r hd j x hx => by
        have hcr : MvPolynomial.monomial d r = MvPolynomial.C r * MvPolynomial.monomial d 1 := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [hcr, map_mul, mul_apply_eq_comp, hconst, Module.algebraMap_end_apply, ← hd]
        exact (grading _).smul_mem (algebraMap ℚ k r) (hmono d j x hx))
  have hid := E.cls_mem_Hdeg (C.ordinary.id_closed t) (C.ordinary.id_deg t)
  simpa only [grading, mul_zero, add_zero] using hhom 0 _ (by simpa [grading] using hid)

private def weightZeroCycle (b : S.Tuple) (p : weightZeroSubring loops) :
    (C.ordinary.Hom (C.tuple b) (C.tuple b)).ZeroCycle :=
  let h := (C.ordinary.Hom _ _).exists_cls_of_mem_Hdeg (C.weightZeroClass_degree b p)
  ⟨⟨h.choose, h.choose_spec.choose⟩, h.choose_spec.choose_spec.1⟩

private theorem weightZeroCycle_class (b : S.Tuple) (p : weightZeroSubring loops) :
    let t := C.tuple b
    let E := C.ordinary.Hom t t
    let z := C.weightZeroCycle b p
    E.cls z.val.val z.val.property =
      (C.targetFractions b b).ordinaryAction p.val
        (E.cls (C.ordinary.id t) (C.ordinary.id_closed t)) :=
  ((C.ordinary.Hom _ _).exists_cls_of_mem_Hdeg (C.weightZeroClass_degree b p)).choose_spec.2.2

private theorem ordinaryAction_const' {V : Type} [AddCommGroup V] [Module k V]
    (F : MvPolynomial (loops.Words × ℤ) ℚ →+* Module.End k V) (r : ℚ) :
    F (MvPolynomial.C r) = algebraMap k _ (algebraMap ℚ k r) :=
  DFunLike.congr_fun (RingHom.ext_rat (F.comp MvPolynomial.C)
    ((algebraMap k (Module.End k V)).comp (algebraMap ℚ k))) r

private theorem targetAction_eq_postComp' (a b : S.Tuple) (p : MvPolynomial (loops.Words × ℤ) ℚ) :
    let idB := (C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
      (C.ordinary.id (C.tuple b)) (C.ordinary.id_closed (C.tuple b))
    ∀ y : (C.ordinary.Hom (C.tuple a) (C.tuple b)).H,
      (C.ordinary.comp (C.tuple a) (C.tuple b) (C.tuple b)).mapH₂
          ((C.targetFractions b b).ordinaryAction p idB) y =
        (C.targetFractions a b).ordinaryAction p y := by
  let idB := (C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
    (C.ordinary.id (C.tuple b)) (C.ordinary.id_closed (C.tuple b))
  have hcomp (x y) : (C.ordinary.comp (C.tuple a) (C.tuple b) (C.tuple b)).mapH₂ x y =
      C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple b) (C.tuple b) x y :=
    ((C.ordinary.comp (C.tuple a) (C.tuple b) (C.tuple b)).cohomologyTensor_tmul x y).symm
  have hcompBB (x y) : (C.ordinary.comp (C.tuple b) (C.tuple b) (C.tuple b)).mapH₂ x y =
      C.ordinary.cohomologyCategory.compL (C.tuple b) (C.tuple b) (C.tuple b) x y :=
    ((C.ordinary.comp (C.tuple b) (C.tuple b) (C.tuple b)).cohomologyTensor_tmul x y).symm
  refine MvPolynomial.induction_on p
    (motive := fun f => ∀ y : (C.ordinary.Hom (C.tuple a) (C.tuple b)).H,
      (C.ordinary.comp (C.tuple a) (C.tuple b) (C.tuple b)).mapH₂
          ((C.targetFractions b b).ordinaryAction f idB) y =
        (C.targetFractions a b).ordinaryAction f y)
    (fun r y => by
      rw [ordinaryAction_const', ordinaryAction_const', Module.algebraMap_end_apply,
        Module.algebraMap_end_apply, hcomp,
        (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple b) (C.tuple b)).map_smul₂,
        C.ordinary.cohomologyCategory.id_compL (C.tuple a) (C.tuple b) y])
    (fun f g hf hg y => by
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hcomp,
        (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple b) (C.tuple b)).map_add₂,
        ← hcomp, ← hcomp, hf, hg])
    (fun f w hf y => calc
      (C.ordinary.comp (C.tuple a) (C.tuple b) (C.tuple b)).mapH₂
          ((C.targetFractions b b).ordinaryAction (f * X w) idB) y
          = C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple b) (C.tuple b)
              (C.ordinary.cohomologyCategory.compL (C.tuple b) (C.tuple b) (C.tuple b)
                (C.ordinaryCoeff b w) ((C.targetFractions b b).ordinaryAction f idB)) y := by
            rw [mul_comm f (X w), map_mul, mul_apply_eq_comp, C.target_X, hcomp, hcompBB]
      _ = C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple b) (C.tuple b)
            (C.ordinaryCoeff b w)
            (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple b) (C.tuple b)
              ((C.targetFractions b b).ordinaryAction f idB) y) :=
            C.ordinary.cohomologyCategory.compL_assoc (C.tuple a) (C.tuple b) (C.tuple b)
              (C.tuple b) y ((C.targetFractions b b).ordinaryAction f idB) (C.ordinaryCoeff b w)
      _ = (C.targetFractions a b).ordinaryAction (X w)
            ((C.targetFractions a b).ordinaryAction f y) := by
            rw [← hcomp ((C.targetFractions b b).ordinaryAction f idB) y, hf y, C.target_X, hcomp]
      _ = (C.targetFractions a b).ordinaryAction (f * X w) y := by
            rw [mul_comm f (X w), map_mul, mul_apply_eq_comp])

private theorem hullOfCycle_ext (b : S.Tuple) (r : ℤ)
    {u v : (C.ordinary.Hom (C.tuple b) (C.tuple b)).ZeroCycle}
    (h : (C.ordinary.Hom (C.tuple b) (C.tuple b)).cls u.val.val u.val.property =
      (C.ordinary.Hom (C.tuple b) (C.tuple b)).cls v.val.val v.val.property) :
    C.hullOfCycle b r u = C.hullOfCycle b r v := by
  have heq : (C.hullOfCycle b r u)⟦(0 : ℤ)⟧' = (C.hullOfCycle b r v)⟦(0 : ℤ)⟧' := by
    apply ordShiftedHullHomToCohomology_injective C.ordinary (C.tuple b) (C.tuple b) r r 0 0
    rw [C.hullOfCycle_eq_dg, C.hullOfCycle_eq_dg]
    change dgPureHomToCohomology C.ordinary (C.tuple b) (C.tuple b) r r 0 0 _ =
      dgPureHomToCohomology C.ordinary (C.tuple b) (C.tuple b) r r 0 0 _
    rw [dgPureHom_hullOfCycle_shift C.ordinary (C.tuple b) r 0 u,
      dgPureHom_hullOfCycle_shift C.ordinary (C.tuple b) r 0 v,
      dgPureHomToCohomology_homOf, dgPureHomToCohomology_homOf]
    exact ((C.ordinary.Hom _ _).cls_congr _ _ (dgPureCycle_val C.ordinary (C.tuple b) r 0 u)).trans
      (h.trans ((C.ordinary.Hom _ _).cls_congr _ _
        (dgPureCycle_val C.ordinary (C.tuple b) r 0 v)).symm)
  exact (shiftEquiv C.tupleHull 0).functor.map_injective heq

/-- Ring homomorphism sending each weight-zero polynomial in
`weightZeroSubring loops` to its evaluated degree-zero endomorphism on
`C.hullTuple b r` (F 3124–3153). -/
def weightZeroArrow (b : S.Tuple) (r : ℤ) :
    weightZeroSubring loops →+* End (C.hullTuple b r) where
  toFun p := End.of (C.hullOfCycle b r (C.weightZeroCycle b p))
  map_one' := by
    apply End.ext
    have h0 : (C.hullOfCycle b r (C.weightZeroCycle b 1))⟦(0 : ℤ)⟧' =
        (𝟙 (C.hullTuple b r))⟦(0 : ℤ)⟧' := by
      apply ordShiftedHullHomToCohomology_injective C.ordinary (C.tuple b) (C.tuple b) r r 0 0
      have hid := C.ordinary.id_deg (C.tuple b)
      let z1 : (C.ordinary.Hom (C.tuple b) (C.tuple b)).ZeroCycle :=
        ⟨⟨C.ordinary.id (C.tuple b), C.ordinary.id_closed (C.tuple b)⟩, hid⟩
      have h1 : C.hullOfCycle b r z1 = 𝟙 (C.hullTuple b r) := by
        apply ObjectProperty.hom_ext
        change ((DGTwistedObject.embedding k).mapDGHomotopyCategory.map
          ((DGAdditiveClosure.embedding k).mapDGHomotopyCategory.map
            ((DGShiftClosure.ι k).mapDGHomotopyCategory.map
              (DGCat.InternalTranslate.homOfZeroCycle _ _ _ r)))) = 𝟙 _
        rw [DGCat.InternalTranslate.homOfZeroCycle_id, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      rw [← h1, C.hullOfCycle_eq_dg, C.hullOfCycle_eq_dg]
      change dgPureHomToCohomology C.ordinary (C.tuple b) (C.tuple b) r r 0 0 _ =
        dgPureHomToCohomology C.ordinary (C.tuple b) (C.tuple b) r r 0 0 _
      rw [dgPureHom_hullOfCycle_shift C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b 1),
        dgPureHom_hullOfCycle_shift C.ordinary (C.tuple b) r 0 z1,
        dgPureHomToCohomology_homOf, dgPureHomToCohomology_homOf]
      refine ((C.ordinary.Hom _ _).cls_congr _ (C.weightZeroCycle b 1).val.property
        (dgPureCycle_val C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b 1))).trans ?_
      rw [C.weightZeroCycle_class b 1]
      change (C.targetFractions b b).ordinaryAction 1 _ = _
      rw [map_one, one_apply_eq_self]
      exact ((C.ordinary.Hom _ _).cls_congr _ z1.val.property
        (dgPureCycle_val C.ordinary (C.tuple b) r 0 z1)).symm
    exact (shiftEquiv C.tupleHull 0).functor.map_injective h0
  map_mul' p q := by
    apply End.ext
    have h0 : (C.hullOfCycle b r (C.weightZeroCycle b (p * q)))⟦(0 : ℤ)⟧' =
        (C.hullOfCycle b r (C.weightZeroCycle b q) ≫
          C.hullOfCycle b r (C.weightZeroCycle b p))⟦(0 : ℤ)⟧' := by
      apply ordShiftedHullHomToCohomology_injective C.ordinary (C.tuple b) (C.tuple b) r r 0 0
      rw [Functor.map_comp, C.hullOfCycle_eq_dg, C.hullOfCycle_eq_dg, C.hullOfCycle_eq_dg,
        ordShiftedHullHomToCohomology_postcomp_zeroCycle C.ordinary (C.tuple b) (C.tuple b)
          r r 0 0 (C.weightZeroCycle b p)]
      change dgPureHomToCohomology C.ordinary (C.tuple b) (C.tuple b) r r 0 0 _ =
        (C.ordinary.comp _ _ _).mapH₂ _
          (dgPureHomToCohomology C.ordinary (C.tuple b) (C.tuple b) r r 0 0 _)
      rw [dgPureHom_hullOfCycle_shift C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b (p * q)),
        dgPureHom_hullOfCycle_shift C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b q),
        dgPureHomToCohomology_homOf, dgPureHomToCohomology_homOf]
      have hL : (C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
          (dgPureHomEquiv C.ordinary (C.tuple b) (C.tuple b) r r 0 0 0
            (dgPureCycle C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b (p * q)))).val
          (dgPureHomEquiv_closed C.ordinary
            (dgPureCycle_mem_dgCycles C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b (p * q)))) =
          (C.targetFractions b b).ordinaryAction (p.val * q.val)
            ((C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
              (C.ordinary.id (C.tuple b)) (C.ordinary.id_closed (C.tuple b))) :=
        ((C.ordinary.Hom _ _).cls_congr _ (C.weightZeroCycle b (p * q)).val.property
          (dgPureCycle_val C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b (p * q)))).trans
          (C.weightZeroCycle_class b (p * q))
      have hR : (C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
          (dgPureHomEquiv C.ordinary (C.tuple b) (C.tuple b) r r 0 0 0
            (dgPureCycle C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b q))).val
          (dgPureHomEquiv_closed C.ordinary
            (dgPureCycle_mem_dgCycles C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b q))) =
          (C.targetFractions b b).ordinaryAction q.val
            ((C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
              (C.ordinary.id (C.tuple b)) (C.ordinary.id_closed (C.tuple b))) :=
        ((C.ordinary.Hom _ _).cls_congr _ (C.weightZeroCycle b q).val.property
          (dgPureCycle_val C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b q))).trans
          (C.weightZeroCycle_class b q)
      rw [hL, hR, C.weightZeroCycle_class b p, C.targetAction_eq_postComp' b b p.val,
        map_mul, mul_apply_eq_comp]
    exact (shiftEquiv C.tupleHull 0).functor.map_injective h0
  map_zero' := by
    apply End.ext
    have h0 : (C.hullOfCycle b r (C.weightZeroCycle b 0))⟦(0 : ℤ)⟧' =
        (0 : C.hullTuple b r ⟶ C.hullTuple b r)⟦(0 : ℤ)⟧' := by
      apply ordShiftedHullHomToCohomology_injective C.ordinary (C.tuple b) (C.tuple b) r r 0 0
      rw [Functor.map_zero, map_zero, C.hullOfCycle_eq_dg]
      change dgPureHomToCohomology C.ordinary (C.tuple b) (C.tuple b) r r 0 0 _ = 0
      rw [dgPureHom_hullOfCycle_shift C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b 0),
        dgPureHomToCohomology_homOf]
      refine ((C.ordinary.Hom _ _).cls_congr _ (C.weightZeroCycle b 0).val.property
        (dgPureCycle_val C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b 0))).trans ?_
      rw [C.weightZeroCycle_class b 0]
      change (C.targetFractions b b).ordinaryAction 0 _ = 0
      simp only [map_zero, LinearMap.zero_apply]
    exact (shiftEquiv C.tupleHull 0).functor.map_injective h0
  map_add' p q := by
    apply End.ext
    have h0 : (C.hullOfCycle b r (C.weightZeroCycle b (p + q)))⟦(0 : ℤ)⟧' =
        (C.hullOfCycle b r (C.weightZeroCycle b p) +
          C.hullOfCycle b r (C.weightZeroCycle b q))⟦(0 : ℤ)⟧' := by
      apply ordShiftedHullHomToCohomology_injective C.ordinary (C.tuple b) (C.tuple b) r r 0 0
      rw [Functor.map_add, map_add, C.hullOfCycle_eq_dg, C.hullOfCycle_eq_dg, C.hullOfCycle_eq_dg]
      change dgPureHomToCohomology C.ordinary (C.tuple b) (C.tuple b) r r 0 0 _ =
        dgPureHomToCohomology C.ordinary (C.tuple b) (C.tuple b) r r 0 0 _ +
        dgPureHomToCohomology C.ordinary (C.tuple b) (C.tuple b) r r 0 0 _
      rw [dgPureHom_hullOfCycle_shift C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b (p + q)),
        dgPureHom_hullOfCycle_shift C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b p),
        dgPureHom_hullOfCycle_shift C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b q),
        dgPureHomToCohomology_homOf, dgPureHomToCohomology_homOf, dgPureHomToCohomology_homOf]
      have hpq : (C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
          (dgPureHomEquiv C.ordinary (C.tuple b) (C.tuple b) r r 0 0 0
            (dgPureCycle C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b (p + q)))).val
          (dgPureHomEquiv_closed C.ordinary
            (dgPureCycle_mem_dgCycles C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b (p + q)))) =
          (C.targetFractions b b).ordinaryAction (p.val + q.val)
            ((C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
              (C.ordinary.id (C.tuple b)) (C.ordinary.id_closed (C.tuple b))) :=
        ((C.ordinary.Hom _ _).cls_congr _ (C.weightZeroCycle b (p + q)).val.property
          (dgPureCycle_val C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b (p + q)))).trans
          (C.weightZeroCycle_class b (p + q))
      have hp : (C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
          (dgPureHomEquiv C.ordinary (C.tuple b) (C.tuple b) r r 0 0 0
            (dgPureCycle C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b p))).val
          (dgPureHomEquiv_closed C.ordinary
            (dgPureCycle_mem_dgCycles C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b p))) =
          (C.targetFractions b b).ordinaryAction p.val
            ((C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
              (C.ordinary.id (C.tuple b)) (C.ordinary.id_closed (C.tuple b))) :=
        ((C.ordinary.Hom _ _).cls_congr _ (C.weightZeroCycle b p).val.property
          (dgPureCycle_val C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b p))).trans
          (C.weightZeroCycle_class b p)
      have hq : (C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
          (dgPureHomEquiv C.ordinary (C.tuple b) (C.tuple b) r r 0 0 0
            (dgPureCycle C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b q))).val
          (dgPureHomEquiv_closed C.ordinary
            (dgPureCycle_mem_dgCycles C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b q))) =
          (C.targetFractions b b).ordinaryAction q.val
            ((C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
              (C.ordinary.id (C.tuple b)) (C.ordinary.id_closed (C.tuple b))) :=
        ((C.ordinary.Hom _ _).cls_congr _ (C.weightZeroCycle b q).val.property
          (dgPureCycle_val C.ordinary (C.tuple b) r 0 (C.weightZeroCycle b q))).trans
          (C.weightZeroCycle_class b q)
      rw [hpq, hp, hq, map_add, LinearMap.add_apply]
    exact (shiftEquiv C.tupleHull 0).functor.map_injective h0

/-- On every admitted one-color denominator `d : weightZeroTests loops`,
`C.weightZeroArrow b r d.val` coincides with `C.denominatorArrow b r`. -/
theorem weightZeroArrow_test (b : S.Tuple) (r : ℤ) (d : weightZeroTests loops) :
    C.weightZeroArrow b r d.val = C.denominatorArrow b r (weightZeroTestsEquiv loops d) :=
  End.ext (C.hullOfCycle_ext b r
    ((C.weightZeroCycle_class b d.val).trans
      (C.denominatorCycle_class b (weightZeroTestsEquiv loops d)).symm))

/-! ### Fraction clearing and torsion for `C.loc.perverseFiniteFunctor` -/

private theorem imageDenominatorCycle_class' (b : S.Tuple) (d : Tests) :
    let t := C.loc.obj (C.tuple b)
    let E := S.initialSewing.localized.Hom t t
    (C.loc.map (C.tuple b) (C.tuple b)).mapH
        ((C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
          (C.denominatorCycle b d).val.val (C.denominatorCycle b d).val.property) =
      C.coefficients b (algebraMap _ _ d.val)
        (E.cls (S.initialSewing.localized.id t) (S.initialSewing.localized.id_closed t)) := by
  let t := C.tuple b
  let E := C.ordinary.Hom t t
  let := DGCat.cohEndRing C.ordinary t
  let := DGCat.cohEndRing S.initialSewing.localized (C.loc.obj t)
  have h₁ : (C.loc.map t t).mapH 1 = 1 := (DGCat.cohEndMap C.loc t).map_one
  have h := (C.targetFractions b b).commute d.val (1 : E.H)
  exact (congrArg (C.loc.map t t).mapH (C.denominatorCycle_class b d)).trans
    (h.symm.trans (congrArg (C.coefficients b (algebraMap _ _ d.val)) h₁))

/-- Target-side kernel torsion on shifted translated tuples, given `C : PageLocalization` (from
`C.targetFractions`; F 3151–3179). -/
theorem perverseFiniteFunctor_target_ker_torsion_shifted (a b : S.Tuple) (q r s j : ℤ)
    (x : (C.hullTuple a q)⟦s⟧ ⟶ (C.hullTuple b r)⟦j⟧) :
    C.loc.perverseFiniteFunctor.map x = 0 ↔
      ∃ d : Tests, x ≫ (C.denominatorArrow b r d).asHom⟦j⟧' = 0 := by
  let Φ := ordShiftedHullHomToCohomology C.ordinary (C.tuple a) (C.tuple b) q r s j
  let Ψ := geoShiftedHullHomToCohomology C.loc (C.tuple a) (C.tuple b) q r s j
  constructor
  · intro hx
    have hmap0 : (C.loc.map (C.tuple a) (C.tuple b)).mapH (Φ x) = 0 := by
      rw [← geoShiftedHullHomToCohomology_natural C.loc (C.tuple a) (C.tuple b) q r s j x,
        hx, map_zero]
    obtain ⟨d, hd⟩ := ((C.targetFractions a b).torsion (Φ x)).mp hmap0
    refine ⟨d, ordShiftedHullHomToCohomology_injective C.ordinary (C.tuple a) (C.tuple b)
      q r s j ?_⟩
    change ordShiftedHullHomToCohomology C.ordinary (C.tuple a) (C.tuple b) q r s j
      (x ≫ (dgHullOfCycle C.ordinary (C.tuple b) r (C.denominatorCycle b d))⟦j⟧') = _
    rw [map_zero, ordShiftedHullHomToCohomology_postcomp_zeroCycle C.ordinary (C.tuple a)
      (C.tuple b) q r s j (C.denominatorCycle b d) x, C.denominatorCycle_class b d,
      C.targetAction_eq_postComp' a b d.val]
    exact hd
  · rintro ⟨d, hd⟩
    apply geoShiftedHullHomToCohomology_injective C.loc (C.tuple a) (C.tuple b) q r s j
    rw [map_zero, geoShiftedHullHomToCohomology_natural]
    apply ((C.targetFractions a b).torsion (Φ x)).mpr
    refine ⟨d, ?_⟩
    have h0 := congrArg Φ hd
    change ordShiftedHullHomToCohomology C.ordinary (C.tuple a) (C.tuple b) q r s j
      (x ≫ (dgHullOfCycle C.ordinary (C.tuple b) r (C.denominatorCycle b d))⟦j⟧') = Φ 0 at h0
    rw [map_zero, ordShiftedHullHomToCohomology_postcomp_zeroCycle C.ordinary (C.tuple a)
      (C.tuple b) q r s j (C.denominatorCycle b d) x, C.denominatorCycle_class b d,
      C.targetAction_eq_postComp' a b d.val] at h0
    exact h0

/-- Target-side fraction clearing on shifted translated tuples, given `C : PageLocalization` (from
`C.targetFractions` via bidegree projection; F 3151–3179). -/
theorem perverseFiniteFunctor_target_clear_shifted (a b : S.Tuple) (q r s j : ℤ)
    (g : C.loc.perverseFiniteFunctor.obj ((C.hullTuple a q)⟦s⟧) ⟶
      C.loc.perverseFiniteFunctor.obj ((C.hullTuple b r)⟦j⟧)) :
    ∃ (d : Tests) (x : (C.hullTuple a q)⟦s⟧ ⟶ (C.hullTuple b r)⟦j⟧),
      g ≫ C.loc.perverseFiniteFunctor.map ((C.denominatorArrow b r d).asHom⟦j⟧') =
        C.loc.perverseFiniteFunctor.map x := by
  let Ψ := geoShiftedHullHomToCohomology C.loc (C.tuple a) (C.tuple b) q r s j
  let η := Ψ g
  obtain ⟨d, ξ, hξ⟩ := (C.targetFractions a b).clearDenominator η
  let pdeg : ℤ × ℤ := ((j - s) - (q - r), q - r)
  let ξ' := (C.ordinary.Hom (C.tuple a) (C.tuple b)).HProj pdeg ξ
  have hξ'_mem : ξ' ∈ (C.ordinary.Hom (C.tuple a) (C.tuple b)).Hdeg pdeg.1 pdeg.2 :=
    GComplex.HProj_mem _ pdeg ξ
  have hη_mem : η ∈ (S.initialSewing.localized.Hom (C.loc.obj (C.tuple a))
      (C.loc.obj (C.tuple b))).Hdeg pdeg.1 pdeg.2 :=
    geoShiftedHullHomToCohomology_mem_Hdeg C.loc (C.tuple a) (C.tuple b) q r s j g
  have hact_eq : (C.targetFractions a b).fractionAction (algebraMap _ _ d.val) η =
      (S.initialSewing.localized.comp _ _ _).mapH₂
        ((C.loc.map (C.tuple b) (C.tuple b)).mapH
          ((C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
            (C.denominatorCycle b d).val.val (C.denominatorCycle b d).val.property)) η := by
    rw [C.imageDenominatorCycle_class' b d]
    exact C.target_frac a b (algebraMap _ _ d.val) η
  have hact_mem : (C.targetFractions a b).fractionAction (algebraMap _ _ d.val) η ∈
      (S.initialSewing.localized.Hom (C.loc.obj (C.tuple a))
        (C.loc.obj (C.tuple b))).Hdeg pdeg.1 pdeg.2 := by
    rw [hact_eq]
    have hzd : (C.loc.map (C.tuple b) (C.tuple b)).mapH
        ((C.ordinary.Hom (C.tuple b) (C.tuple b)).cls
          (C.denominatorCycle b d).val.val (C.denominatorCycle b d).val.property) ∈
        (S.initialSewing.localized.Hom (C.loc.obj (C.tuple b))
          (C.loc.obj (C.tuple b))).Hdeg 0 0 :=
      (C.loc.map _ _).mapH_mem_Hdeg
        (GComplex.cls_mem_Hdeg _ (C.denominatorCycle b d).val.property
          (C.denominatorCycle b d).property)
    simpa only [zero_add] using
      (S.initialSewing.localized.comp _ _ _).mapH₂_mem_Hdeg hzd hη_mem
  have hmapξ' : (C.loc.map (C.tuple a) (C.tuple b)).mapH ξ' =
      (C.targetFractions a b).fractionAction (algebraMap _ _ d.val) η := by
    rw [GComplex.Hom.mapH_HProj, ← hξ]
    exact hproj_of_mem_Hdeg _ hact_mem
  obtain ⟨x, hx⟩ := ordShiftedHullHomToCohomology_surjective_Hdeg C.ordinary
    (C.tuple a) (C.tuple b) q r s j hξ'_mem
  refine ⟨d, x, geoShiftedHullHomToCohomology_injective C.loc (C.tuple a) (C.tuple b) q r s j ?_⟩
  change geoShiftedHullHomToCohomology C.loc (C.tuple a) (C.tuple b) q r s j
      (g ≫ C.loc.perverseFiniteFunctor.map
        ((dgHullOfCycle C.ordinary (C.tuple b) r (C.denominatorCycle b d))⟦j⟧')) = _
  rw [geoShiftedHullHomToCohomology_postcomp_zeroCycle C.loc (C.tuple a) (C.tuple b)
    q r s j (C.denominatorCycle b d) g,
    geoShiftedHullHomToCohomology_natural C.loc (C.tuple a) (C.tuple b) q r s j x,
    hx, hmapξ', hact_eq]

/-- Target-side kernel torsion for unshifted target `C.hullTuple b r`, given
`C : PageLocalization` (F 3151–3179). -/
theorem perverseFiniteFunctor_target_ker_torsion (a b : S.Tuple) (q r s : ℤ)
    (x : (C.hullTuple a q)⟦s⟧ ⟶ C.hullTuple b r) :
    C.loc.perverseFiniteFunctor.map x = 0 ↔
      ∃ d : Tests, x ≫ (C.denominatorArrow b r d).asHom = 0 := by
  let eB := (shiftFunctorZero C.tupleHull ℤ).app (C.hullTuple b r)
  have hnat (d : Tests) : (C.denominatorArrow b r d).asHom⟦(0 : ℤ)⟧' ≫ eB.hom =
      eB.hom ≫ (C.denominatorArrow b r d).asHom :=
    (shiftFunctorZero C.tupleHull ℤ).hom.naturality (C.denominatorArrow b r d).asHom
  have h0 := C.perverseFiniteFunctor_target_ker_torsion_shifted a b q r s 0 (x ≫ eB.inv)
  have hL : C.loc.perverseFiniteFunctor.map (x ≫ eB.inv) = 0 ↔
      C.loc.perverseFiniteFunctor.map x = 0 := by
    rw [Functor.map_comp]
    exact ⟨fun h => (cancel_mono (C.loc.perverseFiniteFunctor.map eB.inv)).mp
      (by rw [h, zero_comp]), fun h => by rw [h, zero_comp]⟩
  have hR (d : Tests) : (x ≫ eB.inv) ≫ (C.denominatorArrow b r d).asHom⟦(0 : ℤ)⟧' = 0 ↔
      x ≫ (C.denominatorArrow b r d).asHom = 0 := by
    constructor
    · intro hd
      have h1 : ((x ≫ eB.inv) ≫ (C.denominatorArrow b r d).asHom⟦(0 : ℤ)⟧') ≫ eB.hom = 0 := by
        rw [hd, zero_comp]
      simpa only [Category.assoc, hnat, Iso.inv_hom_id_assoc] using h1
    · intro hd
      apply (cancel_mono eB.hom).mp
      simpa only [Category.assoc, hnat, Iso.inv_hom_id_assoc, zero_comp] using hd
  exact hL.symm.trans (h0.trans (exists_congr hR))

/-- Target-side fraction clearing for unshifted target `C.hullTuple b r`, given
`C : PageLocalization` (F 3151–3179). -/
theorem perverseFiniteFunctor_target_clear (a b : S.Tuple) (q r s : ℤ)
    (g : C.loc.perverseFiniteFunctor.obj ((C.hullTuple a q)⟦s⟧) ⟶
      C.loc.perverseFiniteFunctor.obj (C.hullTuple b r)) :
    ∃ (d : Tests) (x : (C.hullTuple a q)⟦s⟧ ⟶ C.hullTuple b r),
      g ≫ C.loc.perverseFiniteFunctor.map (C.denominatorArrow b r d).asHom =
        C.loc.perverseFiniteFunctor.map x := by
  let eB := (shiftFunctorZero C.tupleHull ℤ).app (C.hullTuple b r)
  have hnat (d : Tests) : (C.denominatorArrow b r d).asHom⟦(0 : ℤ)⟧' ≫ eB.hom =
      eB.hom ≫ (C.denominatorArrow b r d).asHom :=
    (shiftFunctorZero C.tupleHull ℤ).hom.naturality (C.denominatorArrow b r d).asHom
  obtain ⟨d, y, hy⟩ := C.perverseFiniteFunctor_target_clear_shifted a b q r s 0
    (g ≫ C.loc.perverseFiniteFunctor.map eB.inv)
  refine ⟨d, y ≫ eB.hom, ?_⟩
  have h1 := congrArg (· ≫ C.loc.perverseFiniteFunctor.map eB.hom) hy
  simp only [Category.assoc, ← C.loc.perverseFiniteFunctor.map_comp, hnat] at h1
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h1

/-- Source-side kernel torsion on shifted translated tuples, given `C : PageLocalization` (from
`C.sourceFractions`; F 3163–3179). -/
theorem perverseFiniteFunctor_source_ker_torsion_shifted (a b : S.Tuple) (q r s j : ℤ)
    (x : (C.hullTuple a q)⟦s⟧ ⟶ (C.hullTuple b r)⟦j⟧) :
    C.loc.perverseFiniteFunctor.map x = 0 ↔
      ∃ d : Tests, (C.denominatorArrow a q d).asHom⟦s⟧' ≫ x = 0 := by
  let Φ := ordShiftedHullHomToCohomology C.ordinary (C.tuple a) (C.tuple b) q r s j
  have hsrc (d : Tests) (y : (C.ordinary.Hom (C.tuple a) (C.tuple b)).H) :
      (C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple b)).mapH₂ y
          ((C.ordinary.Hom (C.tuple a) (C.tuple a)).cls
            (C.denominatorCycle a d).val.val (C.denominatorCycle a d).val.property) =
        (C.sourceFractions a b).ordinaryAction d.val y := by
    rw [C.denominatorCycle_class a d]
    have hcomp (u v) : (C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple b)).mapH₂ u v =
        C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple b) u v :=
      ((C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple b)).cohomologyTensor_tmul u v).symm
    have hcompAA (u v) : (C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple a)).mapH₂ u v =
        C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a) u v :=
      ((C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple a)).cohomologyTensor_tmul u v).symm
    let idA := (C.ordinary.Hom (C.tuple a) (C.tuple a)).cls
      (C.ordinary.id (C.tuple a)) (C.ordinary.id_closed (C.tuple a))
    have hmr (p : MvPolynomial (loops.Words × ℤ) ℚ) :
        ∀ u v : (C.ordinary.Hom (C.tuple a) (C.tuple a)).H,
          (C.targetFractions a a).ordinaryAction p
              (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a) u v) =
            C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a)
              ((C.targetFractions a a).ordinaryAction p u) v :=
      MvPolynomial.induction_on p
        (motive := fun f => ∀ u v : (C.ordinary.Hom (C.tuple a) (C.tuple a)).H,
          (C.targetFractions a a).ordinaryAction f
              (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a) u v) =
            C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a)
              ((C.targetFractions a a).ordinaryAction f u) v)
        (fun c u v => by
          simp only [ordinaryAction_const', Module.algebraMap_end_apply,
            (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a)).map_smul₂])
        (fun f g hf hg u v => by simp only [map_add, LinearMap.add_apply, hf, hg])
        (fun f w hf u v => by
          simp only [map_mul, mul_apply_eq_comp, C.target_X, hcompAA]
          rw [← C.ordinary.cohomologyCategory.compL_assoc (C.tuple a) (C.tuple a) (C.tuple a)
            (C.tuple a) v u (C.ordinaryCoeff a w), hf])
    refine MvPolynomial.induction_on d.val
      (motive := fun f => ∀ y', (C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple b)).mapH₂ y'
          ((C.targetFractions a a).ordinaryAction f idA) =
        (C.sourceFractions a b).ordinaryAction f y')
      (fun c y' => by
        rw [ordinaryAction_const', ordinaryAction_const', Module.algebraMap_end_apply,
          Module.algebraMap_end_apply, hcomp,
          (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple b) y').map_smul,
          C.ordinary.cohomologyCategory.compL_id (C.tuple a) (C.tuple b) y'])
      (fun f g hf hg y' => by
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hcomp,
          (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple b) y').map_add,
          ← hcomp, ← hcomp, hf, hg])
      (fun f w hf y' => by
        have hmul : (C.targetFractions a a).ordinaryAction (f * X w) idA =
            C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a)
              ((C.targetFractions a a).ordinaryAction f idA) (C.ordinaryCoeff a w) := calc
          (C.targetFractions a a).ordinaryAction (f * X w) idA
              = (C.targetFractions a a).ordinaryAction f
                  (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a)
                    (C.ordinaryCoeff a w) idA) := by
                rw [map_mul, mul_apply_eq_comp, C.target_X, hcompAA]
          _ = (C.targetFractions a a).ordinaryAction f
                (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a)
                  idA (C.ordinaryCoeff a w)) := by
                rw [C.ordinary.cohomologyCategory.compL_id (C.tuple a) (C.tuple a),
                  C.ordinary.cohomologyCategory.id_compL (C.tuple a) (C.tuple a)]
          _ = C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a)
                ((C.targetFractions a a).ordinaryAction f idA) (C.ordinaryCoeff a w) :=
                hmr f idA (C.ordinaryCoeff a w)
        calc
          (C.ordinary.comp (C.tuple a) (C.tuple a) (C.tuple b)).mapH₂ y'
              ((C.targetFractions a a).ordinaryAction (f * X w) idA)
              = C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple b) y'
                  (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple a)
                    ((C.targetFractions a a).ordinaryAction f idA) (C.ordinaryCoeff a w)) := by
                rw [hmul, hcomp]
          _ = C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple b)
                (C.ordinary.cohomologyCategory.compL (C.tuple a) (C.tuple a) (C.tuple b) y'
                  ((C.targetFractions a a).ordinaryAction f idA))
                (C.ordinaryCoeff a w) :=
                (C.ordinary.cohomologyCategory.compL_assoc (C.tuple a) (C.tuple a) (C.tuple a)
                  (C.tuple b) (C.ordinaryCoeff a w)
                  ((C.targetFractions a a).ordinaryAction f idA) y').symm
          _ = (C.sourceFractions a b).ordinaryAction (X w)
                ((C.sourceFractions a b).ordinaryAction f y') := by
                rw [← hcomp (u := y'), hf y', C.source_X, hcomp]
          _ = (C.sourceFractions a b).ordinaryAction (f * X w) y' := by
                rw [mul_comm f (X w), map_mul, mul_apply_eq_comp]) y
  constructor
  · intro hx
    have hmap0 : (C.loc.map (C.tuple a) (C.tuple b)).mapH (Φ x) = 0 := by
      rw [← geoShiftedHullHomToCohomology_natural C.loc (C.tuple a) (C.tuple b) q r s j x,
        hx, map_zero]
    obtain ⟨d, hd⟩ := ((C.sourceFractions a b).torsion (Φ x)).mp hmap0
    refine ⟨d, ordShiftedHullHomToCohomology_injective C.ordinary (C.tuple a) (C.tuple b)
      q r s j ?_⟩
    change ordShiftedHullHomToCohomology C.ordinary (C.tuple a) (C.tuple b) q r s j
      ((dgHullOfCycle C.ordinary (C.tuple a) q (C.denominatorCycle a d))⟦s⟧' ≫ x) = _
    rw [map_zero, ordShiftedHullHomToCohomology_precomp_zeroCycle C.ordinary (C.tuple a)
      (C.tuple b) q r s j (C.denominatorCycle a d) x, hsrc d (Φ x)]
    exact hd
  · rintro ⟨d, hd⟩
    apply geoShiftedHullHomToCohomology_injective C.loc (C.tuple a) (C.tuple b) q r s j
    rw [map_zero, geoShiftedHullHomToCohomology_natural]
    apply ((C.sourceFractions a b).torsion (Φ x)).mpr
    refine ⟨d, ?_⟩
    have h0 := congrArg Φ hd
    change ordShiftedHullHomToCohomology C.ordinary (C.tuple a) (C.tuple b) q r s j
      ((dgHullOfCycle C.ordinary (C.tuple a) q (C.denominatorCycle a d))⟦s⟧' ≫ x) = Φ 0 at h0
    rw [map_zero, ordShiftedHullHomToCohomology_precomp_zeroCycle C.ordinary (C.tuple a)
      (C.tuple b) q r s j (C.denominatorCycle a d) x, hsrc d (Φ x)] at h0
    exact h0

/-- Source-side fraction clearing on shifted translated tuples, given `C : PageLocalization` (from
`C.sourceFractions`; F 3163–3179). -/
theorem perverseFiniteFunctor_source_clear_shifted (a b : S.Tuple) (q r s j : ℤ)
    (g : C.loc.perverseFiniteFunctor.obj ((C.hullTuple a q)⟦s⟧) ⟶
      C.loc.perverseFiniteFunctor.obj ((C.hullTuple b r)⟦j⟧)) :
    ∃ (d : Tests) (x : (C.hullTuple a q)⟦s⟧ ⟶ (C.hullTuple b r)⟦j⟧),
      C.loc.perverseFiniteFunctor.map ((C.denominatorArrow a q d).asHom⟦s⟧') ≫ g =
        C.loc.perverseFiniteFunctor.map x := by
  let Ψ := geoShiftedHullHomToCohomology C.loc (C.tuple a) (C.tuple b) q r s j
  let η := Ψ g
  obtain ⟨d, ξ, hξ⟩ := (C.sourceFractions a b).clearDenominator η
  let pdeg : ℤ × ℤ := ((j - s) - (q - r), q - r)
  let ξ' := (C.ordinary.Hom (C.tuple a) (C.tuple b)).HProj pdeg ξ
  have hξ'_mem : ξ' ∈ (C.ordinary.Hom (C.tuple a) (C.tuple b)).Hdeg pdeg.1 pdeg.2 :=
    GComplex.HProj_mem _ pdeg ξ
  have hη_mem : η ∈ (S.initialSewing.localized.Hom (C.loc.obj (C.tuple a))
      (C.loc.obj (C.tuple b))).Hdeg pdeg.1 pdeg.2 :=
    geoShiftedHullHomToCohomology_mem_Hdeg C.loc (C.tuple a) (C.tuple b) q r s j g
  have hact_eq : (C.sourceFractions a b).fractionAction (algebraMap _ _ d.val) η =
      (S.initialSewing.localized.comp _ _ _).mapH₂ η
        ((C.loc.map (C.tuple a) (C.tuple a)).mapH
          ((C.ordinary.Hom (C.tuple a) (C.tuple a)).cls
            (C.denominatorCycle a d).val.val (C.denominatorCycle a d).val.property)) := by
    rw [C.imageDenominatorCycle_class' a d]
    exact C.source_frac a b (algebraMap _ _ d.val) η
  have hact_mem : (C.sourceFractions a b).fractionAction (algebraMap _ _ d.val) η ∈
      (S.initialSewing.localized.Hom (C.loc.obj (C.tuple a))
        (C.loc.obj (C.tuple b))).Hdeg pdeg.1 pdeg.2 := by
    rw [hact_eq]
    have hzd : (C.loc.map (C.tuple a) (C.tuple a)).mapH
        ((C.ordinary.Hom (C.tuple a) (C.tuple a)).cls
          (C.denominatorCycle a d).val.val (C.denominatorCycle a d).val.property) ∈
        (S.initialSewing.localized.Hom (C.loc.obj (C.tuple a))
          (C.loc.obj (C.tuple a))).Hdeg 0 0 :=
      (C.loc.map _ _).mapH_mem_Hdeg
        (GComplex.cls_mem_Hdeg _ (C.denominatorCycle a d).val.property
          (C.denominatorCycle a d).property)
    simpa only [add_zero] using
      (S.initialSewing.localized.comp _ _ _).mapH₂_mem_Hdeg hη_mem hzd
  have hmapξ' : (C.loc.map (C.tuple a) (C.tuple b)).mapH ξ' =
      (C.sourceFractions a b).fractionAction (algebraMap _ _ d.val) η := by
    rw [GComplex.Hom.mapH_HProj, ← hξ]
    exact hproj_of_mem_Hdeg _ hact_mem
  obtain ⟨x, hx⟩ := ordShiftedHullHomToCohomology_surjective_Hdeg C.ordinary
    (C.tuple a) (C.tuple b) q r s j hξ'_mem
  refine ⟨d, x, geoShiftedHullHomToCohomology_injective C.loc (C.tuple a) (C.tuple b) q r s j ?_⟩
  change geoShiftedHullHomToCohomology C.loc (C.tuple a) (C.tuple b) q r s j
      (C.loc.perverseFiniteFunctor.map
        ((dgHullOfCycle C.ordinary (C.tuple a) q (C.denominatorCycle a d))⟦s⟧') ≫ g) = _
  rw [geoShiftedHullHomToCohomology_precomp_zeroCycle C.loc (C.tuple a) (C.tuple b)
    q r s j (C.denominatorCycle a d) g,
    geoShiftedHullHomToCohomology_natural C.loc (C.tuple a) (C.tuple b) q r s j x,
    hx, hmapξ', hact_eq]

/-! ### `PageFractionMap` propagation to the thick triangulated subcategory in `C.tupleHull` -/

/-- The generating family of internally translated ordinary tuples in
`C.tupleHull` (F 3151–3153). -/
def hullTupleObjects : ObjectProperty C.tupleHull :=
  fun X => ∃ (a : S.Tuple) (q : ℤ), X = C.hullTuple a q

instance : C.loc.perverseFiniteFunctor.Linear k where
  map_smul _ _ := by
    apply ObjectProperty.hom_ext
    exact C.loc.perverseFunctor.mapDGTwistedComplex.mapDGHomotopyCategory.map_smul _ _

private theorem finiteFunctor_weightZero_isIso (b : S.Tuple) (r : ℤ)
    (d : weightZeroTests loops) :
    IsIso (C.loc.perverseFiniteFunctor.map (C.weightZeroArrow b r d.val).asHom) := by
  rw [C.weightZeroArrow_test b r d]
  exact C.finiteFunctor_denominator_isIso b r (weightZeroTestsEquiv loops d)

/-- Target `PageFractionMap` on `C.loc.perverseFiniteFunctor`, given `C : PageLocalization`, for
every object `A` in `C.hullTupleObjects.triangEnvelope` and every shifted translated tuple
`(C.hullTuple b r)⟦j⟧` (F 3148–3179). -/
def perverseFiniteFunctorTargetFractionMap (b : S.Tuple) (r : ℤ)
    {A : C.tupleHull} (hA : C.hullTupleObjects.triangEnvelope A) (j : ℤ) :
    PageFractionMap (weightZeroTests loops)
      (C.loc.perverseFiniteFunctor.mapLinearMap (R := k) :
        (A ⟶ (C.hullTuple b r)⟦j⟧) →ₗ[k]
          (C.loc.perverseFiniteFunctor.obj A ⟶
            C.loc.perverseFiniteFunctor.obj ((C.hullTuple b r)⟦j⟧))) := by
  refine targetPageFractionMapOfTriangEnvelope (k := k) (weightZeroTests loops)
    C.loc.perverseFiniteFunctor (C.hullTuple b r) (C.weightZeroArrow b r)
    (C.finiteFunctor_weightZero_isIso b r) ?_ hA j
  rintro _ ⟨a, q, rfl⟩ m
  let eA := (shiftFunctorZero C.tupleHull ℤ).app (C.hullTuple a q)
  refine ⟨fun g => ?_, fun x hx => ?_⟩
  · obtain ⟨d, y, hy⟩ := C.perverseFiniteFunctor_target_clear_shifted a b q r 0 m
      (C.loc.perverseFiniteFunctor.map eA.hom ≫ g)
    refine ⟨(weightZeroTestsEquiv loops).symm d, eA.inv ≫ y, ?_⟩
    have hid : C.loc.perverseFiniteFunctor.map (𝟙 ((𝟭 C.tupleHull).obj (C.hullTuple a q))) =
        𝟙 (C.loc.perverseFiniteFunctor.obj (C.hullTuple a q)) :=
      C.loc.perverseFiniteFunctor.map_id _
    rw [C.weightZeroArrow_test, MulEquiv.apply_symm_apply, Functor.map_comp, ← hy,
      ← Category.assoc, ← Category.assoc, ← Functor.map_comp, eA.inv_hom_id, hid,
      Category.id_comp]
  · obtain ⟨d, hd⟩ := (C.perverseFiniteFunctor_target_ker_torsion_shifted a b q r 0 m
      (eA.hom ≫ x)).mp (by rw [Functor.map_comp, hx, comp_zero])
    refine ⟨(weightZeroTestsEquiv loops).symm d, ?_⟩
    rw [C.weightZeroArrow_test, MulEquiv.apply_symm_apply]
    calc
      x ≫ (C.denominatorArrow b r d).asHom⟦m⟧' =
          eA.inv ≫ (eA.hom ≫ x) ≫ (C.denominatorArrow b r d).asHom⟦m⟧' := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = 0 := by rw [hd, comp_zero]

/-- Target-side kernel torsion, given `C : PageLocalization`, for every object `A` in
`C.hullTupleObjects.triangEnvelope` (F 3151–3179). -/
theorem perverseFiniteFunctor_target_ker_torsion_triangEnvelope (b : S.Tuple) (r : ℤ)
    {A : C.tupleHull} (hA : C.hullTupleObjects.triangEnvelope A) (x : A ⟶ C.hullTuple b r) :
    C.loc.perverseFiniteFunctor.map x = 0 ↔
      ∃ d : Tests, x ≫ (C.denominatorArrow b r d).asHom = 0 := by
  let eB := (shiftFunctorZero C.tupleHull ℤ).app (C.hullTuple b r)
  have hnat (d : Tests) : (C.denominatorArrow b r d).asHom⟦(0 : ℤ)⟧' ≫ eB.hom =
      eB.hom ≫ (C.denominatorArrow b r d).asHom :=
    (shiftFunctorZero C.tupleHull ℤ).hom.naturality (C.denominatorArrow b r d).asHom
  let P := C.perverseFiniteFunctorTargetFractionMap b r hA 0
  have hL : C.loc.perverseFiniteFunctor.map (x ≫ eB.inv) = 0 ↔
      C.loc.perverseFiniteFunctor.map x = 0 := by
    rw [Functor.map_comp]
    exact ⟨fun h => (cancel_mono (C.loc.perverseFiniteFunctor.map eB.inv)).mp
      (by rw [h, zero_comp]), fun h => by rw [h, zero_comp]⟩
  rw [← hL]
  refine (P.torsion (x ≫ eB.inv)).trans ?_
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨weightZeroTestsEquiv loops d, ?_⟩
    have hd' : (x ≫ eB.inv) ≫ (C.weightZeroArrow b r d.val).asHom⟦(0 : ℤ)⟧' = 0 := hd
    rw [C.weightZeroArrow_test] at hd'
    have h1 := congrArg (· ≫ eB.hom) hd'
    simpa only [Category.assoc, hnat, Iso.inv_hom_id_assoc, zero_comp] using h1
  · rintro ⟨d, hd⟩
    refine ⟨(weightZeroTestsEquiv loops).symm d, ?_⟩
    change (x ≫ eB.inv) ≫ (C.weightZeroArrow b r _).asHom⟦(0 : ℤ)⟧' = 0
    rw [C.weightZeroArrow_test, MulEquiv.apply_symm_apply]
    apply (cancel_mono eB.hom).mp
    simpa only [Category.assoc, hnat, Iso.inv_hom_id_assoc, zero_comp] using hd

/-- Target-side fraction clearing, given `C : PageLocalization`, for every object `A` in
`C.hullTupleObjects.triangEnvelope` (F 3151–3179). -/
theorem perverseFiniteFunctor_target_clear_triangEnvelope (b : S.Tuple) (r : ℤ)
    {A : C.tupleHull} (hA : C.hullTupleObjects.triangEnvelope A)
    (g : C.loc.perverseFiniteFunctor.obj A ⟶
      C.loc.perverseFiniteFunctor.obj (C.hullTuple b r)) :
    ∃ (d : Tests) (x : A ⟶ C.hullTuple b r),
      g ≫ C.loc.perverseFiniteFunctor.map (C.denominatorArrow b r d).asHom =
        C.loc.perverseFiniteFunctor.map x := by
  let eB := (shiftFunctorZero C.tupleHull ℤ).app (C.hullTuple b r)
  have hnat (d : Tests) : (C.denominatorArrow b r d).asHom⟦(0 : ℤ)⟧' ≫ eB.hom =
      eB.hom ≫ (C.denominatorArrow b r d).asHom :=
    (shiftFunctorZero C.tupleHull ℤ).hom.naturality (C.denominatorArrow b r d).asHom
  let P := C.perverseFiniteFunctorTargetFractionMap b r hA 0
  obtain ⟨d, y, hy⟩ := P.clearDenominator (g ≫ C.loc.perverseFiniteFunctor.map eB.inv)
  have hy' : (g ≫ C.loc.perverseFiniteFunctor.map eB.inv) ≫
      C.loc.perverseFiniteFunctor.map ((C.weightZeroArrow b r d.val).asHom⟦(0 : ℤ)⟧') =
      C.loc.perverseFiniteFunctor.map y := by
    rw [← targetHomFractionAction_algebraMap (k := k) (weightZeroTests loops)
      C.loc.perverseFiniteFunctor (C.hullTuple b r) (C.weightZeroArrow b r)
      (C.finiteFunctor_weightZero_isIso b r) A 0 d.val]
    exact hy
  rw [C.weightZeroArrow_test] at hy'
  refine ⟨weightZeroTestsEquiv loops d, y ≫ eB.hom, ?_⟩
  have h1 := congrArg (· ≫ C.loc.perverseFiniteFunctor.map eB.hom) hy'
  simp only [Category.assoc, ← C.loc.perverseFiniteFunctor.map_comp, hnat] at h1
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h1

/-! ### Converse: `PageFractionMap`s on the completed page quotient Hom spaces -/

/-- Action of `weightZeroSubring loops` on `A ⟶ C.hullTuple b r` by target
postcomposition with `C.weightZeroArrow b r` (F 3151–3177). -/
def pageQuotientTargetAction (A : C.tupleHull) (b : S.Tuple) (r : ℤ) :
    weightZeroSubring loops →+* Module.End k (A ⟶ C.hullTuple b r) where
  toFun p :=
    { toFun := fun x => x ≫ (C.weightZeroArrow b r p).asHom
      map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun c _ => Linear.smul_comp _ _ _ c _ _ }
  map_one' := LinearMap.ext fun x => by
    change x ≫ (C.weightZeroArrow b r 1).asHom = x
    rw [(C.weightZeroArrow b r).map_one, End.one_asHom, Category.comp_id]
  map_mul' p q := LinearMap.ext fun x => by
    change x ≫ (C.weightZeroArrow b r (p * q)).asHom =
      (x ≫ (C.weightZeroArrow b r q).asHom) ≫ (C.weightZeroArrow b r p).asHom
    rw [(C.weightZeroArrow b r).map_mul, End.mul_asHom, Category.assoc]
  map_zero' := LinearMap.ext fun x => by
    change x ≫ (C.weightZeroArrow b r 0).asHom = 0
    rw [(C.weightZeroArrow b r).map_zero, End.zero_asHom, comp_zero]
  map_add' p q := LinearMap.ext fun x => by
    change x ≫ (C.weightZeroArrow b r (p + q)).asHom =
      x ≫ (C.weightZeroArrow b r p).asHom + x ≫ (C.weightZeroArrow b r q).asHom
    rw [(C.weightZeroArrow b r).map_add, End.add_asHom, Preadditive.comp_add]

private def pageQuotientTargetActionQ (A : C.tupleHull) (b : S.Tuple) (r : ℤ) :
    weightZeroSubring loops →+*
      Module.End ℤ (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) where
  toFun p :=
    { toFun := fun f => f ≫ C.pageQuotientFunctor.map (C.weightZeroArrow b r p).asHom
      map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun n f => by
        rw [RingHom.id_apply]
        exact Preadditive.zsmul_comp f
          (C.pageQuotientFunctor.map (C.weightZeroArrow b r p).asHom) n }
  map_one' := LinearMap.ext fun f => by
    change f ≫ C.pageQuotientFunctor.map (C.weightZeroArrow b r 1).asHom = f
    rw [(C.weightZeroArrow b r).map_one, End.one_asHom, C.pageQuotientFunctor.map_id,
      Category.comp_id]
  map_mul' p q := LinearMap.ext fun f => by
    change f ≫ C.pageQuotientFunctor.map (C.weightZeroArrow b r (p * q)).asHom =
      (f ≫ C.pageQuotientFunctor.map (C.weightZeroArrow b r q).asHom) ≫
        C.pageQuotientFunctor.map (C.weightZeroArrow b r p).asHom
    rw [(C.weightZeroArrow b r).map_mul, End.mul_asHom, C.pageQuotientFunctor.map_comp,
      Category.assoc]
  map_zero' := LinearMap.ext fun f => by
    change f ≫ C.pageQuotientFunctor.map (C.weightZeroArrow b r 0).asHom = 0
    rw [(C.weightZeroArrow b r).map_zero, End.zero_asHom, C.pageQuotientFunctor.map_zero,
      comp_zero]
  map_add' p q := LinearMap.ext fun f => by
    change f ≫ C.pageQuotientFunctor.map (C.weightZeroArrow b r (p + q)).asHom =
      f ≫ C.pageQuotientFunctor.map (C.weightZeroArrow b r p).asHom +
        f ≫ C.pageQuotientFunctor.map (C.weightZeroArrow b r q).asHom
    rw [(C.weightZeroArrow b r).map_add, End.add_asHom, C.pageQuotientFunctor.map_add,
      Preadditive.comp_add]

private def pageQuotientMapR (A : C.tupleHull) (b : S.Tuple) (r : ℤ) :
    let : Module (weightZeroSubring loops) (A ⟶ C.hullTuple b r) :=
      Module.compHom (A ⟶ C.hullTuple b r) (C.pageQuotientTargetAction A b r)
    let : Module (weightZeroSubring loops)
        (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
      Module.compHom _ (C.pageQuotientTargetActionQ A b r)
    (A ⟶ C.hullTuple b r) →ₗ[weightZeroSubring loops]
      (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
  let : Module (weightZeroSubring loops) (A ⟶ C.hullTuple b r) :=
    Module.compHom (A ⟶ C.hullTuple b r) (C.pageQuotientTargetAction A b r)
  let : Module (weightZeroSubring loops)
      (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
    Module.compHom _ (C.pageQuotientTargetActionQ A b r)
  { toFun := fun x => C.pageQuotientFunctor.map x
    map_add' := fun _ _ => C.pageQuotientFunctor.map_add
    map_smul' := fun p x =>
      show C.pageQuotientFunctor.map (x ≫ (C.weightZeroArrow b r p).asHom) =
        C.pageQuotientFunctor.map x ≫ C.pageQuotientFunctor.map (C.weightZeroArrow b r p).asHom from
        C.pageQuotientFunctor.map_comp x (C.weightZeroArrow b r p).asHom }

private theorem pageQuotientMapR_isLocalizedModule (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) :
    let : Module (weightZeroSubring loops) (A ⟶ C.hullTuple b r) :=
      Module.compHom (A ⟶ C.hullTuple b r) (C.pageQuotientTargetAction A b r)
    let : Module (weightZeroSubring loops)
        (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
      Module.compHom _ (C.pageQuotientTargetActionQ A b r)
    IsLocalizedModule (weightZeroTests loops) (C.pageQuotientMapR A b r) := by
  let Q := C.pageQuotientFunctor
  let B := C.hullTuple b r
  let : Module (weightZeroSubring loops) (A ⟶ B) :=
    Module.compHom (A ⟶ B) (C.pageQuotientTargetAction A b r)
  let : Module (weightZeroSubring loops) (Q.obj A ⟶ Q.obj B) :=
    Module.compHom (Q.obj A ⟶ Q.obj B) (C.pageQuotientTargetActionQ A b r)
  have ht := C.pageQuotient_targetPolynomialFractions A b r h
  refine
    { map_units := fun d => ?_
      surj := fun f => ?_
      exists_of_eq := fun {x y} hxy => ?_ }
  · have := C.denominatorArrow_isIso b r (weightZeroTestsEquiv loops d)
    refine (Module.End.isUnit_iff (algebraMap (weightZeroSubring loops)
      (Module.End (weightZeroSubring loops) (Q.obj A ⟶ Q.obj B)) d.val)).mpr ?_
    have hact (f : Q.obj A ⟶ Q.obj B) :
        (algebraMap (weightZeroSubring loops)
          (Module.End (weightZeroSubring loops) (Q.obj A ⟶ Q.obj B)) d.val) f =
          f ≫ Q.map (C.denominatorArrow b r (weightZeroTestsEquiv loops d)).asHom := by
      rw [Module.algebraMap_end_apply]
      change f ≫ Q.map (C.weightZeroArrow b r d.val).asHom = _
      rw [C.weightZeroArrow_test]
    exact ⟨fun f₁ f₂ hf => (cancel_mono (Q.map (C.denominatorArrow b r
        (weightZeroTestsEquiv loops d)).asHom)).mp (by rwa [← hact, ← hact]),
      fun f => ⟨f ≫ inv (Q.map (C.denominatorArrow b r
        (weightZeroTestsEquiv loops d)).asHom), by
        rw [hact, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩⟩
  · obtain ⟨d, x, hx⟩ := ht.1 f
    refine ⟨⟨x, (weightZeroTestsEquiv loops).symm d⟩, ?_⟩
    dsimp only
    rw [Submonoid.smul_def]
    change f ≫ Q.map (C.weightZeroArrow b r _).asHom = Q.map x
    rw [C.weightZeroArrow_test, MulEquiv.apply_symm_apply]
    exact hx
  · obtain ⟨d, hd⟩ := (ht.2 x y).mp hxy
    refine ⟨(weightZeroTestsEquiv loops).symm d, ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def]
    change x ≫ (C.weightZeroArrow b r _).asHom = y ≫ (C.weightZeroArrow b r _).asHom
    rw [C.weightZeroArrow_test, MulEquiv.apply_symm_apply]
    exact hd

private def pageQuotientHomEquivR (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) :
    let : Module (weightZeroSubring loops) (A ⟶ C.hullTuple b r) :=
      Module.compHom (A ⟶ C.hullTuple b r) (C.pageQuotientTargetAction A b r)
    let : Module (weightZeroSubring loops)
        (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
      Module.compHom _ (C.pageQuotientTargetActionQ A b r)
    LocalizedModule (weightZeroTests loops) (A ⟶ C.hullTuple b r) ≃ₗ[weightZeroSubring loops]
      (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
  let : Module (weightZeroSubring loops) (A ⟶ C.hullTuple b r) :=
    Module.compHom (A ⟶ C.hullTuple b r) (C.pageQuotientTargetAction A b r)
  let : Module (weightZeroSubring loops)
      (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
    Module.compHom _ (C.pageQuotientTargetActionQ A b r)
  have := C.pageQuotientMapR_isLocalizedModule A b r h
  IsLocalizedModule.iso (weightZeroTests loops) (C.pageQuotientMapR A b r)

/-- Canonical `k`-module structure on the localized ordinary Hom space
`LocalizedModule (weightZeroTests loops) (A ⟶ C.hullTuple b r)` induced by the
`k`-linear structure of `C.tupleHull`. -/
@[instance_reducible]
def pageQuotientLocalizedKModule (A : C.tupleHull) (b : S.Tuple) (r : ℤ) :
    let : Module (weightZeroSubring loops) (A ⟶ C.hullTuple b r) :=
      Module.compHom (A ⟶ C.hullTuple b r) (C.pageQuotientTargetAction A b r)
    Module k (LocalizedModule (weightZeroTests loops) (A ⟶ C.hullTuple b r)) :=
  let : Module (weightZeroSubring loops) (A ⟶ C.hullTuple b r) :=
    Module.compHom (A ⟶ C.hullTuple b r) (C.pageQuotientTargetAction A b r)
  let mkL := LocalizedModule.mkLinearMap (weightZeroTests loops) (A ⟶ C.hullTuple b r)
  let act (c : k) : (A ⟶ C.hullTuple b r) →ₗ[weightZeroSubring loops] (A ⟶ C.hullTuple b r) :=
    { toFun := fun x => c • x
      map_add' := fun _ _ => smul_add c _ _
      map_smul' := fun p x => by
        change c • (x ≫ (C.weightZeroArrow b r p).asHom) =
          (c • x) ≫ (C.weightZeroArrow b r p).asHom
        exact (Linear.smul_comp _ _ _ c x _).symm }
  let φ : k →+* Module.End ℤ (LocalizedModule (weightZeroTests loops) (A ⟶ C.hullTuple b r)) :=
    { toFun := fun c =>
        (IsLocalizedModule.map (weightZeroTests loops) mkL mkL (act c)).restrictScalars ℤ
      map_one' := by
        ext p
        induction p using LocalizedModule.induction_on with
        | h x d =>
          change IsLocalizedModule.map (weightZeroTests loops) mkL mkL (act 1)
              (LocalizedModule.mk x d) = LocalizedModule.mk x d
          rw [PageFractionMap.isLocalizedModule_map_mk]
          simp only [act, LinearMap.coe_mk, AddHom.coe_mk, one_smul]
      map_mul' := fun c₁ c₂ => by
        ext p
        induction p using LocalizedModule.induction_on with
        | h x d =>
          change IsLocalizedModule.map (weightZeroTests loops) mkL mkL (act (c₁ * c₂))
              (LocalizedModule.mk x d) =
            IsLocalizedModule.map (weightZeroTests loops) mkL mkL (act c₁)
              (IsLocalizedModule.map (weightZeroTests loops) mkL mkL (act c₂)
                (LocalizedModule.mk x d))
          rw [PageFractionMap.isLocalizedModule_map_mk, PageFractionMap.isLocalizedModule_map_mk,
            PageFractionMap.isLocalizedModule_map_mk]
          simp only [act, LinearMap.coe_mk, AddHom.coe_mk, mul_smul]
      map_zero' := by
        ext p
        induction p using LocalizedModule.induction_on with
        | h x d =>
          change IsLocalizedModule.map (weightZeroTests loops) mkL mkL (act 0)
              (LocalizedModule.mk x d) = 0
          rw [PageFractionMap.isLocalizedModule_map_mk]
          simp only [act, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, LocalizedModule.zero_mk]
      map_add' := fun c₁ c₂ => by
        ext p
        induction p using LocalizedModule.induction_on with
        | h x d =>
          change IsLocalizedModule.map (weightZeroTests loops) mkL mkL (act (c₁ + c₂))
              (LocalizedModule.mk x d) =
            IsLocalizedModule.map (weightZeroTests loops) mkL mkL (act c₁)
              (LocalizedModule.mk x d) +
            IsLocalizedModule.map (weightZeroTests loops) mkL mkL (act c₂)
              (LocalizedModule.mk x d)
          rw [PageFractionMap.isLocalizedModule_map_mk, PageFractionMap.isLocalizedModule_map_mk,
            PageFractionMap.isLocalizedModule_map_mk]
          simp only [act, LinearMap.coe_mk, AddHom.coe_mk, add_smul, LocalizedModule.mk_add_mk]
          apply LocalizedModule.mk_eq.mpr
          refine ⟨1, ?_⟩
          simp only [one_smul, Submonoid.smul_def, smul_add, mul_smul] }
  Module.compHom _ φ

/-- Under `C.PageEndComparison b r`, the page quotient Hom group
`Q.obj A ⟶ Q.obj (C.hullTuple b r)` carries a canonical `k`-module structure
making `Q.map : (A ⟶ C.hullTuple b r) → (Q.obj A ⟶ Q.obj (C.hullTuple b r))`
`k`-linear (F 3151–3177). -/
@[instance_reducible]
def pageQuotientHomKModule (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) :
    Module k (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
  let : Module (weightZeroSubring loops) (A ⟶ C.hullTuple b r) :=
    Module.compHom (A ⟶ C.hullTuple b r) (C.pageQuotientTargetAction A b r)
  let : Module (weightZeroSubring loops)
      (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
    Module.compHom _ (C.pageQuotientTargetActionQ A b r)
  let : Module k (LocalizedModule (weightZeroTests loops) (A ⟶ C.hullTuple b r)) :=
    C.pageQuotientLocalizedKModule A b r
  (C.pageQuotientHomEquivR A b r h).symm.toAddEquiv.module k

/-- Under `C.PageEndComparison b r`, the localized ordinary Hom module
`LocalizedModule (weightZeroTests loops) (A ⟶ C.hullTuple b r)` is `k`-linearly
equivalent to `Q.obj A ⟶ Q.obj (C.hullTuple b r)` (F 3151–3177). -/
def pageQuotientHomLocalizedEquiv (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) :
    let : Module (weightZeroSubring loops) (A ⟶ C.hullTuple b r) :=
      Module.compHom (A ⟶ C.hullTuple b r) (C.pageQuotientTargetAction A b r)
    let : Module k (LocalizedModule (weightZeroTests loops) (A ⟶ C.hullTuple b r)) :=
      C.pageQuotientLocalizedKModule A b r
    let := C.pageQuotientHomKModule A b r h
    LocalizedModule (weightZeroTests loops) (A ⟶ C.hullTuple b r) ≃ₗ[k]
      (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
  let : Module (weightZeroSubring loops) (A ⟶ C.hullTuple b r) :=
    Module.compHom (A ⟶ C.hullTuple b r) (C.pageQuotientTargetAction A b r)
  let : Module (weightZeroSubring loops)
      (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
    Module.compHom _ (C.pageQuotientTargetActionQ A b r)
  let : Module k (LocalizedModule (weightZeroTests loops) (A ⟶ C.hullTuple b r)) :=
    C.pageQuotientLocalizedKModule A b r
  let := C.pageQuotientHomKModule A b r h
  let e := C.pageQuotientHomEquivR A b r h
  { toAddEquiv := e.toAddEquiv
    map_smul' := fun c z =>
      congrArg e (congrArg
        (fun u => @SMul.smul k _ (C.pageQuotientLocalizedKModule A b r).toSMul c u)
        (e.symm_apply_apply z).symm) }

/-- Under `C.PageEndComparison b r`, the page quotient Hom space
`Q.obj A ⟶ Q.obj (C.hullTuple b r)` is small in `Type 0` (since it is equivalent
to the small localized module `LocalizedModule (weightZeroTests loops) (A ⟶ C.hullTuple b r)`). -/
theorem pageQuotientHomSmall (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) :
    Small.{0} (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
  small_of_surjective (C.pageQuotientHomEquivR A b r h).surjective

/-- The quotient functor `C.pageQuotientFunctor.map` as a `k`-linear map into
`Q.obj A ⟶ Q.obj (C.hullTuple b r)` under `C.PageEndComparison b r`. -/
def pageQuotientMapLinear (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) :
    let := C.pageQuotientHomKModule A b r h
    (A ⟶ C.hullTuple b r) →ₗ[k]
      (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
  let := C.pageQuotientHomKModule A b r h
  { toFun := fun x => C.pageQuotientFunctor.map x
    map_add' := fun _ _ => C.pageQuotientFunctor.map_add
    map_smul' := fun c x => by
      let : Module (weightZeroSubring loops) (A ⟶ C.hullTuple b r) :=
        Module.compHom (A ⟶ C.hullTuple b r) (C.pageQuotientTargetAction A b r)
      let : Module (weightZeroSubring loops)
          (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
        Module.compHom _ (C.pageQuotientTargetActionQ A b r)
      let mkL := LocalizedModule.mkLinearMap (weightZeroTests loops) (A ⟶ C.hullTuple b r)
      have := C.pageQuotientMapR_isLocalizedModule A b r h
      have he1 (y : A ⟶ C.hullTuple b r) :
          C.pageQuotientHomEquivR A b r h (LocalizedModule.mk y 1) =
            C.pageQuotientFunctor.map y :=
        IsLocalizedModule.iso_mk_one (weightZeroTests loops) (C.pageQuotientMapR A b r) y
      rw [← he1 (c • x), ← he1 x]
      change C.pageQuotientHomEquivR A b r h (LocalizedModule.mk (c • x) 1) =
        C.pageQuotientHomEquivR A b r h
          (IsLocalizedModule.map (weightZeroTests loops) mkL mkL _
            ((C.pageQuotientHomEquivR A b r h).symm
              (C.pageQuotientHomEquivR A b r h (LocalizedModule.mk x 1))))
      rw [LinearEquiv.symm_apply_apply, PageFractionMap.isLocalizedModule_map_mk]
      rfl }

/-- The `Type 0` small model of `C.pageQuotientMapLinear A b r h`, landing in
`Shrink.{0} (Q.obj A ⟶ Q.obj (C.hullTuple b r))`. -/
def pageQuotientMapLinearSmall (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) :
    have := C.pageQuotientHomSmall A b r h
    let := C.pageQuotientHomKModule A b r h
    (A ⟶ C.hullTuple b r) →ₗ[k]
      Shrink.{0} (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
  have := C.pageQuotientHomSmall A b r h
  let := C.pageQuotientHomKModule A b r h
  (Shrink.linearEquiv k _).symm.toLinearMap.comp (C.pageQuotientMapLinear A b r h)

private theorem pageQuotientHomKModule_smul_postcomp (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) (c : k) (q : weightZeroSubring loops)
    (g : C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :
    let := C.pageQuotientHomKModule A b r h
    (c • g) ≫ C.pageQuotientFunctor.map (C.weightZeroArrow b r q).asHom =
      c • (g ≫ C.pageQuotientFunctor.map (C.weightZeroArrow b r q).asHom) := by
  let := C.pageQuotientHomKModule A b r h
  let : Module (weightZeroSubring loops) (A ⟶ C.hullTuple b r) :=
    Module.compHom (A ⟶ C.hullTuple b r) (C.pageQuotientTargetAction A b r)
  let : Module (weightZeroSubring loops)
      (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
    Module.compHom _ (C.pageQuotientTargetActionQ A b r)
  let mkL := LocalizedModule.mkLinearMap (weightZeroTests loops) (A ⟶ C.hullTuple b r)
  let e := C.pageQuotientHomEquivR A b r h
  obtain ⟨u, rfl⟩ := e.surjective g
  induction u using LocalizedModule.induction_on with
  | h y t =>
    have hsmul_q (z : LocalizedModule (weightZeroTests loops) (A ⟶ C.hullTuple b r)) :
        e (q • z) = e z ≫ C.pageQuotientFunctor.map (C.weightZeroArrow b r q).asHom :=
      (e.map_smul q z).trans rfl
    change e (IsLocalizedModule.map (weightZeroTests loops) mkL mkL _
        (e.symm (e (LocalizedModule.mk y t)))) ≫
        C.pageQuotientFunctor.map (C.weightZeroArrow b r q).asHom =
      e (IsLocalizedModule.map (weightZeroTests loops) mkL mkL _
        (e.symm (e (LocalizedModule.mk y t) ≫
          C.pageQuotientFunctor.map (C.weightZeroArrow b r q).asHom)))
    rw [e.symm_apply_apply, ← hsmul_q, ← hsmul_q, e.symm_apply_apply,
      PageFractionMap.isLocalizedModule_map_mk, LocalizedModule.smul'_mk,
      LocalizedModule.smul'_mk, PageFractionMap.isLocalizedModule_map_mk]
    congr 2
    exact Linear.smul_comp _ _ _ c y (C.weightZeroArrow b r q).asHom

/-- **Converse bridge (target side)**: under `C.PageEndComparison b r`, the
completed page quotient functor `C.pageQuotientFunctor` induces a genuine
`PageFractionMap (weightZeroTests loops)` on `A ⟶ C.hullTuple b r` (landing in
the canonical `Type 0` small model `Shrink.{0} (Q.obj A ⟶ Q.obj (C.hullTuple b r))`)
for every finite twisted complex `A : C.tupleHull` (F 3151–3177). -/
def pageQuotientTargetFractionMap (A : C.tupleHull) (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) :
    have := C.pageQuotientHomSmall A b r h
    let := C.pageQuotientHomKModule A b r h
    PageFractionMap (weightZeroTests loops) (C.pageQuotientMapLinearSmall A b r h) := by
  have := C.pageQuotientHomSmall A b r h
  let := C.pageQuotientHomKModule A b r h
  let Q := C.pageQuotientFunctor
  let B := C.hullTuple b r
  let eS : Shrink.{0} (Q.obj A ⟶ Q.obj B) ≃ₗ[k] (Q.obj A ⟶ Q.obj B) := Shrink.linearEquiv k _
  let baseQ : weightZeroSubring loops →+* Module.End k (Shrink.{0} (Q.obj A ⟶ Q.obj B)) :=
    { toFun := fun p =>
        { toFun := fun f => eS.symm (eS f ≫ Q.map (C.weightZeroArrow b r p).asHom)
          map_add' := fun f g => by
            rw [map_add, Preadditive.add_comp, map_add]
          map_smul' := fun c f => by
            rw [map_smul, RingHom.id_apply, C.pageQuotientHomKModule_smul_postcomp A b r h c p,
              map_smul] }
      map_one' := LinearMap.ext fun f => by
        change eS.symm (eS f ≫ Q.map (C.weightZeroArrow b r 1).asHom) = f
        rw [(C.weightZeroArrow b r).map_one, End.one_asHom, Q.map_id, Category.comp_id,
          eS.symm_apply_apply]
      map_mul' := fun p q => LinearMap.ext fun f => by
        change eS.symm (eS f ≫ Q.map (C.weightZeroArrow b r (p * q)).asHom) =
          eS.symm (eS (eS.symm (eS f ≫ Q.map (C.weightZeroArrow b r q).asHom)) ≫
            Q.map (C.weightZeroArrow b r p).asHom)
        rw [eS.apply_symm_apply, (C.weightZeroArrow b r).map_mul, End.mul_asHom, Q.map_comp,
          Category.assoc]
      map_zero' := LinearMap.ext fun f => by
        change eS.symm (eS f ≫ Q.map (C.weightZeroArrow b r 0).asHom) = 0
        rw [(C.weightZeroArrow b r).map_zero, End.zero_asHom, Q.map_zero, comp_zero, map_zero]
      map_add' := fun p q => LinearMap.ext fun f => by
        change eS.symm (eS f ≫ Q.map (C.weightZeroArrow b r (p + q)).asHom) =
          eS.symm (eS f ≫ Q.map (C.weightZeroArrow b r p).asHom) +
            eS.symm (eS f ≫ Q.map (C.weightZeroArrow b r q).asHom)
        rw [(C.weightZeroArrow b r).map_add, End.add_asHom, Q.map_add, Preadditive.comp_add,
          map_add] }
  let unitAt (d : weightZeroTests loops) :
      (Module.End k (Shrink.{0} (Q.obj A ⟶ Q.obj B)))ˣ :=
    have := C.denominatorArrow_isIso b r (weightZeroTestsEquiv loops d)
    have hIsoW : IsIso (Q.map (C.weightZeroArrow b r d.val).asHom) := by
      rw [C.weightZeroArrow_test]; infer_instance
    { val := baseQ d.val
      inv :=
        { toFun := fun f => eS.symm (eS f ≫ inv (Q.map (C.weightZeroArrow b r d.val).asHom))
          map_add' := fun f g => by rw [map_add, Preadditive.add_comp, map_add]
          map_smul' := fun c f => by
            apply eS.injective
            rw [map_smul, RingHom.id_apply, eS.apply_symm_apply, map_smul, eS.apply_symm_apply]
            apply (cancel_mono (Q.map (C.weightZeroArrow b r d.val).asHom)).mp
            rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id,
              C.pageQuotientHomKModule_smul_postcomp A b r h c d.val,
              Category.assoc, IsIso.inv_hom_id, Category.comp_id] }
      val_inv := LinearMap.ext fun f => by
        change eS.symm (eS (eS.symm (eS f ≫ inv (Q.map (C.weightZeroArrow b r d.val).asHom))) ≫
          Q.map (C.weightZeroArrow b r d.val).asHom) = f
        rw [eS.apply_symm_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
          eS.symm_apply_apply]
      inv_val := LinearMap.ext fun f => by
        change eS.symm (eS (eS.symm (eS f ≫ Q.map (C.weightZeroArrow b r d.val).asHom)) ≫
          inv (Q.map (C.weightZeroArrow b r d.val).asHom)) = f
        rw [eS.apply_symm_apply, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
          eS.symm_apply_apply] }
  let fD : weightZeroTests loops →* (Module.End k (Shrink.{0} (Q.obj A ⟶ Q.obj B)))ˣ :=
    { toFun := unitAt
      map_one' := Units.ext (by simp [unitAt])
      map_mul' := fun _ _ => Units.ext (by simp [unitAt]) }
  let fracQ :
      Localization (weightZeroTests loops) →+* Module.End k (Shrink.{0} (Q.obj A ⟶ Q.obj B)) :=
    OreLocalization.universalHom baseQ fD (fun _ => rfl)
  have hfrac_alg (p : weightZeroSubring loops) (f : Shrink.{0} (Q.obj A ⟶ Q.obj B)) :
      fracQ (algebraMap _ _ p) f = eS.symm (eS f ≫ Q.map (C.weightZeroArrow b r p).asHom) := by
    have hnum : algebraMap (weightZeroSubring loops) (Localization (weightZeroTests loops)) p =
        OreLocalization.numeratorHom p := rfl
    rw [hnum, OreLocalization.universalHom_commutes]
    rfl
  have ht := C.pageQuotient_targetPolynomialFractions A b r h
  refine
    { ordinaryAction := C.pageQuotientTargetAction A b r
      fractionAction := fracQ
      commute := fun p x => by
        rw [hfrac_alg]
        change eS.symm (eS (eS.symm (Q.map x)) ≫ Q.map (C.weightZeroArrow b r p).asHom) =
          eS.symm (Q.map (x ≫ (C.weightZeroArrow b r p).asHom))
        rw [eS.apply_symm_apply, Q.map_comp]
      clearDenominator := fun f => by
        obtain ⟨d, x, hx⟩ := ht.1 (eS f)
        refine ⟨(weightZeroTestsEquiv loops).symm d, x, ?_⟩
        rw [hfrac_alg, C.weightZeroArrow_test, MulEquiv.apply_symm_apply, hx]
        rfl
      torsion := fun x => by
        have hzero : C.pageQuotientMapLinearSmall A b r h x = 0 ↔ Q.map x = 0 := by
          change eS.symm (Q.map x) = 0 ↔ Q.map x = 0
          exact eS.symm.map_eq_zero_iff
        have hq0 : Q.map x = 0 ↔ ∃ d : Tests, x ≫ (C.denominatorArrow b r d).asHom = 0 := by
          simpa only [C.pageQuotientFunctor.map_zero, zero_comp] using ht.2 x 0
        refine hzero.trans (hq0.trans ?_)
        constructor
        · rintro ⟨d, hd⟩
          refine ⟨(weightZeroTestsEquiv loops).symm d, ?_⟩
          change x ≫ (C.weightZeroArrow b r _).asHom = 0
          rw [C.weightZeroArrow_test, MulEquiv.apply_symm_apply]
          exact hd
        · rintro ⟨d, hd⟩
          refine ⟨weightZeroTestsEquiv loops d, ?_⟩
          have hd' : x ≫ (C.weightZeroArrow b r d.val).asHom = 0 := hd
          rw [C.weightZeroArrow_test] at hd'
          exact hd' }

/-! ### Wiring `PageQuotientFaithfulness` and `PageEndComparisonWiring` -/

/-- Under `C.PageEndComparison b r` alone, `C.geometricQuotientComparison` is
bijective on all shifted morphisms `Q.obj (C.hullTuple a q) ⟶ (Q.obj (C.hullTuple b r))⟦j⟧`,
discharging target kernel torsion and target clearing from `C.targetFractions`
(F 3151–3179, X 1998–2024). -/
theorem geometricQuotientComparison_bijective_shifted (a b : S.Tuple) (q r j : ℤ)
    (h : C.PageEndComparison b r) :
    Function.Bijective (C.geometricQuotientComparison.map :
      (C.pageQuotientFunctor.obj (C.hullTuple a q) ⟶
        (C.pageQuotientFunctor.obj (C.hullTuple b r))⟦j⟧) →
      (C.geometricQuotientComparison.obj (C.pageQuotientFunctor.obj (C.hullTuple a q)) ⟶
        C.geometricQuotientComparison.obj ((C.pageQuotientFunctor.obj (C.hullTuple b r))⟦j⟧))) :=
  (C.geometricQuotientComparison_shifted_bijective_iff a b q r j h).2
    ⟨fun x hx => (C.perverseFiniteFunctor_target_ker_torsion a b q r (-j) x).mp hx,
      fun g => C.perverseFiniteFunctor_target_clear a b q r (-j) g⟩

/-- Under `C.PageEndComparison b r`, `C.geometricQuotientComparison` is bijective
on `Q.obj A ⟶ Q.obj (C.hullTuple b r)` for every object `A` in the thick
triangulated envelope `C.hullTupleObjects.triangEnvelope` (F 3151–3179). -/
theorem geometricQuotientComparison_bijective_of_hullTriangEnvelope (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) {A : C.tupleHull}
    (hA : C.hullTupleObjects.triangEnvelope A) :
    Function.Bijective (C.geometricQuotientComparison.map :
      (C.pageQuotientFunctor.obj A ⟶ C.pageQuotientFunctor.obj (C.hullTuple b r)) →
      (C.geometricQuotientComparison.obj (C.pageQuotientFunctor.obj A) ⟶
        C.geometricQuotientComparison.obj (C.pageQuotientFunctor.obj (C.hullTuple b r)))) :=
  (C.geometricQuotientComparison_bijective_iff A b r h).2
    ⟨fun x hx => (C.perverseFiniteFunctor_target_ker_torsion_triangEnvelope b r hA x).mp hx,
      fun g => C.perverseFiniteFunctor_target_clear_triangEnvelope b r hA g⟩

/-- Under `C.PageEndComparison b r`, `C.loc.perverseFiniteFunctor` is a
universal target localization on `A ⟶ C.hullTuple b r` for every
`A ∈ C.hullTupleObjects.triangEnvelope` (F 3151–3179). -/
theorem geometricQuotientComparison_universal_target_localization_of_hullTriangEnvelope
    (b : S.Tuple) (r : ℤ) (h : C.PageEndComparison b r) {A : C.tupleHull}
    (hA : C.hullTupleObjects.triangEnvelope A) :
    C.isUniversalTargetLocalization A b r :=
  (C.geometricQuotientComparison_bijective_iff_universal_target_localization A b r h).1
    (C.geometricQuotientComparison_bijective_of_hullTriangEnvelope b r h hA)

/-- **Thick-envelope full faithfulness from `PageEndComparison` alone**: given
`∀ b r, C.PageEndComparison b r`, `C.geometricQuotientComparison` is bijective
on all morphisms between objects in `C.hullTupleQuotientObjects.triangEnvelope`
(F 3151–3179, X 1998–2024). -/
theorem geometricQuotientComparison_bijective_triangEnvelope
    (hEnd : ∀ (b : S.Tuple) (r : ℤ), C.PageEndComparison b r)
    {X Y : completedQuotient C.denominatorCones}
    (hX : C.hullTupleQuotientObjects.triangEnvelope X)
    (hY : C.hullTupleQuotientObjects.triangEnvelope Y) :
    Function.Bijective (C.geometricQuotientComparison.map : (X ⟶ Y) →
      (C.geometricQuotientComparison.obj X ⟶ C.geometricQuotientComparison.obj Y)) :=
  C.geometricQuotientComparison_bijective_of_triangEnvelope
    (fun a b q r j => C.geometricQuotientComparison_bijective_shifted a b q r j (hEnd b r))
    hX hY

/-- **Thick-envelope reflection of isomorphisms from `PageEndComparison` alone**:
given `∀ b r, C.PageEndComparison b r`, `C.geometricQuotientComparison` reflects
isomorphisms on `C.hullTupleQuotientObjects.triangEnvelope`
(F 3151–3179, X 1998–2024). -/
theorem geometricQuotientComparison_reflectsIso_triangEnvelope
    (hEnd : ∀ (b : S.Tuple) (r : ℤ), C.PageEndComparison b r)
    {X Y : completedQuotient C.denominatorCones}
    (hX : C.hullTupleQuotientObjects.triangEnvelope X)
    (hY : C.hullTupleQuotientObjects.triangEnvelope Y) (f : X ⟶ Y) :
    IsIso (C.geometricQuotientComparison.map f) ↔ IsIso f :=
  C.geometricQuotientComparison_reflectsIso_of_triangEnvelope
    (fun a b q r j => C.geometricQuotientComparison_bijective_shifted a b q r j (hEnd b r))
    hX hY f

/-- Full faithfulness on the thick triangulated subcategory, given `C : PageLocalization` and
single-variable local nilpotence `h` of `ordinaryEndDifference` (F 3155–3179, X 1998–2024). -/
theorem geometricQuotientComparison_bijective_triangEnvelope_of_variables
    (h : ∀ (a b : S.Tuple) (i : loops.Words × ℤ) x,
      ∃ n : ℕ, (C.ordinaryEndDifference a b (X i) ^ n) x = 0)
    {X Y : completedQuotient C.denominatorCones}
    (hX : C.hullTupleQuotientObjects.triangEnvelope X)
    (hY : C.hullTupleQuotientObjects.triangEnvelope Y) :
    Function.Bijective (C.geometricQuotientComparison.map : (X ⟶ Y) →
      (C.geometricQuotientComparison.obj X ⟶ C.geometricQuotientComparison.obj Y)) :=
  C.geometricQuotientComparison_bijective_triangEnvelope
    (fun b r => C.pageEndComparison_of_variables b r (fun a => h a b)) hX hY

/-- Full faithfulness on the thick triangulated subcategory, given `C : PageLocalization` and
single-variable local nilpotence `h` on non-contractible loops (F 3155–3179, X 1998–2024). -/
theorem geometricQuotientComparison_bijective_triangEnvelope_of_nonIdentity_variables
    (h : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∀ x, ∃ m : ℕ, (C.ordinaryEndDifference a b (X (w, n)) ^ m) x = 0)
    {X Y : completedQuotient C.denominatorCones}
    (hX : C.hullTupleQuotientObjects.triangEnvelope X)
    (hY : C.hullTupleQuotientObjects.triangEnvelope Y) :
    Function.Bijective (C.geometricQuotientComparison.map : (X ⟶ Y) →
      (C.geometricQuotientComparison.obj X ⟶ C.geometricQuotientComparison.obj Y)) :=
  C.geometricQuotientComparison_bijective_triangEnvelope
    (fun b r => C.pageEndComparison_of_nonIdentity_variables b r (fun a => h a b)) hX hY

/-- Reflection of isomorphisms on the thick triangulated subcategory, given `C : PageLocalization`
and single-variable local nilpotence `h` on non-contractible loops (F 3155–3179, X 1998–2024). -/
theorem geometricQuotientComparison_reflectsIso_triangEnvelope_of_nonIdentity_variables
    (h : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∀ x, ∃ m : ℕ, (C.ordinaryEndDifference a b (X (w, n)) ^ m) x = 0)
    {X Y : completedQuotient C.denominatorCones}
    (hX : C.hullTupleQuotientObjects.triangEnvelope X)
    (hY : C.hullTupleQuotientObjects.triangEnvelope Y) (f : X ⟶ Y) :
    IsIso (C.geometricQuotientComparison.map f) ↔ IsIso f :=
  C.geometricQuotientComparison_reflectsIso_triangEnvelope
    (fun b r => C.pageEndComparison_of_nonIdentity_variables b r (fun a => h a b)) hX hY f

/-- Full faithfulness on the thick triangulated subcategory, given `C : PageLocalization`, tensor
presentations (`presentation`), and single-face local nilpotence on non-contractible loops
(F 3155–3179, X 1998–2024). -/
theorem geometricQuotientComparison_bijective_triangEnvelope_of_face
    (presentation : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V)
        (placeHom : ((S.pageMarking.face w.1).C.Hom (pageEntry a w.1) (pageEntry b w.1)).H ⊗[k] V
          →ₗ[k] (C.ordinary.Hom (C.tuple a) (C.tuple b)).H),
        Function.Surjective placeHom ∧
        (∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
          ((C.reading b w).coeff n) y ⊗ₜ[k] z) =
            (C.ordinary.comp _ _ _).mapH₂ (C.ordinaryCoeff b (w, n)) (placeHom (y ⊗ₜ[k] z))) ∧
        (∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
          y ((C.reading a w).coeff n) ⊗ₜ[k] z) =
            (C.ordinary.comp _ _ _).mapH₂ (placeHom (y ⊗ₜ[k] z)) (C.ordinaryCoeff a (w, n))))
    (faceSlide : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∀ y, ∃ m : ℕ, ((C.faceEndDifference a b w n) ^ m) y = 0)
    {X Y : completedQuotient C.denominatorCones}
    (hX : C.hullTupleQuotientObjects.triangEnvelope X)
    (hY : C.hullTupleQuotientObjects.triangEnvelope Y) :
    Function.Bijective (C.geometricQuotientComparison.map : (X ⟶ Y) →
      (C.geometricQuotientComparison.obj X ⟶ C.geometricQuotientComparison.obj Y)) :=
  C.geometricQuotientComparison_bijective_triangEnvelope
    (fun b r =>
      C.pageEndComparison_of_face b r (fun a => presentation a b) (fun a => faceSlide a b))
    hX hY

/-- Reflection of isomorphisms on the thick triangulated subcategory, given `C : PageLocalization`,
tensor presentations (`presentation`), and single-face local nilpotence
(F 3155–3179, X 1998–2024). -/
theorem geometricQuotientComparison_reflectsIso_triangEnvelope_of_face
    (presentation : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V)
        (placeHom : ((S.pageMarking.face w.1).C.Hom (pageEntry a w.1) (pageEntry b w.1)).H ⊗[k] V
          →ₗ[k] (C.ordinary.Hom (C.tuple a) (C.tuple b)).H),
        Function.Surjective placeHom ∧
        (∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
          ((C.reading b w).coeff n) y ⊗ₜ[k] z) =
            (C.ordinary.comp _ _ _).mapH₂ (C.ordinaryCoeff b (w, n)) (placeHom (y ⊗ₜ[k] z))) ∧
        (∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
          y ((C.reading a w).coeff n) ⊗ₜ[k] z) =
            (C.ordinary.comp _ _ _).mapH₂ (placeHom (y ⊗ₜ[k] z)) (C.ordinaryCoeff a (w, n))))
    (faceSlide : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∀ y, ∃ m : ℕ, ((C.faceEndDifference a b w n) ^ m) y = 0)
    {X Y : completedQuotient C.denominatorCones}
    (hX : C.hullTupleQuotientObjects.triangEnvelope X)
    (hY : C.hullTupleQuotientObjects.triangEnvelope Y) (f : X ⟶ Y) :
    IsIso (C.geometricQuotientComparison.map f) ↔ IsIso f :=
  C.geometricQuotientComparison_reflectsIso_triangEnvelope
    (fun b r =>
      C.pageEndComparison_of_face b r (fun a => presentation a b) (fun a => faceSlide a b))
    hX hY f

/-! ### Endomorphism ring equivalence and universal ring localization -/

/-- Ring isomorphism identifying the completed page quotient endomorphism ring
`End (Q.obj (C.hullTuple b r))` with the geometric endomorphism ring
`End (F.obj (C.hullTuple b r))`, constructed directly from `C.PageEndComparison b r`
(F 3151–3179). -/
def pageComparisonEndEquiv (b : S.Tuple) (r : ℤ) (h : C.PageEndComparison b r) :
    End (C.pageQuotientFunctor.obj (C.hullTuple b r)) ≃+*
      End (C.loc.perverseFiniteFunctor.obj (C.hullTuple b r)) :=
  C.geometricComparisonEndEquiv b r
    (C.geometricQuotientComparison_bijective_of_hullTriangEnvelope b r h
      (ObjectProperty.le_triangEnvelope C.hullTupleObjects (C.hullTuple b r) ⟨b, r, rfl⟩))

/-- `k`-linear localization equivalence identifying `LocalizedModule (weightZeroTests loops)`
of the ordinary endomorphism algebra `End (C.hullTuple b r)` with the completed
page quotient endomorphism algebra `End (Q.obj (C.hullTuple b r))` (F 3151–3179). -/
def pageQuotientEndLocalizedEquiv (b : S.Tuple) (r : ℤ) (h : C.PageEndComparison b r) :
    let : Module (weightZeroSubring loops) (C.hullTuple b r ⟶ C.hullTuple b r) :=
      Module.compHom (C.hullTuple b r ⟶ C.hullTuple b r)
        (C.pageQuotientTargetAction (C.hullTuple b r) b r)
    let : Module k (LocalizedModule (weightZeroTests loops)
        (C.hullTuple b r ⟶ C.hullTuple b r)) :=
      C.pageQuotientLocalizedKModule (C.hullTuple b r) b r
    let := C.pageQuotientHomKModule (C.hullTuple b r) b r h
    LocalizedModule (weightZeroTests loops) (C.hullTuple b r ⟶ C.hullTuple b r) ≃ₗ[k]
      (C.pageQuotientFunctor.obj (C.hullTuple b r) ⟶
        C.pageQuotientFunctor.obj (C.hullTuple b r)) :=
  C.pageQuotientHomLocalizedEquiv (C.hullTuple b r) b r h

/-- **Universal property of noncommutative ring localization**: under
`C.PageEndComparison b r`, every ring homomorphism `ψ : End (C.hullTuple b r) →+* T`
inverting every `C.denominatorArrow b r d` factors uniquely through
`End (Q.obj (C.hullTuple b r))` (and hence through `End (F.obj (C.hullTuple b r))`
via `C.pageComparisonEndEquiv b r h`) (F 3151–3179). -/
theorem pageEnd_universal_ring_localization (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) {T : Type*} [Ring T]
    (ψ : End (C.hullTuple b r) →+* T)
    (hUnit : ∀ d : Tests, IsUnit (ψ (C.denominatorArrow b r d))) :
    ∃! Ψ : End (C.pageQuotientFunctor.obj (C.hullTuple b r)) →+* T,
      ∀ x : End (C.hullTuple b r),
        Ψ (End.of (C.pageQuotientFunctor.map x.asHom)) = ψ x := by
  let Q := C.pageQuotientFunctor
  let B := C.hullTuple b r
  have hp := C.pageQuotient_polynomialFractions b b r r h
  have hcomp_d (d₁ d₂ : Tests) :
      C.denominatorArrow b r d₁ * C.denominatorArrow b r d₂ =
        C.denominatorArrow b r (d₁ * d₂) := (map_mul (C.denominatorAction b r) d₁ d₂).symm
  let hunitInv (d : Tests) : T := ↑(hUnit d).unit⁻¹
  have hmul_inv (d : Tests) : ψ (C.denominatorArrow b r d) * hunitInv d = 1 :=
    (hUnit d).mul_val_inv
  have hinv_mul (d : Tests) : hunitInv d * ψ (C.denominatorArrow b r d) = 1 :=
    (hUnit d).val_inv_mul
  have hinv_prod (d₁ d₂ : Tests) : hunitInv (d₁ * d₂) = hunitInv d₂ * hunitInv d₁ := by
    apply (hUnit (d₁ * d₂)).mul_left_cancel
    rw [hmul_inv, ← hcomp_d, ψ.map_mul, mul_assoc,
      ← mul_assoc (ψ (C.denominatorArrow b r d₂)), hmul_inv, one_mul, hmul_inv]
  have hcommInv (d₁ d₂ : Tests) : hunitInv d₁ * hunitInv d₂ = hunitInv d₂ * hunitInv d₁ := by
    rw [← hinv_prod d₂ d₁, mul_comm d₂ d₁, hinv_prod d₁ d₂]
  have hwell (f : End (Q.obj B)) (d₁ d₂ : Tests) (x₁ x₂ : End B)
      (h₁ : f.asHom ≫ Q.map (C.denominatorArrow b r d₁).asHom = Q.map x₁.asHom)
      (h₂ : f.asHom ≫ Q.map (C.denominatorArrow b r d₂).asHom = Q.map x₂.asHom) :
      hunitInv d₁ * ψ x₁ = hunitInv d₂ * ψ x₂ := by
    have hqeq : Q.map (x₁.asHom ≫ (C.denominatorArrow b r d₂).asHom) =
        Q.map (x₂.asHom ≫ (C.denominatorArrow b r d₁).asHom) := by
      rw [Q.map_comp, Q.map_comp, ← h₁, ← h₂, Category.assoc, Category.assoc,
        ← Q.map_comp, ← Q.map_comp]
      have hcomm : (C.denominatorArrow b r d₁).asHom ≫ (C.denominatorArrow b r d₂).asHom =
          (C.denominatorArrow b r d₂).asHom ≫ (C.denominatorArrow b r d₁).asHom := by
        have h12 : C.denominatorArrow b r d₂ * C.denominatorArrow b r d₁ =
            C.denominatorArrow b r d₁ * C.denominatorArrow b r d₂ := by
          rw [hcomp_d, hcomp_d, mul_comm d₂ d₁]
        exact congrArg End.asHom h12
      rw [hcomm]
    obtain ⟨t, ht⟩ := (hp.2 _ _).1.mp hqeq
    have ht_end : C.denominatorArrow b r t * (C.denominatorArrow b r d₂ * x₁) =
        C.denominatorArrow b r t * (C.denominatorArrow b r d₁ * x₂) :=
      End.ext (by simpa only [End.mul_asHom, Category.assoc] using ht)
    have hψ := congrArg ψ ht_end
    simp only [ψ.map_mul] at hψ
    have hcancel := congrArg (hunitInv t * ·) hψ
    simp only [← mul_assoc, hinv_mul, one_mul] at hcancel
    calc
      hunitInv d₁ * ψ x₁
          = hunitInv d₁ * (hunitInv d₂ * (ψ (C.denominatorArrow b r d₂) * ψ x₁)) := by
            rw [← mul_assoc (hunitInv d₂), hinv_mul, one_mul]
      _ = hunitInv d₁ * (hunitInv d₂ * (ψ (C.denominatorArrow b r d₁) * ψ x₂)) := by
            rw [hcancel]
      _ = (hunitInv d₁ * hunitInv d₂ * ψ (C.denominatorArrow b r d₁)) * ψ x₂ := by
            simp only [mul_assoc]
      _ = hunitInv d₂ * ψ x₂ := by
            rw [hcommInv d₁ d₂, mul_assoc (hunitInv d₂), hinv_mul, mul_one]
  let raw (f : End (Q.obj B)) : T :=
    let hf := (hp.1 f.asHom).1
    hunitInv hf.choose * ψ (End.of hf.choose_spec.choose)
  have hraw (f : End (Q.obj B)) (d : Tests) (x : End B)
      (hx : f.asHom ≫ Q.map (C.denominatorArrow b r d).asHom = Q.map x.asHom) :
      raw f = hunitInv d * ψ x :=
    hwell f _ d (End.of (hp.1 f.asHom).1.choose_spec.choose) x
      (hp.1 f.asHom).1.choose_spec.choose_spec hx
  let Ψ : End (Q.obj B) →+* T :=
    { toFun := raw
      map_one' := by
        have hd1 : C.denominatorArrow b r 1 = 1 := map_one (C.denominatorAction b r)
        have h1q : (1 : End (Q.obj B)).asHom ≫ Q.map (C.denominatorArrow b r 1).asHom =
            Q.map (1 : End B).asHom := by
          change 𝟙 (Q.obj B) ≫ Q.map (C.denominatorArrow b r 1).asHom = Q.map (𝟙 B)
          rw [hd1, End.one_asHom, Category.id_comp]
        rw [hraw 1 1 1 h1q, ψ.map_one, mul_one]
        have h1 := hinv_mul 1
        rw [hd1, ψ.map_one, mul_one] at h1
        exact h1
      map_zero' := by
        rw [hraw 0 1 0 (by simp only [End.zero_asHom, Q.map_zero, zero_comp]),
          ψ.map_zero, mul_zero]
      map_add' := fun f g => by
        obtain ⟨d₁, x₁, hx₁⟩ := (hp.1 f.asHom).1
        obtain ⟨d₂, x₂, hx₂⟩ := (hp.1 g.asHom).1
        have hfg : (f + g).asHom ≫ Q.map (C.denominatorArrow b r (d₁ * d₂)).asHom =
            Q.map (End.of (x₁ ≫ (C.denominatorArrow b r d₂).asHom +
              x₂ ≫ (C.denominatorArrow b r d₁).asHom)).asHom := by
          have hmul₁ : (C.denominatorArrow b r (d₁ * d₂)).asHom =
              (C.denominatorArrow b r d₁).asHom ≫ (C.denominatorArrow b r d₂).asHom := by
            have := congrArg End.asHom (hcomp_d d₂ d₁)
            rw [mul_comm d₂ d₁] at this
            exact this.symm
          have hmul₂ : (C.denominatorArrow b r (d₁ * d₂)).asHom =
              (C.denominatorArrow b r d₂).asHom ≫ (C.denominatorArrow b r d₁).asHom := by
            have := congrArg End.asHom (hcomp_d d₁ d₂)
            exact this.symm
          change (f.asHom + g.asHom) ≫ Q.map (C.denominatorArrow b r (d₁ * d₂)).asHom = _
          rw [Preadditive.add_comp, Q.map_add]
          congr 1
          · rw [hmul₁, Q.map_comp, ← Category.assoc, hx₁, ← Q.map_comp]
          · rw [hmul₂, Q.map_comp, ← Category.assoc, hx₂, ← Q.map_comp]
        rw [hraw (f + g) (d₁ * d₂) _ hfg, hraw f d₁ (End.of x₁) hx₁, hraw g d₂ (End.of x₂) hx₂]
        have hsum : End.of (x₁ ≫ (C.denominatorArrow b r d₂).asHom +
            x₂ ≫ (C.denominatorArrow b r d₁).asHom) =
            C.denominatorArrow b r d₂ * End.of x₁ + C.denominatorArrow b r d₁ * End.of x₂ :=
          End.ext rfl
        rw [hsum, ψ.map_add, ψ.map_mul, ψ.map_mul, mul_add]
        congr 1
        · rw [hinv_prod d₁ d₂, hcommInv d₂ d₁, mul_assoc, ← mul_assoc (hunitInv d₂),
            hinv_mul, one_mul]
        · rw [hinv_prod d₁ d₂, mul_assoc, ← mul_assoc (hunitInv d₁), hinv_mul, one_mul]
      map_mul' := fun f g => by
        obtain ⟨d₂, x₂, hx₂⟩ := (hp.1 g.asHom).1
        have := C.denominatorArrow_isIso b r d₂
        have hg_inv : g.asHom = Q.map x₂ ≫ inv (Q.map (C.denominatorArrow b r d₂).asHom) := by
          apply (cancel_mono (Q.map (C.denominatorArrow b r d₂).asHom)).mp
          rw [hx₂, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        obtain ⟨s, y, hy⟩ := (hp.1 (inv (Q.map (C.denominatorArrow b r d₂).asHom) ≫ f.asHom)).1
        have hfg : (f * g).asHom ≫ Q.map (C.denominatorArrow b r s).asHom =
            Q.map (End.of (x₂ ≫ y)).asHom := by
          change (g.asHom ≫ f.asHom) ≫ Q.map (C.denominatorArrow b r s).asHom = Q.map (x₂ ≫ y)
          rw [hg_inv, Category.assoc, Category.assoc, Q.map_comp]
          have hy' : inv (Q.map (C.denominatorArrow b r d₂).asHom) ≫ f.asHom ≫
              Q.map (C.denominatorArrow b r s).asHom = Q.map y := by
            simpa only [Category.assoc] using hy
          rw [hy']
        have hf : f.asHom ≫ Q.map (C.denominatorArrow b r s).asHom =
            Q.map (End.of ((C.denominatorArrow b r d₂).asHom ≫ y)).asHom := by
          change f.asHom ≫ Q.map (C.denominatorArrow b r s).asHom =
            Q.map ((C.denominatorArrow b r d₂).asHom ≫ y)
          rw [Q.map_comp, ← hy, ← Category.assoc, ← Category.assoc, IsIso.hom_inv_id,
            Category.id_comp]
        rw [hraw (f * g) s (End.of (x₂ ≫ y)) hfg,
          hraw f s (End.of ((C.denominatorArrow b r d₂).asHom ≫ y)) hf,
          hraw g d₂ (End.of x₂) hx₂]
        have heq1 : End.of (x₂ ≫ y) = End.of y * End.of x₂ := End.ext rfl
        have heq2 : End.of ((C.denominatorArrow b r d₂).asHom ≫ y) =
            End.of y * C.denominatorArrow b r d₂ := End.ext rfl
        rw [heq1, heq2, map_mul, map_mul]
        calc
          hunitInv s * (ψ (End.of y) * ψ (End.of x₂))
              = (hunitInv s * ψ (End.of y)) *
                  ((ψ (C.denominatorArrow b r d₂) * hunitInv d₂) * ψ (End.of x₂)) := by
                rw [hmul_inv, one_mul, mul_assoc]
          _ = (hunitInv s * (ψ (End.of y) * ψ (C.denominatorArrow b r d₂))) *
                (hunitInv d₂ * ψ (End.of x₂)) := by
                simp only [mul_assoc] }
  refine ⟨Ψ, fun x => ?_, fun Ψ' hΨ' => ?_⟩
  · change raw (End.of (Q.map x.asHom)) = ψ x
    rw [hraw (End.of (Q.map x.asHom)) 1 x (by
      change Q.map x.asHom ≫ Q.map (C.denominatorArrow b r 1).asHom = Q.map x.asHom
      have h1 : C.denominatorArrow b r 1 = 1 := map_one (C.denominatorAction b r)
      rw [h1, End.one_asHom, Q.map_id, Category.comp_id])]
    have hinv1 : hunitInv 1 = 1 := by
      have h1 : C.denominatorArrow b r 1 = 1 := map_one (C.denominatorAction b r)
      have := hinv_mul 1
      rw [h1, map_one, mul_one] at this
      exact this
    rw [hinv1, one_mul]
  · apply RingHom.ext
    intro f
    obtain ⟨d, x, hx⟩ := (hp.1 f.asHom).1
    have hmul_end : End.of (Q.map (C.denominatorArrow b r d).asHom) * f =
        End.of (Q.map x) := End.ext hx
    have h1 := congrArg Ψ' hmul_end
    rw [map_mul, hΨ' (C.denominatorArrow b r d), hΨ' (End.of x)] at h1
    have h2 := congrArg (hunitInv d * ·) h1
    rw [← mul_assoc, hinv_mul, one_mul] at h2
    exact h2.trans (hraw f d (End.of x) hx).symm

/-- Universal property of ring localization for the geometric endomorphism ring
`End (C.loc.perverseFiniteFunctor.obj (C.hullTuple b r))` via
`C.pageComparisonEndEquiv b r h` (F 3151–3179). -/
theorem pageGeometricEnd_universal_ring_localization (b : S.Tuple) (r : ℤ)
    (h : C.PageEndComparison b r) {T : Type*} [Ring T]
    (ψ : End (C.hullTuple b r) →+* T)
    (hUnit : ∀ d : Tests, IsUnit (ψ (C.denominatorArrow b r d))) :
    ∃! Ψ : End (C.loc.perverseFiniteFunctor.obj (C.hullTuple b r)) →+* T,
      ∀ x : End (C.hullTuple b r),
        Ψ (End.of (C.loc.perverseFiniteFunctor.map x.asHom)) = ψ x := by
  let e := C.pageComparisonEndEquiv b r h
  obtain ⟨Ψ₀, hΨ₀, hUniq⟩ := C.pageEnd_universal_ring_localization b r h ψ hUnit
  refine ⟨Ψ₀.comp e.symm.toRingHom, fun x => ?_, fun Ψ' hΨ' => ?_⟩
  · change Ψ₀ (e.symm (End.of (C.loc.perverseFiniteFunctor.map x.asHom))) = ψ x
    have hx : e (End.of (C.pageQuotientFunctor.map x.asHom)) =
        End.of (C.loc.perverseFiniteFunctor.map x.asHom) :=
      C.geometricComparisonEndEquiv_map_quotient b r _ x
    rw [← hx, RingEquiv.symm_apply_apply]
    exact hΨ₀ x
  · have hcomp : Ψ'.comp e.toRingHom = Ψ₀ := hUniq (Ψ'.comp e.toRingHom) fun x => by
      change Ψ' (C.pageComparisonEndEquiv b r h (End.of (C.pageQuotientFunctor.map x.asHom))) = ψ x
      unfold pageComparisonEndEquiv
      rw [C.geometricComparisonEndEquiv_map_quotient b r _ x]
      exact hΨ' x
    apply RingHom.ext
    intro g
    have hg := congrArg (fun φ : End (C.pageQuotientFunctor.obj (C.hullTuple b r)) →+* T =>
      φ (e.symm g)) hcomp
    change Ψ' (e (e.symm g)) = Ψ₀ (e.symm g) at hg
    rwa [RingEquiv.apply_symm_apply] at hg

/-! ### Bundled page localization assembly package -/

/-- Complete triangulated page localization and quotient comparison package for
a marked page sewing `C : DetectionPageSewing S loops lifts` (F 3148–3179,
X 1998–2028). -/
structure PageLocalizationPackage (C : DetectionPageSewing S loops lifts) where
  /-- Local nilpotence comparison on all translated tuples and shifts. -/
  endComparison : ∀ (b : S.Tuple) (r : ℤ), C.PageEndComparison b r
  /-- Target-side `PageFractionMap` on `C.loc.perverseFiniteFunctor` across the
  entire thick triangulated envelope of the translated tuples. -/
  hullTargetFractions : ∀ (b : S.Tuple) (r : ℤ) {A : C.tupleHull},
    C.hullTupleObjects.triangEnvelope A → ∀ j : ℤ,
      PageFractionMap (weightZeroTests loops)
        (C.loc.perverseFiniteFunctor.mapLinearMap (R := k) :
          (A ⟶ (C.hullTuple b r)⟦j⟧) →ₗ[k]
            (C.loc.perverseFiniteFunctor.obj A ⟶
              C.loc.perverseFiniteFunctor.obj ((C.hullTuple b r)⟦j⟧)))
  /-- Full faithfulness of `C.geometricQuotientComparison` on the entire thick
  triangulated envelope of the translated tuples in the completed page quotient. -/
  comparisonBijective : ∀ {X Y : completedQuotient C.denominatorCones},
    C.hullTupleQuotientObjects.triangEnvelope X →
    C.hullTupleQuotientObjects.triangEnvelope Y →
      Function.Bijective (C.geometricQuotientComparison.map : (X ⟶ Y) →
        (C.geometricQuotientComparison.obj X ⟶ C.geometricQuotientComparison.obj Y))
  /-- Reflection of isomorphisms for `C.geometricQuotientComparison` on the
  thick triangulated envelope. -/
  comparisonReflectsIso : ∀ {X Y : completedQuotient C.denominatorCones},
    C.hullTupleQuotientObjects.triangEnvelope X →
    C.hullTupleQuotientObjects.triangEnvelope Y →
    ∀ f : X ⟶ Y, IsIso (C.geometricQuotientComparison.map f) ↔ IsIso f
  /-- Universal target localization of `C.loc.perverseFiniteFunctor` across the
  thick triangulated envelope in `C.tupleHull`. -/
  universalTargetLocalization : ∀ (b : S.Tuple) (r : ℤ) {A : C.tupleHull},
    C.hullTupleObjects.triangEnvelope A → C.isUniversalTargetLocalization A b r
  /-- Ring isomorphism between completed quotient endomorphisms and geometric
  endomorphisms on every translated tuple. -/
  endRingEquiv : ∀ (b : S.Tuple) (r : ℤ),
    End (C.pageQuotientFunctor.obj (C.hullTuple b r)) ≃+*
      End (C.loc.perverseFiniteFunctor.obj (C.hullTuple b r))

/-- Assemble the complete `PageLocalizationPackage` from `PageEndComparison` on
all translated tuples (F 3148–3179, X 1998–2028). -/
def PageLocalizationPackage.ofPageEndComparison
    (hEnd : ∀ (b : S.Tuple) (r : ℤ), C.PageEndComparison b r) :
    PageLocalizationPackage C where
  endComparison := hEnd
  hullTargetFractions := fun b r _ hA j =>
    C.perverseFiniteFunctorTargetFractionMap b r hA j
  comparisonBijective := fun hX hY =>
    C.geometricQuotientComparison_bijective_triangEnvelope hEnd hX hY
  comparisonReflectsIso := fun hX hY f =>
    C.geometricQuotientComparison_reflectsIso_triangEnvelope hEnd hX hY f
  universalTargetLocalization := fun b r _ hA =>
    C.geometricQuotientComparison_universal_target_localization_of_hullTriangEnvelope
      b r (hEnd b r) hA
  endRingEquiv := fun b r => C.pageComparisonEndEquiv b r (hEnd b r)

/-- Assemble the complete `PageLocalizationPackage` directly from
single-variable local nilpotence on non-contractible loops (F 3155–3179,
X 1998–2028). -/
def PageLocalizationPackage.ofNonIdentityVariables
    (h : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∀ x, ∃ m : ℕ, (C.ordinaryEndDifference a b (X (w, n)) ^ m) x = 0) :
    PageLocalizationPackage C :=
  PageLocalizationPackage.ofPageEndComparison C
    (fun b r => C.pageEndComparison_of_nonIdentity_variables b r (fun a => h a b))

/-- Assemble the complete `PageLocalizationPackage` directly from tensor
presentations of ordinary tuple Homs and single-face local nilpotence on
non-contractible loops (F 3155–3179, X 1998–2028). -/
def PageLocalizationPackage.ofFace
    (presentation : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V)
        (placeHom : ((S.pageMarking.face w.1).C.Hom (pageEntry a w.1) (pageEntry b w.1)).H ⊗[k] V
          →ₗ[k] (C.ordinary.Hom (C.tuple a) (C.tuple b)).H),
        Function.Surjective placeHom ∧
        (∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
          ((C.reading b w).coeff n) y ⊗ₜ[k] z) =
            (C.ordinary.comp _ _ _).mapH₂ (C.ordinaryCoeff b (w, n)) (placeHom (y ⊗ₜ[k] z))) ∧
        (∀ y z, placeHom (((S.pageMarking.face w.1).C.comp _ _ _).mapH₂
          y ((C.reading a w).coeff n) ⊗ₜ[k] z) =
            (C.ordinary.comp _ _ _).mapH₂ (placeHom (y ⊗ₜ[k] z)) (C.ordinaryCoeff a (w, n))))
    (faceSlide : ∀ (a b : S.Tuple) (w : loops.Words) (n : ℤ), KnotBar.pathClass w.2.val ≠ 1 →
      ∀ y, ∃ m : ℕ, ((C.faceEndDifference a b w n) ^ m) y = 0) :
    PageLocalizationPackage C :=
  PageLocalizationPackage.ofPageEndComparison C
    (fun b r =>
      C.pageEndComparison_of_face b r (fun a => presentation a b) (fun a => faceSlide a b))

end DetectionPageSewing

end ExoticS4
