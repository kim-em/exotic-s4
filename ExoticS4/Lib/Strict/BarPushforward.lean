/-
Chain-map combinators, external module/bimodule tensor products, total bar tails, and strict
functorial pushforwards of bar complexes for Route S K.9.
Blueprint-F 5.3 (K.9); F l.205-266, 427-438; X l.253-258, 1752-1756, 5857-5864.
-/
module

public import ExoticS4.Lib.Strict.DGBicat

/-!
# External module tensors, total bar tails, and functorial bar pushforwards

This file provides the non-shuffle bar infrastructure for glued dg categories:
- `GComplex.Hom` combinators (`add`, `shiftMap`, `sumInclHom`, `sumLiftHom`,
  `tensorSumLeftHom`, `tensorSumRightHom`);
- external tensor products `RightModule.boxtimes` and `Bimodule.boxtimes`;
- the total bar-tail complex `DGCat.barTailTotal L c : GComplex k` with unified
  arrow prepending `tailPrependHom` and face Leibniz rule `barTailFace_prepend`;
- strict functorial pushforwards `DGFunctor.pushBarT` and `DGFunctor.pushBarTensor`
  (with identity and composition laws).
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.GComplex

open TensorProduct DirectSum

variable {k : Type} [CommRing k]

/-- Sum of two degree-preserving chain maps. -/
def Hom.add {A B : GComplex k} (φ ψ : Hom A B) : Hom A B where
  f := φ.f + ψ.f
  comm := by
    rw [LinearMap.add_comp, φ.comm, ψ.comm, LinearMap.comp_add]
  deg_le h q _ hx := add_mem (φ.deg_le h q hx) (ψ.deg_le h q hx)

/-- Any chain map `A → B` induces a chain map `A[1] → B[1]`. -/
def Hom.shiftMap {A B : GComplex k} (φ : Hom A B) : Hom A.shift B.shift where
  f := φ.f
  comm := by
    change φ.f ∘ₗ (-A.d) = (-B.d) ∘ₗ φ.f
    rw [LinearMap.comp_neg, LinearMap.neg_comp, φ.comm]
  deg_le h q _ hx := φ.deg_le (h + 1) q hx

/-- Summand inclusion into `GComplex.sum` as a chain map. -/
def sumInclHom {ι : Type} (A : ι → GComplex k) (i : ι) : Hom (A i) (sum ι A) where
  f := sumIncl A i
  comm := LinearMap.ext fun x => (sum_d_incl A i x).symm
  deg_le _ _ _ hx := sumIncl_mem A i hx

open Classical in
/-- Copairing of chain maps out of `GComplex.sum`. -/
def sumLiftHom {ι : Type} {A : ι → GComplex k} {B : GComplex k}
    (φ : ∀ i, Hom (A i) B) : Hom (sum ι A) B where
  f := DirectSum.toModule k ι B.V fun i => (φ i).f
  comm := by
    refine sum_ext fun i x => ?_
    change DirectSum.toModule k ι B.V (fun i => (φ i).f) ((sum ι A).d (sumIncl A i x)) =
      B.d (DirectSum.toModule k ι B.V (fun i => (φ i).f) (sumIncl A i x))
    rw [sum_d_incl]
    change DirectSum.toModule k ι B.V (fun i => (φ i).f)
        (DirectSum.lof k ι (fun i => (A i).V) i ((A i).d x)) =
      B.d (DirectSum.toModule k ι B.V (fun i => (φ i).f)
        (DirectSum.lof k ι (fun i => (A i).V) i x))
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof, (φ i).comm_apply]
  deg_le h q := sum_deg_le fun i x hx => by
    change DirectSum.toModule k ι B.V (fun i => (φ i).f)
      (DirectSum.lof k ι (fun i => (A i).V) i x) ∈ B.deg h q
    rw [DirectSum.toModule_lof]
    exact (φ i).deg_le h q hx

theorem sumLiftHom_incl {ι : Type} {A : ι → GComplex k} {B : GComplex k}
    (φ : ∀ i, Hom (A i) B) (i : ι) (x : (A i).V) :
    (sumLiftHom φ).f (sumIncl A i x) = (φ i).f x := by
  classical
  exact DirectSum.toModule_lof k (M := fun i => (A i).V) i x

open Classical in
/-- Left distributivity `(⨁_i A_i) ⊗ B → ⨁_i (A_i ⊗ B)` as a linear map. -/
def tensorSumLeft {ι : Type} (A : ι → GComplex k) (B : GComplex k) :
    ((sum ι A).tensor B).V →ₗ[k] (sum ι fun i => (A i).tensor B).V :=
  TensorProduct.lift (DirectSum.toModule k ι _ fun i =>
    LinearMap.compr₂ (TensorProduct.mk k (A i).V B.V)
      (sumIncl (fun j => (A j).tensor B) i))

theorem tensorSumLeft_incl_tmul {ι : Type} (A : ι → GComplex k) (B : GComplex k)
    (i : ι) (x : (A i).V) (y : B.V) :
    tensorSumLeft A B (sumIncl A i x ⊗ₜ[k] y) =
      sumIncl (fun j => (A j).tensor B) i (x ⊗ₜ[k] y) := by
  classical
  change DirectSum.toModule k ι _
    (fun j => LinearMap.compr₂ (TensorProduct.mk k (A j).V B.V)
      (sumIncl (fun l => (A l).tensor B) j))
    (DirectSum.lof k ι (fun j => (A j).V) i x) y = _
  rw [DirectSum.toModule_lof]
  rfl

/-- Left distributivity `(⨁_i A_i) ⊗ B → ⨁_i (A_i ⊗ B)` as a chain map. -/
def tensorSumLeftHom {ι : Type} (A : ι → GComplex k) (B : GComplex k) :
    Hom ((sum ι A).tensor B) (sum ι fun i => (A i).tensor B) where
  f := tensorSumLeft A B
  comm := by
    refine TensorProduct.ext' fun x y => ?_
    refine LinearMap.congr_fun
      (sum_ext (A := A)
        (f := tensorSumLeft A B ∘ₗ ((sum ι A).tensor B).d ∘ₗ
          (TensorProduct.mk k (sum ι A).V B.V).flip y)
        (g := (sum ι fun i => (A i).tensor B).d ∘ₗ tensorSumLeft A B ∘ₗ
          (TensorProduct.mk k (sum ι A).V B.V).flip y)
        fun i u => ?_) x
    change tensorSumLeft A B
        ((sum ι A).d (sumIncl A i u) ⊗ₜ[k] y + (sum ι A).sgn (sumIncl A i u) ⊗ₜ[k] B.d y) =
      (sum ι fun i => (A i).tensor B).d (tensorSumLeft A B (sumIncl A i u ⊗ₜ[k] y))
    rw [sum_d_incl, sum_sgn_incl, map_add, tensorSumLeft_incl_tmul, tensorSumLeft_incl_tmul,
      tensorSumLeft_incl_tmul, sum_d_incl, tensor_d_tmul, map_add]
  deg_le h q := tensorDeg_le (sum ι A) B fun h₁ q₁ x y hx hy => by
    refine (sum_deg_le (A := A) (h := h₁) (q := q₁)
      (S := ((sum ι fun i => (A i).tensor B).deg h q).comap
        (tensorSumLeft A B ∘ₗ (TensorProduct.mk k (sum ι A).V B.V).flip y))
      fun i u hu => ?_) hx
    change tensorSumLeft A B (sumIncl A i u ⊗ₜ[k] y) ∈
      (sum ι fun j => (A j).tensor B).deg h q
    rw [tensorSumLeft_incl_tmul]
    exact sumIncl_mem (fun j => (A j).tensor B) i
      (tmul_mem_tensorDeg (A i) B hu hy (by omega) (by omega))

open Classical in
/-- Right distributivity `A ⊗ (⨁_i B_i) → ⨁_i (A ⊗ B_i)` as a linear map. -/
def tensorSumRight {ι : Type} (A : GComplex k) (B : ι → GComplex k) :
    (A.tensor (sum ι B)).V →ₗ[k] (sum ι fun i => A.tensor (B i)).V :=
  TensorProduct.lift ((DirectSum.toModule k ι _ fun i =>
    (LinearMap.compr₂ (TensorProduct.mk k A.V (B i).V)
      (sumIncl (fun j => A.tensor (B j)) i)).flip).flip)

theorem tensorSumRight_tmul_incl {ι : Type} (A : GComplex k) (B : ι → GComplex k)
    (i : ι) (x : A.V) (y : (B i).V) :
    tensorSumRight A B (x ⊗ₜ[k] sumIncl B i y) =
      sumIncl (fun j => A.tensor (B j)) i (x ⊗ₜ[k] y) := by
  classical
  change DirectSum.toModule k ι _
    (fun j => (LinearMap.compr₂ (TensorProduct.mk k A.V (B j).V)
      (sumIncl (fun l => A.tensor (B l)) j)).flip)
    (DirectSum.lof k ι (fun j => (B j).V) i y) x = _
  rw [DirectSum.toModule_lof]
  rfl

/-- Right distributivity `A ⊗ (⨁_i B_i) → ⨁_i (A ⊗ B_i)` as a chain map. -/
def tensorSumRightHom {ι : Type} (A : GComplex k) (B : ι → GComplex k) :
    Hom (A.tensor (sum ι B)) (sum ι fun i => A.tensor (B i)) where
  f := tensorSumRight A B
  comm := by
    refine TensorProduct.ext' fun x y => ?_
    refine LinearMap.congr_fun
      (sum_ext (A := B)
        (f := tensorSumRight A B ∘ₗ (A.tensor (sum ι B)).d ∘ₗ
          TensorProduct.mk k A.V (sum ι B).V x)
        (g := (sum ι fun i => A.tensor (B i)).d ∘ₗ tensorSumRight A B ∘ₗ
          TensorProduct.mk k A.V (sum ι B).V x)
        fun i v => ?_) y
    change tensorSumRight A B
        (A.d x ⊗ₜ[k] sumIncl B i v + A.sgn x ⊗ₜ[k] (sum ι B).d (sumIncl B i v)) =
      (sum ι fun i => A.tensor (B i)).d (tensorSumRight A B (x ⊗ₜ[k] sumIncl B i v))
    rw [sum_d_incl, map_add, tensorSumRight_tmul_incl, tensorSumRight_tmul_incl,
      tensorSumRight_tmul_incl, sum_d_incl, tensor_d_tmul, map_add]
  deg_le h q := tensorDeg_le A (sum ι B) fun h₁ q₁ x y hx hy => by
    refine (sum_deg_le (A := B) (h := h - h₁) (q := q - q₁)
      (S := ((sum ι fun i => A.tensor (B i)).deg h q).comap
        (tensorSumRight A B ∘ₗ TensorProduct.mk k A.V (sum ι B).V x))
      fun i v hv => ?_) hy
    change tensorSumRight A B (x ⊗ₜ[k] sumIncl B i v) ∈
      (sum ι fun j => A.tensor (B j)).deg h q
    rw [tensorSumRight_tmul_incl]
    exact sumIncl_mem (fun j => A.tensor (B j)) i
      (tmul_mem_tensorDeg A (B i) hx hv (by omega) (by omega))

end ExoticS4.GComplex

namespace ExoticS4.DGCat

open TensorProduct DirectSum

variable {k : Type} [CommRing k]

private theorem zsmul_tmul' {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (n : ℤ) (x : M) (y : N) :
    (n • x) ⊗ₜ[k] y = n • (x ⊗ₜ[k] y) :=
  map_zsmul ((TensorProduct.mk k M N).flip y) n x

private theorem tmul_zsmul' {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (n : ℤ) (x : M) (y : N) :
    x ⊗ₜ[k] (n • y) = n • (x ⊗ₜ[k] y) :=
  map_zsmul (TensorProduct.mk k M N x) n y

/-- Action chain map for `RightModule.boxtimes`. -/
def boxtimesRightActHom {C D : DGCat k} (M₁ : C.RightModule) (M₂ : D.RightModule)
    (p q : C.Obj × D.Obj) :
    GComplex.Hom (((M₁.obj q.1).tensor (M₂.obj q.2)).tensor
      ((C.Hom p.1 q.1).tensor (D.Hom p.2 q.2)))
      ((M₁.obj p.1).tensor (M₂.obj p.2)) :=
  ((M₁.act p.1 q.1).tensorMap (M₂.act p.2 q.2)).comp
    (GComplex.middleFour (M₁.obj q.1) (M₂.obj q.2) (C.Hom p.1 q.1) (D.Hom p.2 q.2))

theorem boxtimesRightActHom_tmul {C D : DGCat k} (M₁ : C.RightModule) (M₂ : D.RightModule)
    (p q : C.Obj × D.Obj) (m₁ : (M₁.obj q.1).V) {m₂ : (M₂.obj q.2).V}
    {f : (C.Hom p.1 q.1).V} (g : (D.Hom p.2 q.2).V)
    {hm₂_h hm₂_q hf_h hf_q : ℤ} (hm₂ : m₂ ∈ (M₂.obj q.2).deg hm₂_h hm₂_q)
    (hf : f ∈ (C.Hom p.1 q.1).deg hf_h hf_q) :
    (boxtimesRightActHom M₁ M₂ p q).f ((m₁ ⊗ₜ m₂) ⊗ₜ (f ⊗ₜ g)) =
      (Int.negOnePow (hm₂_h * hf_h) : ℤ) •
        ((M₁.act p.1 q.1).f (m₁ ⊗ₜ f) ⊗ₜ (M₂.act p.2 q.2).f (m₂ ⊗ₜ g) :
          ((M₁.obj p.1).tensor (M₂.obj p.2)).V) :=
  (congrArg ((M₁.act p.1 q.1).tensorMap (M₂.act p.2 q.2)).f
    (GComplex.middleFour_tmul _ _ _ _ m₁ g hm₂ hf)).trans
    (map_zsmul ((M₁.act p.1 q.1).tensorMap (M₂.act p.2 q.2)).f _ _)

/-- External tensor product of right dg modules over `C.tensor D`. -/
def RightModule.boxtimes {C D : DGCat k} (M₁ : C.RightModule) (M₂ : D.RightModule) :
    (C.tensor D).RightModule where
  obj p := (M₁.obj p.1).tensor (M₂.obj p.2)
  act := boxtimesRightActHom M₁ M₂
  act_id p := by
    suffices hmap : (boxtimesRightActHom M₁ M₂ p p).f ∘ₗ
        (TensorProduct.mk k ((M₁.obj p.1).tensor (M₂.obj p.2)).V
          ((C.Hom p.1 p.1).tensor (D.Hom p.2 p.2)).V).flip (C.id p.1 ⊗ₜ D.id p.2) =
        LinearMap.id from
      fun xy => LinearMap.congr_fun hmap xy
    refine GComplex.tensor_hom_ext (M₁.obj p.1) (M₂.obj p.2) fun h₁ q₁ h₂ q₂ m₁ m₂ _ hm₂ => ?_
    refine (boxtimesRightActHom_tmul M₁ M₂ p p m₁ (D.id p.2) hm₂ (C.id_deg p.1)).trans ?_
    simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, M₁.act_id, M₂.act_id]
    rfl
  act_act p q r := by
    intro fg₁ fg₂ mm
    let actL_map : (((M₁.obj r.1).tensor (M₂.obj r.2)).tensor
        ((C.Hom q.1 r.1).tensor (D.Hom q.2 r.2))).V →ₗ[k]
        ((C.Hom p.1 q.1).tensor (D.Hom p.2 q.2)).V →ₗ[k]
        ((M₁.obj p.1).tensor (M₂.obj p.2)).V :=
      LinearMap.compr₂ (TensorProduct.mk k _ _)
        ((boxtimesRightActHom M₁ M₂ p q).f ∘ₗ
          TensorProduct.map (boxtimesRightActHom M₁ M₂ q r).f LinearMap.id)
    let actR_map : (((M₁.obj r.1).tensor (M₂.obj r.2)).tensor
        ((C.Hom q.1 r.1).tensor (D.Hom q.2 r.2))).V →ₗ[k]
        ((C.Hom p.1 q.1).tensor (D.Hom p.2 q.2)).V →ₗ[k]
        ((M₁.obj p.1).tensor (M₂.obj p.2)).V :=
      LinearMap.compr₂ (TensorProduct.mk k _ _)
        ((boxtimesRightActHom M₁ M₂ p r).f ∘ₗ
          TensorProduct.map LinearMap.id (tensorCompHom C D p q r).f ∘ₗ
          (TensorProduct.assoc k _ _ _).toLinearMap)
    suffices heq : actL_map = actR_map from
      LinearMap.congr_fun (LinearMap.congr_fun heq (mm ⊗ₜ fg₂)) fg₁
    refine GComplex.tensor_hom_ext₂ (M₁.obj r.1) (M₂.obj r.2)
      (C.Hom q.1 r.1) (D.Hom q.2 r.2)
      fun hm₁ qm₁ hm₂ qm₂ h₂c q₂c h₂d q₂d m₁ m₂ f₂ g₂ _ hm₂_mem hf₂ hg₂ => ?_
    refine GComplex.tensor_hom_ext (C.Hom p.1 q.1) (D.Hom p.2 q.2)
      fun h₁c q₁c h₁d q₁d f₁ g₁ hf₁ _ => ?_
    have hm₂g : (M₂.act q.2 r.2).f (m₂ ⊗ₜ g₂) ∈
        (M₂.obj q.2).deg (hm₂ + h₂d) (qm₂ + q₂d) :=
      M₂.actR_mem q.2 r.2 hm₂_mem hg₂ rfl rfl
    have hf₂₁ : (C.comp p.1 q.1 r.1).f (f₂ ⊗ₜ f₁) ∈
        (C.Hom p.1 r.1).deg (h₂c + h₁c) (q₂c + q₁c) :=
      C.compL_mem p.1 q.1 r.1 hf₂ hf₁ rfl rfl
    have hL : actL_map ((m₁ ⊗ₜ m₂) ⊗ₜ (f₂ ⊗ₜ g₂)) (f₁ ⊗ₜ g₁) =
        (Int.negOnePow (hm₂ * h₂c + (hm₂ + h₂d) * h₁c) : ℤ) •
          ((M₁.act p.1 q.1).f ((M₁.act q.1 r.1).f (m₁ ⊗ₜ f₂) ⊗ₜ f₁) ⊗ₜ
            (M₂.act p.2 q.2).f ((M₂.act q.2 r.2).f (m₂ ⊗ₜ g₂) ⊗ₜ g₁) :
            ((M₁.obj p.1).tensor (M₂.obj p.2)).V) := by
      change (boxtimesRightActHom M₁ M₂ p q).f
        ((boxtimesRightActHom M₁ M₂ q r).f ((m₁ ⊗ₜ m₂) ⊗ₜ (f₂ ⊗ₜ g₂)) ⊗ₜ (f₁ ⊗ₜ g₁)) = _
      refine (congrArg (boxtimesRightActHom M₁ M₂ p q).f
        (congrArg (· ⊗ₜ[k] (f₁ ⊗ₜ[k] g₁))
          (boxtimesRightActHom_tmul M₁ M₂ q r m₁ g₂ hm₂_mem hf₂))).trans ?_
      refine (congrArg (boxtimesRightActHom M₁ M₂ p q).f (zsmul_tmul' _ _ _)).trans ?_
      refine (map_zsmul (boxtimesRightActHom M₁ M₂ p q).f _ _).trans ?_
      refine (congrArg ((Int.negOnePow (hm₂ * h₂c) : ℤ) • ·)
        (boxtimesRightActHom_tmul M₁ M₂ p q _ g₁ hm₂g hf₁)).trans ?_
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have hR : actR_map ((m₁ ⊗ₜ m₂) ⊗ₜ (f₂ ⊗ₜ g₂)) (f₁ ⊗ₜ g₁) =
        (Int.negOnePow (h₂d * h₁c + hm₂ * (h₂c + h₁c)) : ℤ) •
          ((M₁.act p.1 r.1).f (m₁ ⊗ₜ (C.comp p.1 q.1 r.1).f (f₂ ⊗ₜ f₁)) ⊗ₜ
            (M₂.act p.2 r.2).f (m₂ ⊗ₜ (D.comp p.2 q.2 r.2).f (g₂ ⊗ₜ g₁)) :
            ((M₁.obj p.1).tensor (M₂.obj p.2)).V) := by
      change (boxtimesRightActHom M₁ M₂ p r).f
        ((m₁ ⊗ₜ m₂) ⊗ₜ (tensorCompHom C D p q r).f ((f₂ ⊗ₜ g₂) ⊗ₜ (f₁ ⊗ₜ g₁))) = _
      refine (congrArg (boxtimesRightActHom M₁ M₂ p r).f
        (congrArg ((m₁ ⊗ₜ[k] m₂) ⊗ₜ[k] ·)
          (tensorCompHom_tmul C D p q r f₂ g₁ hg₂ hf₁))).trans ?_
      refine (congrArg (boxtimesRightActHom M₁ M₂ p r).f (tmul_zsmul' _ _ _)).trans ?_
      refine (map_zsmul (boxtimesRightActHom M₁ M₂ p r).f _ _).trans ?_
      refine (congrArg ((Int.negOnePow (h₂d * h₁c) : ℤ) • ·)
        (boxtimesRightActHom_tmul M₁ M₂ p r m₁ _ hm₂_mem hf₂₁)).trans ?_
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have hexp : hm₂ * h₂c + (hm₂ + h₂d) * h₁c = h₂d * h₁c + hm₂ * (h₂c + h₁c) := by ring
    exact hL.trans ((congrArg₂ (· • ·) (by rw [hexp])
      (congrArg₂ (· ⊗ₜ ·) (M₁.act_act _ _ _ f₁ f₂ m₁) (M₂.act_act _ _ _ g₁ g₂ m₂))).trans hR.symm)

/-! ### Total bar-tail complex and unified prepending -/

/-- Internal direct-sum complex of bar tails `⨁_n barT L n c`. -/
abbrev barTailInternal {C : DGCat k} (L : C.LeftModule) (c : C.Obj) : GComplex k :=
  GComplex.sum ℕ fun n => barT L n c

/-- Inclusion of length-`n` bar tails into `barTailInternal L c`. -/
abbrev barTailIncl {C : DGCat k} (L : C.LeftModule) (c : C.Obj) (n : ℕ) :
    (barT L n c).V →ₗ[k] (barTailInternal L c).V :=
  GComplex.sumIncl (fun n => barT L n c) n

open Classical in
/-- Sum of noncyclic bar faces on `barTailInternal L c`. -/
def barTailFace {C : DGCat k} (L : C.LeftModule) (c : C.Obj) :
    (barTailInternal L c).V →ₗ[k] (barTailInternal L c).V :=
  DirectSum.toModule k ℕ (barTailInternal L c).V fun n => match n with
    | 0 => 0
    | n + 1 => barTailIncl L c n ∘ₗ barFace L n c

theorem barTailFace_incl_zero {C : DGCat k} (L : C.LeftModule) (c : C.Obj) (x : (L.obj c).V) :
    barTailFace L c (barTailIncl L c 0 x) = 0 :=
  (congrArg (barTailFace L c)
    (lof_dec_irrel (N := fun n => (barT L n c).V)
      (fun a b => Classical.propDecidable (a = b)) instDecidableEqNat 0 x)).trans
    (DirectSum.toModule_lof k (M := fun n => (barT L n c).V) 0 x)

theorem barTailFace_incl_succ {C : DGCat k} (L : C.LeftModule) (c : C.Obj) (n : ℕ)
    (x : (barT L (n + 1) c).V) :
    barTailFace L c (barTailIncl L c (n + 1) x) = barTailIncl L c n (barFace L n c x) :=
  (congrArg (barTailFace L c)
    (lof_dec_irrel (N := fun m => (barT L m c).V)
      (fun a b => Classical.propDecidable (a = b)) instDecidableEqNat (n + 1) x)).trans
    (DirectSum.toModule_lof k (M := fun m => (barT L m c).V) (n + 1) x)

theorem barTailFace_anti {C : DGCat k} (L : C.LeftModule) (c : C.Obj) :
    (barTailInternal L c).d ∘ₗ barTailFace L c =
      -(barTailFace L c ∘ₗ (barTailInternal L c).d) := by
  refine GComplex.sum_ext fun n x => ?_
  change (barTailInternal L c).d (barTailFace L c (barTailIncl L c n x)) =
    -barTailFace L c ((barTailInternal L c).d (barTailIncl L c n x))
  rcases n with _ | n
  · rw [barTailFace_incl_zero, map_zero, GComplex.sum_d_incl, barTailFace_incl_zero, neg_zero]
  · rw [barTailFace_incl_succ, GComplex.sum_d_incl, GComplex.sum_d_incl, barTailFace_incl_succ,
      barFace_anti, map_neg]

theorem barTailFace_sq {C : DGCat k} (L : C.LeftModule) (c : C.Obj) :
    barTailFace L c ∘ₗ barTailFace L c = 0 := by
  refine GComplex.sum_ext fun n x => ?_
  change barTailFace L c (barTailFace L c (barTailIncl L c n x)) = 0
  rcases n with _ | _ | n
  · rw [barTailFace_incl_zero, map_zero]
  · rw [barTailFace_incl_succ, barTailFace_incl_zero]
  · rw [barTailFace_incl_succ, barTailFace_incl_succ, barFace_sq, map_zero]

theorem barTailFace_mem {C : DGCat k} (L : C.LeftModule) (c : C.Obj) {h q : ℤ}
    {z : (barTailInternal L c).V} (hz : z ∈ (barTailInternal L c).deg h q) :
    barTailFace L c z ∈ (barTailInternal L c).deg (h + 1) q := by
  refine (GComplex.sum_deg_le (A := fun n => barT L n c)
    (S := ((barTailInternal L c).deg (h + 1) q).comap (barTailFace L c))
    fun n x hx => ?_) hz
  change barTailFace L c (barTailIncl L c n x) ∈ (barTailInternal L c).deg (h + 1) q
  rcases n with _ | n
  · rw [barTailFace_incl_zero]; exact zero_mem _
  · rw [barTailFace_incl_succ]
    exact GComplex.sumIncl_mem (fun m => barT L m c) n (barFace_deg L n c h q x hx)

/-- Total bar-tail complex `⨁_n barT L n c` with differential `d + barTailFace`. -/
def barTailTotal {C : DGCat k} (L : C.LeftModule) (c : C.Obj) : GComplex k where
  V := (barTailInternal L c).V
  deg := (barTailInternal L c).deg
  d := (barTailInternal L c).d + barTailFace L c
  sgn := (barTailInternal L c).sgn
  isInternal := (barTailInternal L c).isInternal
  d_sq := by
    refine LinearMap.ext fun z => ?_
    have hanti := LinearMap.congr_fun (barTailFace_anti L c) z
    have hsq := LinearMap.congr_fun (barTailFace_sq L c) z
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.zero_apply] at hanti hsq
    change (barTailInternal L c).d ((barTailInternal L c).d z + barTailFace L c z) +
      barTailFace L c ((barTailInternal L c).d z + barTailFace L c z) = 0
    rw [map_add, map_add, (barTailInternal L c).d_d, hanti, hsq]
    abel
  d_deg h q z hz := add_mem ((barTailInternal L c).d_deg h q z hz) (barTailFace_mem L c hz)
  sgn_deg := (barTailInternal L c).sgn_deg

/-- Generator inclusion `((C.Hom c' c).shift).tensor (W c') → barStep C W c` as a chain map. -/
def barGenHom (C : DGCat k) (W : C.Obj → GComplex k) (c c' : C.Obj) :
    GComplex.Hom (((C.Hom c' c).shift).tensor (W c')) (barStep C W c) :=
  GComplex.sumInclHom (fun c' => ((C.Hom c' c).shift).tensor (W c')) c'

theorem barGenHom_tmul (C : DGCat k) (W : C.Obj → GComplex k) (c c' : C.Obj)
    (a : (C.Hom c' c).V) (t : (W c').V) :
    (barGenHom C W c c').f (a ⊗ₜ[k] t) = barGen C W c c' a t := rfl

/-- Prepending a shifted arrow to `barTailInternal`, as an internal chain map. -/
def tailPrependHom {C : DGCat k} (L : C.LeftModule) (c c' : C.Obj) :
    GComplex.Hom (((C.Hom c' c).shift).tensor (barTailInternal L c')) (barTailInternal L c) :=
  (GComplex.sumLiftHom fun n =>
    (GComplex.sumInclHom (fun m => barT L m c) (n + 1)).comp
      (barGenHom C (barT L n) c c')).comp
    (GComplex.tensorSumRightHom (C.Hom c' c).shift (fun n => barT L n c'))

/-- Bilinear arrow prepending on `barTailInternal`. -/
def tailPrepend {C : DGCat k} (L : C.LeftModule) (c c' : C.Obj) :
    (C.Hom c' c).V →ₗ[k] (barTailInternal L c').V →ₗ[k] (barTailInternal L c).V :=
  LinearMap.compr₂ (TensorProduct.mk k _ _) (tailPrependHom L c c').f

theorem tailPrepend_incl {C : DGCat k} (L : C.LeftModule) (c c' : C.Obj)
    (f : (C.Hom c' c).V) (n : ℕ) (y : (barT L n c').V) :
    tailPrepend L c c' f (barTailIncl L c' n y) =
      barTailIncl L c (n + 1) (barGen C (barT L n) c c' f y) :=
  (congrArg (GComplex.sumLiftHom fun m =>
    (GComplex.sumInclHom (fun l => barT L l c) (m + 1)).comp
      (barGenHom C (barT L m) c c')).f
    (GComplex.tensorSumRight_tmul_incl (C.Hom c' c).shift (fun m => barT L m c') n f y)).trans
    (GComplex.sumLiftHom_incl (A := fun m => ((C.Hom c' c).shift).tensor (barT L m c'))
      _ n (f ⊗ₜ[k] y))

open Classical in
/-- Unified leading multiplication (`n ≥ 1`) or left action (`n = 0`) on `barTailInternal`. -/
def tailMulAct {C : DGCat k} (L : C.LeftModule) (c c' : C.Obj) (f : (C.Hom c' c).V) :
    (barTailInternal L c').V →ₗ[k] (barTailInternal L c).V :=
  DirectSum.toModule k ℕ (barTailInternal L c).V fun n => match n with
    | 0 => barTailIncl L c 0 ∘ₗ L.actL c' c f
    | n + 1 => barTailIncl L c (n + 1) ∘ₗ barMulL C (barT L n) c c' f

theorem tailMulAct_incl_zero {C : DGCat k} (L : C.LeftModule) (c c' : C.Obj)
    (f : (C.Hom c' c).V) (x : (L.obj c').V) :
    tailMulAct L c c' f (barTailIncl L c' 0 x) = barTailIncl L c 0 (L.actL c' c f x) :=
  (congrArg (tailMulAct L c c' f)
    (lof_dec_irrel (N := fun n => (barT L n c').V)
      (fun a b => Classical.propDecidable (a = b)) instDecidableEqNat 0 x)).trans
    (DirectSum.toModule_lof k (M := fun n => (barT L n c').V) 0 x)

theorem tailMulAct_incl_succ {C : DGCat k} (L : C.LeftModule) (c c' : C.Obj)
    (f : (C.Hom c' c).V) (n : ℕ) (y : (barT L (n + 1) c').V) :
    tailMulAct L c c' f (barTailIncl L c' (n + 1) y) =
      barTailIncl L c (n + 1) (barMulL C (barT L n) c c' f y) :=
  (congrArg (tailMulAct L c c' f)
    (lof_dec_irrel (N := fun m => (barT L m c').V)
      (fun a b => Classical.propDecidable (a = b)) instDecidableEqNat (n + 1) y)).trans
    (DirectSum.toModule_lof k (M := fun m => (barT L m c').V) (n + 1) y)

theorem tailMulAct_prepend {C : DGCat k} (L : C.LeftModule) (c c' c'' : C.Obj)
    (f : (C.Hom c' c).V) (g : (C.Hom c'' c').V) (w : (barTailInternal L c'').V) :
    tailMulAct L c c' f (tailPrepend L c' c'' g w) =
      tailPrepend L c c'' (C.compL c'' c' c ((C.Hom c' c).sgn f) g) w := by
  suffices h : tailMulAct L c c' f ∘ₗ tailPrepend L c' c'' g =
      tailPrepend L c c'' (C.compL c'' c' c ((C.Hom c' c).sgn f) g) from
    LinearMap.congr_fun h w
  refine GComplex.sum_ext fun n y => ?_
  change tailMulAct L c c' f (tailPrepend L c' c'' g (barTailIncl L c'' n y)) =
    tailPrepend L c c'' (C.compL c'' c' c ((C.Hom c' c).sgn f) g) (barTailIncl L c'' n y)
  rw [tailPrepend_incl, tailMulAct_incl_succ, barMulL_gen, tailPrepend_incl]

/-- Noncyclic bar-face formula on any prepended tail, uniformly across `n = 0` and `n ≥ 1`. -/
theorem barTailFace_prepend {C : DGCat k} (L : C.LeftModule) (c c' : C.Obj)
    (f : (C.Hom c' c).V) (z : (barTailInternal L c').V) :
    barTailFace L c (tailPrepend L c c' f z) =
      tailMulAct L c c' f z - tailPrepend L c c' ((C.Hom c' c).sgn f) (barTailFace L c' z) := by
  suffices h : barTailFace L c ∘ₗ tailPrepend L c c' f =
      tailMulAct L c c' f - tailPrepend L c c' ((C.Hom c' c).sgn f) ∘ₗ barTailFace L c' from
    LinearMap.congr_fun h z
  refine GComplex.sum_ext fun n y => ?_
  change barTailFace L c (tailPrepend L c c' f (barTailIncl L c' n y)) =
    tailMulAct L c c' f (barTailIncl L c' n y) -
      tailPrepend L c c' ((C.Hom c' c).sgn f) (barTailFace L c' (barTailIncl L c' n y))
  rcases n with _ | n
  · rw [tailPrepend_incl, barTailFace_incl_succ, barTailFace_incl_zero, map_zero, sub_zero,
      tailMulAct_incl_zero]
    exact congrArg (barTailIncl L c 0) (barFaceZero_gen L c c' f y)
  · rw [tailPrepend_incl, barTailFace_incl_succ, barTailFace_incl_succ, tailMulAct_incl_succ,
      tailPrepend_incl, ← map_sub]
    exact congrArg (barTailIncl L c (n + 1)) (barFaceStep_gen (barT L n) (barFace L n) c c' f y)

/-! ### Functorial pushforward of `barT` and `barTensor` -/

/-- Composition of dg functors over any `CommRing k` (`G` after `F`). -/
def DGFunctor.compFunctor {C D E : DGCat k} (G : DGFunctor D E) (F : DGFunctor C D) :
    DGFunctor C E where
  obj a := G.obj (F.obj a)
  map a b := (G.map (F.obj a) (F.obj b)).comp (F.map a b)
  map_id a := (congrArg (G.map _ _).f (F.map_id a)).trans (G.map_id (F.obj a))
  map_comp a b c f g := (congrArg (G.map _ _).f (F.map_comp a b c f g)).trans
    (G.map_comp (F.obj a) (F.obj b) (F.obj c) ((F.map a b).f f) ((F.map b c).f g))

/-- Identity left-module map `L → (DGFunctor.id C).restrictLeft L`. -/
def DGFunctor.idLeftHom {C : DGCat k} (L : C.LeftModule) :
    L.Hom ((DGFunctor.id C).restrictLeft L) where
  app a := GComplex.Hom.id (L.obj a)
  natural _ _ _ _ := rfl

/-- Identity right-module map `M → (DGFunctor.id C).restrictRight M`. -/
def DGFunctor.idRightHom {C : DGCat k} (M : C.RightModule) :
    M.Hom ((DGFunctor.id C).restrictRight M) where
  app a := GComplex.Hom.id (M.obj a)
  natural _ _ _ _ := rfl

/-- Compose restricted left-module maps along `F : C → D` and `G : D → E`. -/
def DGFunctor.compLeftHom {C D E : DGCat k} (F : DGFunctor C D) (G : DGFunctor D E)
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} {L₃ : E.LeftModule}
    (φ₁ : L₁.Hom (F.restrictLeft L₂)) (φ₂ : L₂.Hom (G.restrictLeft L₃)) :
    L₁.Hom ((DGFunctor.compFunctor G F).restrictLeft L₃) where
  app a := (φ₂.app (F.obj a)).comp (φ₁.app a)
  natural a b f x :=
    (congrArg (φ₂.app (F.obj b)).f (φ₁.natural a b f x)).trans
      (φ₂.natural (F.obj a) (F.obj b) ((F.map a b).f f) ((φ₁.app a).f x))

/-- Compose restricted right-module maps along `F : C → D` and `G : D → E`. -/
def DGFunctor.compRightHom {C D E : DGCat k} (F : DGFunctor C D) (G : DGFunctor D E)
    {M₁ : C.RightModule} {M₂ : D.RightModule} {M₃ : E.RightModule}
    (φ₁ : M₁.Hom (F.restrictRight M₂)) (φ₂ : M₂.Hom (G.restrictRight M₃)) :
    M₁.Hom ((DGFunctor.compFunctor G F).restrictRight M₃) where
  app a := (φ₂.app (F.obj a)).comp (φ₁.app a)
  natural a b f m :=
    (congrArg (φ₂.app (F.obj a)).f (φ₁.natural a b f m)).trans
      (φ₂.natural (F.obj a) (F.obj b) ((F.map a b).f f) ((φ₁.app b).f m))

/-- Push forward bar tails along `F : DGFunctor C D` and `φL : L₁.Hom (F.restrictLeft L₂)`. -/
def DGFunctor.pushBarT {C D : DGCat k} (F : DGFunctor C D)
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} (φL : L₁.Hom (F.restrictLeft L₂)) :
    ∀ (n : ℕ) (c : C.Obj), GComplex.Hom (barT L₁ n c) (barT L₂ n (F.obj c))
  | 0, c => φL.app c
  | n + 1, c =>
      GComplex.sumLiftHom fun c' =>
        (barGenHom D (barT L₂ n) (F.obj c) (F.obj c')).comp
          (((F.map c' c).shiftMap).tensorMap (F.pushBarT φL n c'))

theorem DGFunctor.pushBarT_gen {C D : DGCat k} (F : DGFunctor C D)
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} (φL : L₁.Hom (F.restrictLeft L₂))
    (n : ℕ) (c c' : C.Obj) (a : (C.Hom c' c).V) (t : (barT L₁ n c').V) :
    (F.pushBarT φL (n + 1) c).f (barGen C (barT L₁ n) c c' a t) =
      barGen D (barT L₂ n) (F.obj c) (F.obj c') ((F.map c' c).f a)
        ((F.pushBarT φL n c').f t) :=
  GComplex.sumLiftHom_incl (A := fun c' => ((C.Hom c' c).shift).tensor (barT L₁ n c'))
    _ c' (a ⊗ₜ[k] t)

theorem DGFunctor.pushBarT_face {C D : DGCat k} (F : DGFunctor C D)
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} (φL : L₁.Hom (F.restrictLeft L₂)) :
    ∀ (n : ℕ) (c : C.Obj) (t : (barT L₁ (n + 1) c).V),
      (F.pushBarT φL n c).f (barFace L₁ n c t) =
        barFace L₂ n (F.obj c) ((F.pushBarT φL (n + 1) c).f t)
  | 0, c, t => by
    suffices h : (φL.app c).f ∘ₗ barFaceZero L₁ c =
        barFaceZero L₂ (F.obj c) ∘ₗ (F.pushBarT φL 1 c).f from LinearMap.congr_fun h t
    refine barStep_ext fun c' a x => ?_
    exact (congrArg (φL.app c).f (barFaceZero_gen L₁ c c' a x)).trans
      ((φL.natural c' c a x).trans
        ((barFaceZero_gen L₂ (F.obj c) (F.obj c') ((F.map c' c).f a) ((φL.app c').f x)).symm.trans
          (congrArg (barFaceZero L₂ (F.obj c)) (F.pushBarT_gen φL 0 c c' a x).symm)))
  | n + 1, c, t => by
    suffices h : (F.pushBarT φL (n + 1) c).f ∘ₗ barFaceStep C (barT L₁ n) (barFace L₁ n) c =
        barFaceStep D (barT L₂ n) (barFace L₂ n) (F.obj c) ∘ₗ (F.pushBarT φL (n + 2) c).f from
      LinearMap.congr_fun h t
    refine barStep_ext₂ fun c' c'' a b y => ?_
    let g₁ := barGen C (barT L₁ n) c' c'' b y
    have hL₁ : (F.pushBarT φL (n + 1) c).f
        (barFaceStep C (barT L₁ n) (barFace L₁ n) c
          (barGen C (barStep C (barT L₁ n)) c c' a g₁)) =
        (F.pushBarT φL (n + 1) c).f
          (barGen C (barT L₁ n) c c'' (C.compL c'' c' c ((C.Hom c' c).sgn a) b) y -
            barGen C (barT L₁ n) c c' ((C.Hom c' c).sgn a) (barFace L₁ n c' g₁)) :=
      congrArg (F.pushBarT φL (n + 1) c).f
        ((barFaceStep_gen (barT L₁ n) (barFace L₁ n) c c' a g₁).trans
          (congrArg (· - _) (barMulL_gen (barT L₁ n) c c' c'' a b y)))
    have hL₂ : (F.pushBarT φL (n + 1) c).f
        (barGen C (barT L₁ n) c c'' (C.compL c'' c' c ((C.Hom c' c).sgn a) b) y -
          barGen C (barT L₁ n) c c' ((C.Hom c' c).sgn a) (barFace L₁ n c' g₁)) =
        barGen D (barT L₂ n) (F.obj c) (F.obj c'')
          ((F.map c'' c).f (C.compL c'' c' c ((C.Hom c' c).sgn a) b))
          ((F.pushBarT φL n c'').f y) -
        barGen D (barT L₂ n) (F.obj c) (F.obj c')
          ((F.map c' c).f ((C.Hom c' c).sgn a))
          ((F.pushBarT φL n c').f (barFace L₁ n c' g₁)) :=
      (map_sub (F.pushBarT φL (n + 1) c).f _ _).trans
        (congrArg₂ (· - ·) (F.pushBarT_gen φL n c c'' _ y) (F.pushBarT_gen φL n c c' _ _))
    have hR₁ : barFaceStep D (barT L₂ n) (barFace L₂ n) (F.obj c)
        ((F.pushBarT φL (n + 2) c).f (barGen C (barT L₁ (n + 1)) c c' a g₁)) =
        barFaceStep D (barT L₂ n) (barFace L₂ n) (F.obj c)
          (barGen D (barStep D (barT L₂ n)) (F.obj c) (F.obj c') ((F.map c' c).f a)
            (barGen D (barT L₂ n) (F.obj c') (F.obj c'') ((F.map c'' c').f b)
              ((F.pushBarT φL n c'').f y))) :=
      congrArg (barFaceStep D (barT L₂ n) (barFace L₂ n) (F.obj c))
        ((F.pushBarT_gen φL (n + 1) c c' a g₁).trans
          (congrArg (barGen D (barT L₂ (n + 1)) (F.obj c) (F.obj c') ((F.map c' c).f a))
            (F.pushBarT_gen φL n c' c'' b y)))
    have hR₂ : barFaceStep D (barT L₂ n) (barFace L₂ n) (F.obj c)
        (barGen D (barStep D (barT L₂ n)) (F.obj c) (F.obj c') ((F.map c' c).f a)
          (barGen D (barT L₂ n) (F.obj c') (F.obj c'') ((F.map c'' c').f b)
            ((F.pushBarT φL n c'').f y))) =
        barGen D (barT L₂ n) (F.obj c) (F.obj c'')
          (D.compL (F.obj c'') (F.obj c') (F.obj c)
            ((D.Hom (F.obj c') (F.obj c)).sgn ((F.map c' c).f a)) ((F.map c'' c').f b))
          ((F.pushBarT φL n c'').f y) -
        barGen D (barT L₂ n) (F.obj c) (F.obj c')
          ((D.Hom (F.obj c') (F.obj c)).sgn ((F.map c' c).f a))
          (barFace L₂ n (F.obj c') ((F.pushBarT φL (n + 1) c').f g₁)) :=
      (barFaceStep_gen (barT L₂ n) (barFace L₂ n) (F.obj c) (F.obj c') ((F.map c' c).f a) _).trans
        (congrArg₂ (· - ·)
          (barMulL_gen (barT L₂ n) (F.obj c) (F.obj c') (F.obj c'') _ _ _)
          (congrArg (fun w => barGen D (barT L₂ n) (F.obj c) (F.obj c') _
            (barFace L₂ n (F.obj c') w)) (F.pushBarT_gen φL n c' c'' b y).symm))
    have hmid : barGen D (barT L₂ n) (F.obj c) (F.obj c'')
          ((F.map c'' c).f (C.compL c'' c' c ((C.Hom c' c).sgn a) b))
          ((F.pushBarT φL n c'').f y) -
        barGen D (barT L₂ n) (F.obj c) (F.obj c')
          ((F.map c' c).f ((C.Hom c' c).sgn a))
          ((F.pushBarT φL n c').f (barFace L₁ n c' g₁)) =
        barGen D (barT L₂ n) (F.obj c) (F.obj c'')
          (D.compL (F.obj c'') (F.obj c') (F.obj c)
            ((D.Hom (F.obj c') (F.obj c)).sgn ((F.map c' c).f a)) ((F.map c'' c').f b))
          ((F.pushBarT φL n c'').f y) -
        barGen D (barT L₂ n) (F.obj c) (F.obj c')
          ((D.Hom (F.obj c') (F.obj c)).sgn ((F.map c' c).f a))
          (barFace L₂ n (F.obj c') ((F.pushBarT φL (n + 1) c').f g₁)) :=
      congrArg₂ (· - ·)
        (congrArg (fun u => barGen D (barT L₂ n) (F.obj c) (F.obj c'') u _)
          ((F.map_comp c'' c' c b ((C.Hom c' c).sgn a)).trans
            (congrArg (fun u => D.compL _ _ _ u ((F.map c'' c').f b))
              ((F.map c' c).sgn_apply a))))
        (congrArg₂ (fun u v => barGen D (barT L₂ n) (F.obj c) (F.obj c') u v)
          ((F.map c' c).sgn_apply a) (F.pushBarT_face φL n c' g₁))
    exact hL₁.trans (hL₂.trans (hmid.trans (hR₂.symm.trans hR₁.symm)))

theorem DGFunctor.pushBarT_id {C : DGCat k} (L : C.LeftModule) :
    ∀ (n : ℕ) (c : C.Obj) (t : (barT L n c).V),
      ((DGFunctor.id C).pushBarT (DGFunctor.idLeftHom L) n c).f t = t
  | 0, _, _ => rfl
  | n + 1, c, t => by
    suffices h : ((DGFunctor.id C).pushBarT (DGFunctor.idLeftHom L) (n + 1) c).f = LinearMap.id from
      LinearMap.congr_fun h t
    refine barStep_ext fun c' a y => ?_
    exact ((DGFunctor.id C).pushBarT_gen (DGFunctor.idLeftHom L) n c c' a y).trans
      (congrArg (barGen C (barT L n) c c' a) (DGFunctor.pushBarT_id L n c' y))

theorem DGFunctor.pushBarT_comp {C D E : DGCat k} (F : DGFunctor C D) (G : DGFunctor D E)
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} {L₃ : E.LeftModule}
    (φ₁ : L₁.Hom (F.restrictLeft L₂)) (φ₂ : L₂.Hom (G.restrictLeft L₃)) :
    ∀ (n : ℕ) (c : C.Obj) (t : (barT L₁ n c).V),
      (G.pushBarT φ₂ n (F.obj c)).f ((F.pushBarT φ₁ n c).f t) =
        ((DGFunctor.compFunctor G F).pushBarT (DGFunctor.compLeftHom F G φ₁ φ₂) n c).f t
  | 0, _, _ => rfl
  | n + 1, c, t => by
    let φ₁₂ := DGFunctor.compLeftHom F G φ₁ φ₂
    suffices h : (G.pushBarT φ₂ (n + 1) (F.obj c)).f ∘ₗ (F.pushBarT φ₁ (n + 1) c).f =
        ((DGFunctor.compFunctor G F).pushBarT φ₁₂ (n + 1) c).f from LinearMap.congr_fun h t
    refine barStep_ext fun c' a y => ?_
    exact (congrArg (G.pushBarT φ₂ (n + 1) (F.obj c)).f
      (F.pushBarT_gen φ₁ n c c' a y)).trans
      ((G.pushBarT_gen φ₂ n (F.obj c) (F.obj c') ((F.map c' c).f a) _).trans
        ((congrArg (barGen E (barT L₃ n) (G.obj (F.obj c)) (G.obj (F.obj c')) _)
          (DGFunctor.pushBarT_comp F G φ₁ φ₂ n c' y)).trans
          ((DGFunctor.compFunctor G F).pushBarT_gen φ₁₂ n c c' a y).symm))

/-- Push forward a two-sided bar layer along `F : DGFunctor C D`. -/
def DGFunctor.pushBarLayer {C D : DGCat k} (F : DGFunctor C D)
    {M₁ : C.RightModule} {M₂ : D.RightModule} (φM : M₁.Hom (F.restrictRight M₂))
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} (φL : L₁.Hom (F.restrictLeft L₂))
    (s : ℕ) : GComplex.Hom (barLayer M₁ L₁ s) (barLayer M₂ L₂ s) :=
  GComplex.sumLiftHom fun c =>
    (GComplex.sumInclHom (fun d => (M₂.obj d).tensor (barT L₂ s d)) (F.obj c)).comp
      ((φM.app c).tensorMap (F.pushBarT φL s c))

theorem DGFunctor.pushBarLayer_gen {C D : DGCat k} (F : DGFunctor C D)
    {M₁ : C.RightModule} {M₂ : D.RightModule} (φM : M₁.Hom (F.restrictRight M₂))
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} (φL : L₁.Hom (F.restrictLeft L₂))
    (s : ℕ) (c : C.Obj) (m : (M₁.obj c).V) (t : (barT L₁ s c).V) :
    (F.pushBarLayer φM φL s).f (layerGen M₁ (barT L₁ s) c m t) =
      layerGen M₂ (barT L₂ s) (F.obj c) ((φM.app c).f m) ((F.pushBarT φL s c).f t) :=
  GComplex.sumLiftHom_incl (A := fun c => (M₁.obj c).tensor (barT L₁ s c)) _ c (m ⊗ₜ[k] t)

theorem DGFunctor.pushBarLayer_outer {C D : DGCat k} (F : DGFunctor C D)
    {M₁ : C.RightModule} {M₂ : D.RightModule} (φM : M₁.Hom (F.restrictRight M₂))
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} (φL : L₁.Hom (F.restrictLeft L₂))
    (s : ℕ) (x : (barLayer M₁ L₁ (s + 1)).V) :
    (F.pushBarLayer φM φL s).f (barOuter M₁ L₁ s x) =
      barOuter M₂ L₂ s ((F.pushBarLayer φM φL (s + 1)).f x) := by
  suffices h : (F.pushBarLayer φM φL s).f ∘ₗ barOuter M₁ L₁ s =
      barOuter M₂ L₂ s ∘ₗ (F.pushBarLayer φM φL (s + 1)).f from LinearMap.congr_fun h x
  refine layerW_ext₂ fun c c' m a t => ?_
  let g₁ := barGen C (barT L₁ s) c c' a t
  have hL₁ : (F.pushBarLayer φM φL s).f
      (barOuter M₁ L₁ s (layerGen M₁ (barStep C (barT L₁ s)) c m g₁)) =
      (F.pushBarLayer φM φL s).f
        (layerGen M₁ (barT L₁ s) c ((M₁.obj c).sgn m) (barFace L₁ s c g₁) -
          layerGen M₁ (barT L₁ s) c' (M₁.actR c' c ((M₁.obj c).sgn m) a) t) :=
    congrArg (F.pushBarLayer φM φL s).f
      ((barOuterW_gen M₁ (barT L₁ s) (barFace L₁ s) c m g₁).trans
        (congrArg (_ - ·) (barActRightL_gen M₁ (barT L₁ s) c c' m a t)))
  have hL₂ : (F.pushBarLayer φM φL s).f
      (layerGen M₁ (barT L₁ s) c ((M₁.obj c).sgn m) (barFace L₁ s c g₁) -
        layerGen M₁ (barT L₁ s) c' (M₁.actR c' c ((M₁.obj c).sgn m) a) t) =
      layerGen M₂ (barT L₂ s) (F.obj c) ((φM.app c).f ((M₁.obj c).sgn m))
        ((F.pushBarT φL s c).f (barFace L₁ s c g₁)) -
      layerGen M₂ (barT L₂ s) (F.obj c')
        ((φM.app c').f (M₁.actR c' c ((M₁.obj c).sgn m) a))
        ((F.pushBarT φL s c').f t) :=
    (map_sub (F.pushBarLayer φM φL s).f _ _).trans
      (congrArg₂ (· - ·) (F.pushBarLayer_gen φM φL s c _ _)
        (F.pushBarLayer_gen φM φL s c' _ t))
  have hR₁ : barOuter M₂ L₂ s
      ((F.pushBarLayer φM φL (s + 1)).f (layerGen M₁ (barT L₁ (s + 1)) c m g₁)) =
      barOuterW M₂ (barT L₂ s) (barFace L₂ s)
        (layerGen M₂ (barStep D (barT L₂ s)) (F.obj c) ((φM.app c).f m)
          (barGen D (barT L₂ s) (F.obj c) (F.obj c') ((F.map c' c).f a)
            ((F.pushBarT φL s c').f t))) :=
    congrArg (barOuter M₂ L₂ s)
      ((F.pushBarLayer_gen φM φL (s + 1) c m g₁).trans
        (congrArg (layerGen M₂ (barT L₂ (s + 1)) (F.obj c) ((φM.app c).f m))
          (F.pushBarT_gen φL s c c' a t)))
  have hR₂ : barOuterW M₂ (barT L₂ s) (barFace L₂ s)
      (layerGen M₂ (barStep D (barT L₂ s)) (F.obj c) ((φM.app c).f m)
        (barGen D (barT L₂ s) (F.obj c) (F.obj c') ((F.map c' c).f a)
          ((F.pushBarT φL s c').f t))) =
      layerGen M₂ (barT L₂ s) (F.obj c) ((M₂.obj (F.obj c)).sgn ((φM.app c).f m))
        (barFace L₂ s (F.obj c) ((F.pushBarT φL (s + 1) c).f g₁)) -
      layerGen M₂ (barT L₂ s) (F.obj c')
        (M₂.actR (F.obj c') (F.obj c) ((M₂.obj (F.obj c)).sgn ((φM.app c).f m))
          ((F.map c' c).f a))
        ((F.pushBarT φL s c').f t) :=
    (barOuterW_gen M₂ (barT L₂ s) (barFace L₂ s) (F.obj c) ((φM.app c).f m) _).trans
      (congrArg₂ (· - ·)
        (congrArg (fun w => layerGen M₂ (barT L₂ s) (F.obj c) _ (barFace L₂ s (F.obj c) w))
          (F.pushBarT_gen φL s c c' a t).symm)
        (barActRightL_gen M₂ (barT L₂ s) (F.obj c) (F.obj c') _ _ _))
  have hmid : layerGen M₂ (barT L₂ s) (F.obj c) ((φM.app c).f ((M₁.obj c).sgn m))
        ((F.pushBarT φL s c).f (barFace L₁ s c g₁)) -
      layerGen M₂ (barT L₂ s) (F.obj c')
        ((φM.app c').f (M₁.actR c' c ((M₁.obj c).sgn m) a))
        ((F.pushBarT φL s c').f t) =
      layerGen M₂ (barT L₂ s) (F.obj c) ((M₂.obj (F.obj c)).sgn ((φM.app c).f m))
        (barFace L₂ s (F.obj c) ((F.pushBarT φL (s + 1) c).f g₁)) -
      layerGen M₂ (barT L₂ s) (F.obj c')
        (M₂.actR (F.obj c') (F.obj c) ((M₂.obj (F.obj c)).sgn ((φM.app c).f m))
          ((F.map c' c).f a))
        ((F.pushBarT φL s c').f t) :=
    congrArg₂ (· - ·)
      (congrArg₂ (fun u v => layerGen M₂ (barT L₂ s) (F.obj c) u v)
        ((φM.app c).sgn_apply m) (F.pushBarT_face φL s c g₁))
      (congrArg (fun u => layerGen M₂ (barT L₂ s) (F.obj c') u ((F.pushBarT φL s c').f t))
        ((φM.natural c' c a ((M₁.obj c).sgn m)).trans
          (congrArg (fun u => M₂.actR (F.obj c') (F.obj c) u ((F.map c' c).f a))
            ((φM.app c).sgn_apply m))))
  exact hL₁.trans (hL₂.trans (hmid.trans (hR₂.symm.trans hR₁.symm)))

/-- Push forward the internal direct sum `barSum` along `F : DGFunctor C D`. -/
def DGFunctor.pushBarSum {C D : DGCat k} (F : DGFunctor C D)
    {M₁ : C.RightModule} {M₂ : D.RightModule} (φM : M₁.Hom (F.restrictRight M₂))
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} (φL : L₁.Hom (F.restrictLeft L₂)) :
    GComplex.Hom (barSum M₁ L₁) (barSum M₂ L₂) :=
  GComplex.sumLiftHom fun s => (GComplex.sumInclHom (barLayer M₂ L₂) s).comp
    (F.pushBarLayer φM φL s)

theorem DGFunctor.pushBarSum_incl {C D : DGCat k} (F : DGFunctor C D)
    {M₁ : C.RightModule} {M₂ : D.RightModule} (φM : M₁.Hom (F.restrictRight M₂))
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} (φL : L₁.Hom (F.restrictLeft L₂))
    (s : ℕ) (x : (barLayer M₁ L₁ s).V) :
    (F.pushBarSum φM φL).f (barSumIncl M₁ L₁ s x) =
      barSumIncl M₂ L₂ s ((F.pushBarLayer φM φL s).f x) :=
  GComplex.sumLiftHom_incl (A := barLayer M₁ L₁) _ s x

/-- Push forward the derived tensor complex `barTensor` along `F : DGFunctor C D`. -/
def DGFunctor.pushBarTensor {C D : DGCat k} (F : DGFunctor C D)
    {M₁ : C.RightModule} {M₂ : D.RightModule} (φM : M₁.Hom (F.restrictRight M₂))
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} (φL : L₁.Hom (F.restrictLeft L₂)) :
    GComplex.Hom (barTensor M₁ L₁) (barTensor M₂ L₂) where
  f := (F.pushBarSum φM φL).f
  comm := by
    refine barSum_ext fun s x => ?_
    change (F.pushBarSum φM φL).f
        ((barSum M₁ L₁).d (barSumIncl M₁ L₁ s x) + barFaceTotal M₁ L₁ (barSumIncl M₁ L₁ s x)) =
      (barSum M₂ L₂).d ((F.pushBarSum φM φL).f (barSumIncl M₁ L₁ s x)) +
        barFaceTotal M₂ L₂ ((F.pushBarSum φM φL).f (barSumIncl M₁ L₁ s x))
    rw [map_add, (F.pushBarSum φM φL).comm_apply]
    refine congrArg ((barSum M₂ L₂).d _ + ·) ?_
    rcases s with _ | s
    · rw [barFaceTotal_incl_zero, map_zero, F.pushBarSum_incl, barFaceTotal_incl_zero]
    · rw [barFaceTotal_incl_succ, F.pushBarSum_incl, F.pushBarSum_incl, barFaceTotal_incl_succ,
        F.pushBarLayer_outer]
  deg_le h q x hx := (F.pushBarSum φM φL).deg_le h q hx

theorem DGFunctor.pushBarTensor_incl {C D : DGCat k} (F : DGFunctor C D)
    {M₁ : C.RightModule} {M₂ : D.RightModule} (φM : M₁.Hom (F.restrictRight M₂))
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} (φL : L₁.Hom (F.restrictLeft L₂))
    (s : ℕ) (x : (barLayer M₁ L₁ s).V) :
    (F.pushBarTensor φM φL).f (barLayerIncl M₁ L₁ s x) =
      barLayerIncl M₂ L₂ s ((F.pushBarLayer φM φL s).f x) :=
  (congrArg (F.pushBarTensor φM φL).f (barLayerIncl_eq M₁ L₁ s x)).trans
    ((F.pushBarSum_incl φM φL s x).trans (barLayerIncl_eq M₂ L₂ s _).symm)

theorem DGFunctor.pushBarTensor_id {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
    (z : (barTensor M L).V) :
    ((DGFunctor.id C).pushBarTensor (DGFunctor.idRightHom M) (DGFunctor.idLeftHom L)).f z = z := by
  let φM := DGFunctor.idRightHom M
  let φL := DGFunctor.idLeftHom L
  suffices h : ((DGFunctor.id C).pushBarSum φM φL).f =
      (LinearMap.id : (barSum M L).V →ₗ[k] (barSum M L).V) from
    LinearMap.congr_fun h z
  refine barSum_ext fun s x => ?_
  change ((DGFunctor.id C).pushBarSum φM φL).f (barSumIncl M L s x) = barSumIncl M L s x
  rw [(DGFunctor.id C).pushBarSum_incl φM φL s x]
  refine congrArg (barSumIncl M L s) ?_
  refine LinearMap.congr_fun
    (layerW_ext (f := ((DGFunctor.id C).pushBarLayer φM φL s).f) (g := LinearMap.id)
      fun c m t => ?_) x
  exact ((DGFunctor.id C).pushBarLayer_gen φM φL s c m t).trans
    (congrArg (layerGen M (barT L s) c m) (DGFunctor.pushBarT_id L s c t))

theorem DGFunctor.pushBarTensor_comp {C D E : DGCat k} (F : DGFunctor C D) (G : DGFunctor D E)
    {M₁ : C.RightModule} {M₂ : D.RightModule} {M₃ : E.RightModule}
    (φM₁ : M₁.Hom (F.restrictRight M₂)) (φM₂ : M₂.Hom (G.restrictRight M₃))
    {L₁ : C.LeftModule} {L₂ : D.LeftModule} {L₃ : E.LeftModule}
    (φL₁ : L₁.Hom (F.restrictLeft L₂)) (φL₂ : L₂.Hom (G.restrictLeft L₃))
    (z : (barTensor M₁ L₁).V) :
    (G.pushBarTensor φM₂ φL₂).f ((F.pushBarTensor φM₁ φL₁).f z) =
      ((DGFunctor.compFunctor G F).pushBarTensor (DGFunctor.compRightHom F G φM₁ φM₂)
        (DGFunctor.compLeftHom F G φL₁ φL₂)).f z := by
  let φM₁₂ := DGFunctor.compRightHom F G φM₁ φM₂
  let φL₁₂ := DGFunctor.compLeftHom F G φL₁ φL₂
  suffices h : (G.pushBarSum φM₂ φL₂).f ∘ₗ (F.pushBarSum φM₁ φL₁).f =
      ((DGFunctor.compFunctor G F).pushBarSum φM₁₂ φL₁₂).f from LinearMap.congr_fun h z
  refine barSum_ext fun s x => ?_
  change (G.pushBarSum φM₂ φL₂).f ((F.pushBarSum φM₁ φL₁).f (barSumIncl M₁ L₁ s x)) =
    ((DGFunctor.compFunctor G F).pushBarSum φM₁₂ φL₁₂).f (barSumIncl M₁ L₁ s x)
  rw [F.pushBarSum_incl, G.pushBarSum_incl, (DGFunctor.compFunctor G F).pushBarSum_incl]
  refine congrArg (barSumIncl M₃ L₃ s) ?_
  refine LinearMap.congr_fun
    (layerW_ext (f := (G.pushBarLayer φM₂ φL₂ s).f ∘ₗ (F.pushBarLayer φM₁ φL₁ s).f)
      (g := ((DGFunctor.compFunctor G F).pushBarLayer φM₁₂ φL₁₂ s).f)
      fun c m t => ?_) x
  exact (congrArg (G.pushBarLayer φM₂ φL₂ s).f (F.pushBarLayer_gen φM₁ φL₁ s c m t)).trans
    ((G.pushBarLayer_gen φM₂ φL₂ s (F.obj c) ((φM₁.app c).f m) _).trans
      ((congrArg (layerGen M₃ (barT L₃ s) (G.obj (F.obj c)) _)
        (DGFunctor.pushBarT_comp F G φL₁ φL₂ s c t)).trans
        ((DGFunctor.compFunctor G F).pushBarLayer_gen φM₁₂ φL₁₂ s c m t).symm))

end ExoticS4.DGCat

namespace ExoticS4.Strict

open TensorProduct DirectSum DGCat

variable {k : Type} [CommRing k]

/-- External tensor product of strict bimodules over `C₁.tensor C₂` and `D₁.tensor D₂`. -/
def Bimodule.boxtimes {C₁ D₁ C₂ D₂ : DGCat k} (P₁ : Bimodule C₁ D₁) (P₂ : Bimodule C₂ D₂) :
    Bimodule (C₁.tensor C₂) (D₁.tensor D₂) where
  right d := (P₁.right d.1).boxtimes (P₂.right d.2)
  act c d e := ((P₁.left c.1).boxtimes (P₂.left c.2)).act d e
  id_act c d := ((P₁.left c.1).boxtimes (P₂.left c.2)).id_act d
  act_act c d e f := ((P₁.left c.1).boxtimes (P₂.left c.2)).act_act d e f
  commute a b d e := by
    intro gg xx ff
    let rAct₁ := boxtimesRightActHom (P₁.right d.1) (P₂.right d.2) a b
    let rAct₂ := boxtimesRightActHom (P₁.right e.1) (P₂.right e.2) a b
    let lhsMap : (((D₁.Hom d.1 e.1).tensor (D₂.Hom d.2 e.2)).tensor
        ((P₁.obj b.1 d.1).tensor (P₂.obj b.2 d.2))).V →ₗ[k]
        ((C₁.Hom a.1 b.1).tensor (C₂.Hom a.2 b.2)).V →ₗ[k]
        ((P₁.obj a.1 e.1).tensor (P₂.obj a.2 e.2)).V :=
      LinearMap.compr₂ (TensorProduct.mk k _ _)
        ((boxtimesActHom (P₁.left a.1) (P₂.left a.2) d e).f ∘ₗ
          TensorProduct.map LinearMap.id rAct₁.f ∘ₗ
          (TensorProduct.assoc k _ _ _).toLinearMap)
    let rhsMap : (((D₁.Hom d.1 e.1).tensor (D₂.Hom d.2 e.2)).tensor
        ((P₁.obj b.1 d.1).tensor (P₂.obj b.2 d.2))).V →ₗ[k]
        ((C₁.Hom a.1 b.1).tensor (C₂.Hom a.2 b.2)).V →ₗ[k]
        ((P₁.obj a.1 e.1).tensor (P₂.obj a.2 e.2)).V :=
      LinearMap.compr₂ (TensorProduct.mk k _ _)
        (rAct₂.f ∘ₗ
          TensorProduct.map (boxtimesActHom (P₁.left b.1) (P₂.left b.2) d e).f LinearMap.id)
    suffices heq : lhsMap = rhsMap from
      LinearMap.congr_fun (LinearMap.congr_fun heq (gg ⊗ₜ xx)) ff
    refine GComplex.tensor_hom_ext₂ (D₁.Hom d.1 e.1) (D₂.Hom d.2 e.2)
      (P₁.obj b.1 d.1) (P₂.obj b.2 d.2)
      fun hg₁ qg₁ hg₂ qg₂ hx₁ qx₁ hx₂ qx₂ g₁ g₂ x₁ x₂ _ hg₂_mem hx₁_mem hx₂_mem => ?_
    refine GComplex.tensor_hom_ext (C₁.Hom a.1 b.1) (C₂.Hom a.2 b.2)
      fun hf₁ qf₁ hf₂ qf₂ f₁ f₂ hf₁_mem _ => ?_
    have hx₁f : ((P₁.right d.1).act a.1 b.1).f (x₁ ⊗ₜ f₁) ∈
        (P₁.obj a.1 d.1).deg (hx₁ + hf₁) (qx₁ + qf₁) :=
      (P₁.right d.1).actR_mem a.1 b.1 hx₁_mem hf₁_mem rfl rfl
    have hg₂x : (P₂.act b.2 d.2 e.2).f (g₂ ⊗ₜ x₂) ∈
        (P₂.obj b.2 e.2).deg (hg₂ + hx₂) (qg₂ + qx₂) :=
      (P₂.left b.2).actL_mem d.2 e.2 hg₂_mem hx₂_mem rfl rfl
    have hL : lhsMap ((g₁ ⊗ₜ g₂) ⊗ₜ (x₁ ⊗ₜ x₂)) (f₁ ⊗ₜ f₂) =
        (Int.negOnePow (hx₂ * hf₁ + hg₂ * (hx₁ + hf₁)) : ℤ) •
          ((P₁.act a.1 d.1 e.1).f (g₁ ⊗ₜ ((P₁.right d.1).act a.1 b.1).f (x₁ ⊗ₜ f₁)) ⊗ₜ
            (P₂.act a.2 d.2 e.2).f (g₂ ⊗ₜ ((P₂.right d.2).act a.2 b.2).f (x₂ ⊗ₜ f₂)) :
            ((P₁.obj a.1 e.1).tensor (P₂.obj a.2 e.2)).V) := by
      change (boxtimesActHom (P₁.left a.1) (P₂.left a.2) d e).f
        ((g₁ ⊗ₜ g₂) ⊗ₜ rAct₁.f ((x₁ ⊗ₜ x₂) ⊗ₜ (f₁ ⊗ₜ f₂))) = _
      refine (congrArg (boxtimesActHom (P₁.left a.1) (P₂.left a.2) d e).f
        (congrArg ((g₁ ⊗ₜ[k] g₂) ⊗ₜ[k] ·)
          (boxtimesRightActHom_tmul (P₁.right d.1) (P₂.right d.2)
            a b x₁ f₂ hx₂_mem hf₁_mem))).trans ?_
      refine (congrArg (boxtimesActHom (P₁.left a.1) (P₂.left a.2) d e).f
        (map_zsmul (TensorProduct.mk k _ _ (g₁ ⊗ₜ[k] g₂)) _ _)).trans ?_
      refine (map_zsmul (boxtimesActHom (P₁.left a.1) (P₂.left a.2) d e).f _ _).trans ?_
      refine (congrArg ((Int.negOnePow (hx₂ * hf₁) : ℤ) • ·)
        (boxtimesActHom_tmul (P₁.left a.1) (P₂.left a.2) d e g₁ _ hg₂_mem hx₁f)).trans ?_
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
      rfl
    have hR : rhsMap ((g₁ ⊗ₜ g₂) ⊗ₜ (x₁ ⊗ₜ x₂)) (f₁ ⊗ₜ f₂) =
        (Int.negOnePow (hg₂ * hx₁ + (hg₂ + hx₂) * hf₁) : ℤ) •
          (((P₁.right e.1).act a.1 b.1).f ((P₁.act b.1 d.1 e.1).f (g₁ ⊗ₜ x₁) ⊗ₜ f₁) ⊗ₜ
            ((P₂.right e.2).act a.2 b.2).f ((P₂.act b.2 d.2 e.2).f (g₂ ⊗ₜ x₂) ⊗ₜ f₂) :
            ((P₁.obj a.1 e.1).tensor (P₂.obj a.2 e.2)).V) := by
      change rAct₂.f
        ((boxtimesActHom (P₁.left b.1) (P₂.left b.2) d e).f ((g₁ ⊗ₜ g₂) ⊗ₜ (x₁ ⊗ₜ x₂)) ⊗ₜ
          (f₁ ⊗ₜ f₂)) = _
      refine (congrArg rAct₂.f
        (congrArg (· ⊗ₜ[k] (f₁ ⊗ₜ[k] f₂))
          (boxtimesActHom_tmul (P₁.left b.1) (P₂.left b.2) d e g₁ x₂ hg₂_mem hx₁_mem))).trans ?_
      refine (congrArg rAct₂.f
        (map_zsmul ((TensorProduct.mk k _ _).flip (f₁ ⊗ₜ[k] f₂)) _ _)).trans ?_
      refine (map_zsmul rAct₂.f _ _).trans ?_
      refine (congrArg ((Int.negOnePow (hg₂ * hx₁) : ℤ) • ·)
        (boxtimesRightActHom_tmul (P₁.right e.1) (P₂.right e.2) a b _ f₂ hg₂x hf₁_mem)).trans ?_
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
      rfl
    have hexp : hx₂ * hf₁ + hg₂ * (hx₁ + hf₁) = hg₂ * hx₁ + (hg₂ + hx₂) * hf₁ := by ring
    exact hL.trans ((congrArg₂ (· • ·) (by rw [hexp])
      (congrArg₂ (· ⊗ₜ ·)
        (P₁.commute _ _ _ _ g₁ x₁ f₁) (P₂.commute _ _ _ _ g₂ x₂ f₂))).trans hR.symm)

end ExoticS4.Strict
