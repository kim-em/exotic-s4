/-
Simplicial objects in bigraded complexes and the universal Eilenberg–Zilber
deformation retract (shuffle, Alexander–Whitney, and contracting homotopy).
Route S K.9; F l.254–266, 562–576; X l.4115–4127.
-/
module

public import ExoticS4.Lib.Strict.TraceShuffleNormalized
public import ExoticS4.Lib.Strict.SimplexHom
public import ExoticS4.Lib.Homological.DeformationRetract

/-!
# Simplicial bigraded complexes and the Eilenberg–Zilber deformation retract

A `SimplicialGComplex k` is a contravariant functor from the finite nonempty
ordinals `SimplexHom m n = (Fin (m + 1) →o Fin (n + 1))` to bigraded chain
maps `GComplex.Hom`. Any `SimplicialData k` (face and degeneracy chain maps
satisfying the five simplicial identities) extends uniquely to a
`SimplicialGComplex k` via canonical epi–mono factorization.

For any two simplicial bigraded complexes `X` and `Y`, we construct the total
complex `tot X`, the Eilenberg–Zilber shuffle `ezHom X Y`, the Alexander–Whitney
chain map `awHom X Y`, and the universal Eilenberg–MacLane contracting homotopy
`ezHomotopy X Y` of bidegree `(-1, 0)` satisfying:
- `d ∘ h + h ∘ d = id - ez ∘ aw` strictly on `tot (diagProd X Y)`;
- `aw ∘ ez = id` modulo degenerate chains;
- `aw` and `h` preserve degenerate chains, descending to any normalized quotient.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.Simplicial

open TensorProduct DirectSum GComplex

/-! ### `GComplex` helpers: `shiftN`, `zsmul`, `sum`, `sgnPow` -/

section GComplexHelpers

variable {k : Type} [CommRing k]

/-- Shift a `GComplex` by `n : ℕ`, keeping the carrier definitionally equal. -/
def shiftN (A : GComplex k) (n : ℕ) : GComplex k where
  V := A.V
  acg := A.acg
  mod := A.mod
  deg h q := A.deg (h + n) q
  d := ((Int.negOnePow n : ℤ) : k) • A.d
  sgn := ((Int.negOnePow n : ℤ) : k) • A.sgn
  isInternal := A.isInternal_reindex
    ⟨fun p => (p.1 + n, p.2), fun p => (p.1 - n, p.2),
      fun p => by simp, fun p => by simp⟩
  d_sq := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, A.d_d, smul_zero,
      LinearMap.zero_apply]
  d_deg h q x hx := by
    change ((Int.negOnePow n : ℤ) : k) • A.d x ∈ A.deg (h + 1 + n) q
    rw [show h + 1 + n = h + n + 1 by ring]
    exact Submodule.smul_mem _ _ (A.d_deg (h + n) q x hx)
  sgn_deg h q x hx := by
    change ((Int.negOnePow n : ℤ) : k) • A.sgn x = (Int.negOnePow h : ℤ) • x
    rw [A.sgn_deg (h + n) q x hx, Int.cast_smul_eq_zsmul, smul_smul, ← Units.val_mul,
      ← Int.negOnePow_add]
    have hexp : (n : ℤ) + (h + n) = h + 2 * n := by ring
    rw [hexp, Int.negOnePow_add, Int.negOnePow_even (2 * n) (even_two_mul _), mul_one]

/-- Parity operator raised to `n : ℕ`: identity for even `n`, `A.sgn` for odd `n`. -/
def sgnPow (A : GComplex k) (n : ℕ) : A.V →ₗ[k] A.V :=
  if n % 2 = 0 then LinearMap.id else A.sgn

theorem sgnPow_deg (A : GComplex k) (n : ℕ) {h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q) :
    sgnPow A n x = (Int.negOnePow (n * h) : ℤ) • x := by
  dsimp [sgnPow]
  split_ifs with hn
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
    subst hm
    have he : ((2 * m : ℕ) : ℤ) * h = 2 * (m * h) := by push_cast; ring
    rw [LinearMap.id_apply, he, Int.negOnePow_even _ (even_two_mul _), Units.val_one, one_smul]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    subst hm
    have he : ((2 * m + 1 : ℕ) : ℤ) * h = h + 2 * (m * h) := by push_cast; ring
    rw [A.sgn_deg h q x hx, he, Int.negOnePow_add, Int.negOnePow_even _ (even_two_mul _), mul_one]

theorem sgnPow_mem (A : GComplex k) (n : ℕ) {h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q) :
    sgnPow A n x ∈ A.deg h q := by
  rw [sgnPow_deg A n hx]; exact zsmul_mem hx _

theorem sgnPow_comp_sgnPow (A : GComplex k) (n : ℕ) :
    sgnPow A n ∘ₗ sgnPow A n = LinearMap.id := by
  dsimp [sgnPow]; split_ifs
  · exact LinearMap.id_comp _
  · exact A.sgn_comp_sgn

theorem sgnPow_d (A : GComplex k) (n : ℕ) (x : A.V) :
    sgnPow A n (A.d x) = ((Int.negOnePow n : ℤ) : k) • A.d (sgnPow A n x) := by
  dsimp [sgnPow]
  split_ifs with hn
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 2 * m := ⟨n / 2, by omega⟩
    subst hm
    rw [LinearMap.id_apply, LinearMap.id_apply, show ((2 * m : ℕ) : ℤ) = 2 * m by push_cast; rfl,
      Int.negOnePow_even _ (even_two_mul _), Units.val_one, Int.cast_one, one_smul]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    subst hm
    rw [A.sgn_d, show ((2 * m + 1 : ℕ) : ℤ) = 1 + 2 * m by push_cast; ring,
      Int.negOnePow_add, Int.negOnePow_even _ (even_two_mul _), mul_one,
      Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul]

/-- Shift-tensor comparison `(A[r]) ⊗ (B[s]) → (A ⊗ B)[r + s]`, sending `x ⊗ y ↦ sgn^s(x) ⊗ y`. -/
def shiftTensorHom (A B : GComplex k) (r s : ℕ) :
    GComplex.Hom ((shiftN A r).tensor (shiftN B s)) (shiftN (A.tensor B) (r + s)) where
  f := TensorProduct.map (sgnPow A s) LinearMap.id
  comm := by
    refine GComplex.tensor_hom_ext (shiftN A r) (shiftN B s) fun hx qx hy qy x y hx_mem hy_mem => ?_
    let x' : A.V := x
    let y' : B.V := y
    change TensorProduct.map (sgnPow A s) LinearMap.id
        ((((Int.negOnePow r : ℤ) : k) • A.d x') ⊗ₜ[k] y' +
          (((Int.negOnePow r : ℤ) : k) • A.sgn x') ⊗ₜ[k] (((Int.negOnePow s : ℤ) : k) • B.d y')) =
      ((Int.negOnePow (r + s : ℕ) : ℤ) : k) •
        (A.d (sgnPow A s x') ⊗ₜ[k] y' + A.sgn (sgnPow A s x') ⊗ₜ[k] B.d y')
    have h1 : sgnPow A s (((Int.negOnePow r : ℤ) : k) • A.d x') =
        ((Int.negOnePow (r + s : ℕ) : ℤ) : k) • A.d (sgnPow A s x') := by
      rw [map_smul, sgnPow_d, smul_smul, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
        ← Nat.cast_add]
    have h2 : sgnPow A s (((Int.negOnePow r : ℤ) : k) • A.sgn x') =
        ((Int.negOnePow r : ℤ) : k) • A.sgn (sgnPow A s x') := by
      rw [map_smul]
      congr 1
      dsimp [sgnPow]; split_ifs
      · rfl
      · rfl
    have h3 : (((Int.negOnePow r : ℤ) : k) • A.sgn (sgnPow A s x')) ⊗ₜ[k]
        (((Int.negOnePow s : ℤ) : k) • B.d y') =
        ((Int.negOnePow (r + s : ℕ) : ℤ) : k) • (A.sgn (sgnPow A s x') ⊗ₜ[k] B.d y') := by
      rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm,
        ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Nat.cast_add]
    rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.id_apply, h1, h2, ← TensorProduct.smul_tmul', h3, smul_add]
  deg_le h q := GComplex.tensorDeg_le (shiftN A r) (shiftN B s) fun h₁ q₁ x y hx hy => by
    change (sgnPow A s x) ⊗ₜ[k] (y : B.V) ∈ (A.tensor B).deg (h + (r + s : ℕ)) q
    exact GComplex.tmul_mem_tensorDeg A B (sgnPow_mem A s hx) hy (by push_cast; ring) (by omega)

/-- Inverse shift-tensor comparison `(A ⊗ B)[r + s] → (A[r]) ⊗ (B[s])`. -/
def shiftTensorHomInv (A B : GComplex k) (r s : ℕ) :
    GComplex.Hom (shiftN (A.tensor B) (r + s)) ((shiftN A r).tensor (shiftN B s)) where
  f := TensorProduct.map (sgnPow A s) LinearMap.id
  comm := by
    have hinv : ∀ z : A.V ⊗[k] B.V,
        TensorProduct.map (sgnPow A s) (LinearMap.id : B.V →ₗ[k] B.V)
          (TensorProduct.map (sgnPow A s) LinearMap.id z) = z := by
      intro z
      have h : TensorProduct.map (sgnPow A s) (LinearMap.id : B.V →ₗ[k] B.V) ∘ₗ
          TensorProduct.map (sgnPow A s) LinearMap.id = LinearMap.id := by
        rw [← TensorProduct.map_comp, sgnPow_comp_sgnPow, LinearMap.id_comp, TensorProduct.map_id]
      exact LinearMap.congr_fun h z
    refine LinearMap.ext fun z => ?_
    change TensorProduct.map (sgnPow A s) LinearMap.id ((shiftN (A.tensor B) (r + s)).d z) =
      ((shiftN A r).tensor (shiftN B s)).d (TensorProduct.map (sgnPow A s) LinearMap.id z)
    have hc := (shiftTensorHom A B r s).comm_apply
      (TensorProduct.map (sgnPow A s) LinearMap.id z)
    change TensorProduct.map (sgnPow A s) LinearMap.id
        (((shiftN A r).tensor (shiftN B s)).d (TensorProduct.map (sgnPow A s) LinearMap.id z)) =
      (shiftN (A.tensor B) (r + s)).d
        (TensorProduct.map (sgnPow A s) LinearMap.id
          (TensorProduct.map (sgnPow A s) LinearMap.id z)) at hc
    rw [hinv z] at hc
    have hc' := congrArg (TensorProduct.map (sgnPow A s) (LinearMap.id : B.V →ₗ[k] B.V)) hc
    exact hc'.symm.trans (hinv _)
  deg_le h q := GComplex.tensorDeg_le A B (h := h + (r + s : ℕ)) (q := q) fun h₁ q₁ x y hx hy => by
    change (sgnPow A s x) ⊗ₜ[k] y ∈ ((shiftN A r).tensor (shiftN B s)).deg h q
    have hx' : sgnPow A s x ∈ (shiftN A r).deg (h₁ - r) q₁ := by
      change sgnPow A s x ∈ A.deg (h₁ - r + r) q₁
      rw [sub_add_cancel]; exact sgnPow_mem A s hx
    have hy' : y ∈ (shiftN B s).deg (h + (r + s : ℕ) - h₁ - s) (q - q₁) := by
      change y ∈ B.deg (h + (r + s : ℕ) - h₁ - s + s) (q - q₁)
      rwa [sub_add_cancel]
    exact GComplex.tmul_mem_tensorDeg (shiftN A r) (shiftN B s) hx' hy'
      (by push_cast; ring) (by omega)

theorem shiftTensorHom_comp_inv (A B : GComplex k) (r s : ℕ) :
    (shiftTensorHom A B r s).comp (shiftTensorHomInv A B r s) = GComplex.Hom.id _ := by
  refine GComplex.Hom.ext (LinearMap.ext fun z => ?_)
  have h : TensorProduct.map (sgnPow A s) (LinearMap.id : B.V →ₗ[k] B.V) ∘ₗ
      TensorProduct.map (sgnPow A s) LinearMap.id = LinearMap.id := by
    rw [← TensorProduct.map_comp, sgnPow_comp_sgnPow, LinearMap.id_comp, TensorProduct.map_id]
  exact LinearMap.congr_fun h z

theorem shiftTensorHomInv_comp (A B : GComplex k) (r s : ℕ) :
    (shiftTensorHomInv A B r s).comp (shiftTensorHom A B r s) = GComplex.Hom.id _ := by
  refine GComplex.Hom.ext (LinearMap.ext fun z => ?_)
  have h : TensorProduct.map (sgnPow A s) (LinearMap.id : B.V →ₗ[k] B.V) ∘ₗ
      TensorProduct.map (sgnPow A s) LinearMap.id = LinearMap.id := by
    rw [← TensorProduct.map_comp, sgnPow_comp_sgnPow, LinearMap.id_comp, TensorProduct.map_id]
  exact LinearMap.congr_fun h z

/-- Zero chain map. -/
def homZero (A B : GComplex k) : GComplex.Hom A B where
  f := 0
  comm := by simp
  deg_le _ _ _ _ := zero_mem _

/-- Integer scalar multiple of a chain map. -/
def homZsmul {A B : GComplex k} (c : ℤ) (φ : GComplex.Hom A B) : GComplex.Hom A B where
  f := (c : k) • φ.f
  comm := by rw [LinearMap.smul_comp, φ.comm, LinearMap.comp_smul]
  deg_le h q _ hx := Submodule.smul_mem _ _ (φ.deg_le h q hx)

/-- `shiftN` functorially on chain maps. -/
def shiftNMap {A B : GComplex k} (n : ℕ) (φ : GComplex.Hom A B) :
    GComplex.Hom (shiftN A n) (shiftN B n) where
  f := φ.f
  comm := by
    change φ.f ∘ₗ (((Int.negOnePow n : ℤ) : k) • A.d) =
      (((Int.negOnePow n : ℤ) : k) • B.d) ∘ₗ φ.f
    rw [LinearMap.comp_smul, LinearMap.smul_comp, φ.comm]
  deg_le h q _ hx := φ.deg_le (h + n) q hx

/-- Finite sum of chain maps. -/
def homSum {ι : Type*} {A B : GComplex k} (s : Finset ι) (φ : ι → GComplex.Hom A B) :
    GComplex.Hom A B where
  f := ∑ i ∈ s, (φ i).f
  comm := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (φ i).comm_apply x
  deg_le h q x hx := by
    change (∑ i ∈ s, (φ i).f) x ∈ B.deg h q
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ => (φ i).deg_le h q hx

open Classical in
/-- Build a linear map out of `GComplex.sum I A` from its summand restrictions. -/
def sumLinearMap {I : Type} (A : I → GComplex k) {W : Type} [AddCommGroup W] [Module k W]
    (F : ∀ i, (A i).V →ₗ[k] W) : (GComplex.sum I A).V →ₗ[k] W :=
  DirectSum.toModule k I W F

theorem sumLinearMap_incl {I : Type} (A : I → GComplex k) {W : Type} [AddCommGroup W] [Module k W]
    (F : ∀ i, (A i).V →ₗ[k] W) (i : I) (x : (A i).V) :
    sumLinearMap A F (GComplex.sumIncl A i x) = F i x := by
  classical
  exact DirectSum.toModule_lof (M := fun j => (A j).V) k i x

/-- Membership in a submodule of a `GComplex.sum` checked on each summand inclusion. -/
theorem sum_mem_of_incl {I : Type} (A : I → GComplex k) {S : Submodule k (GComplex.sum I A).V}
    (h : ∀ i (x : (A i).V), GComplex.sumIncl A i x ∈ S) (z : (GComplex.sum I A).V) : z ∈ S := by
  have hq : S.mkQ = 0 := GComplex.sum_ext fun i x => (Submodule.mkQ_apply S _).trans
    ((Submodule.Quotient.mk_eq_zero S).2 (h i x))
  exact (Submodule.Quotient.mk_eq_zero S).1 (LinearMap.congr_fun hq z)

end GComplexHelpers

/-! ### Simplicial `GComplex` and extension from face/degeneracy data -/

/-- A simplicial object in bigraded complexes (contravariant functor from `SimplexHom`). -/
structure SimplicialGComplex (k : Type) [CommRing k] where
  /-- Complex of `n`-simplices. -/
  obj : ℕ → GComplex k
  /-- Functorial action of a simplex morphism. -/
  map : ∀ {m n : ℕ}, SimplexHom m n → GComplex.Hom (obj n) (obj m)
  map_id : ∀ n, map (SimplexHom.id n) = GComplex.Hom.id (obj n)
  map_comp : ∀ {l m n : ℕ} (β : SimplexHom m n) (α : SimplexHom l m),
    map (β.comp α) = (map α).comp (map β)

/-- Face and degeneracy data satisfying the five simplicial identities. -/
structure SimplicialData (k : Type) [CommRing k] where
  /-- Complex of `n`-simplices. -/
  obj : ℕ → GComplex k
  /-- Face chain maps `∂_i : X_{n + 1} → X_n`. -/
  face : ∀ (n : ℕ), Fin (n + 2) → GComplex.Hom (obj (n + 1)) (obj n)
  /-- Degeneracy chain maps `s_j : X_n → X_{n + 1}`. -/
  degen : ∀ (n : ℕ), Fin (n + 1) → GComplex.Hom (obj n) (obj (n + 1))
  face_face : ∀ {n : ℕ} {i j : Fin (n + 2)}, i ≤ j →
    (face n i).comp (face (n + 1) j.succ) = (face n j).comp (face (n + 1) i.castSucc)
  face_degen_le : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, i ≤ j.castSucc →
    (face (n + 1) i.castSucc).comp (degen (n + 1) j.succ) = (degen n j).comp (face n i)
  face_degen_self : ∀ {n : ℕ} (j : Fin (n + 1)),
    (face n j.castSucc).comp (degen n j) = GComplex.Hom.id (obj n)
  face_degen_succ : ∀ {n : ℕ} (j : Fin (n + 1)),
    (face n j.succ).comp (degen n j) = GComplex.Hom.id (obj n)
  face_degen_gt : ∀ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}, j.castSucc < i →
    (face (n + 1) i.succ).comp (degen (n + 1) j.castSucc) = (degen n j).comp (face n i)
  degen_degen : ∀ {n : ℕ} {i j : Fin (n + 1)}, i ≤ j →
    (degen (n + 1) j.succ).comp (degen n i) = (degen (n + 1) i.castSucc).comp (degen n j)

namespace SimplicialData

variable {k : Type} [CommRing k] (X : SimplicialData k)

/-- Elements of `Fin (n + 1)` missed by `α : SimplexHom a n`. -/
def missingSet {a n : ℕ} (α : SimplexHom a n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => ∀ x, α x ≠ i

theorem missingSet_nonempty {a n : ℕ} (α : SimplexHom a n) (h : a < n) :
    (missingSet α).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsurj : Function.Surjective α := by
    intro i
    by_contra hnot
    have hmem : i ∈ missingSet α := by
      simp only [missingSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx; exact hnot ⟨x, hx⟩
    rw [hemp] at hmem; exact Finset.notMem_empty i hmem
  have := SimplexHom.le_of_surjective α hsurj
  omega

/-- Evaluate an injective simplex morphism on `SimplicialData` by peeling off the largest missed
index. -/
def evalMono : ∀ {a n : ℕ} (α : SimplexHom a n), Function.Injective α →
    GComplex.Hom (X.obj n) (X.obj a)
  | a, 0, α, hα => by
    have ha : a = 0 := Nat.eq_zero_of_le_zero (SimplexHom.le_of_injective α hα)
    subst ha; exact GComplex.Hom.id (X.obj 0)
  | a, n + 1, α, hα =>
    if h : a = n + 1 then
      h ▸ GComplex.Hom.id (X.obj (n + 1))
    else
      have hlt : a < n + 1 := lt_of_le_of_ne (SimplexHom.le_of_injective α hα) h
      let i₀ := (missingSet α).max' (missingSet_nonempty α hlt)
      have hi₀ : ∀ x, α x ≠ i₀ :=
        (Finset.mem_filter.1 (Finset.max'_mem _ (missingSet_nonempty α hlt))).2
      (evalMono (SimplexHom.unface i₀ α hi₀) (SimplexHom.unface_injective i₀ α hi₀ hα)).comp
        (X.face n i₀)

private theorem evalMono_id (n : ℕ) :
    X.evalMono (SimplexHom.id n) Function.injective_id = GComplex.Hom.id (X.obj n) := by
  cases n with
  | zero => rfl
  | succ n => simp [evalMono]

private theorem evalMono_eq_id {a n : ℕ} (h : a = n) (α : SimplexHom a n)
    (hα : Function.Injective α) :
    X.evalMono α hα = h ▸ GComplex.Hom.id (X.obj n) := by
  subst h
  have : α = SimplexHom.id a := SimplexHom.injective_eq_id α hα
  subst this
  exact X.evalMono_id a

private theorem evalMono_congr {a n : ℕ} {α β : SimplexHom a n} (h : α = β)
    (hα : Function.Injective α) (hβ : Function.Injective β) :
    X.evalMono α hα = X.evalMono β hβ := by
  subst h; rfl

private theorem evalMono_comp_coface :
    ∀ {a n : ℕ} (α : SimplexHom a n) (hα : Function.Injective α) (i : Fin (n + 2)),
      X.evalMono ((SimplexHom.coface n i).comp α) ((SimplexHom.coface_injective n i).comp hα) =
        (X.evalMono α hα).comp (X.face n i)
  | a, n, α, hα, i => by
    have hle : a ≤ n := SimplexHom.le_of_injective α hα
    have hne : a ≠ n + 1 := by omega
    have hlt : a < n + 1 := by omega
    set β := (SimplexHom.coface n i).comp α
    have hβ : Function.Injective β := (SimplexHom.coface_injective n i).comp hα
    set i₀ := (missingSet β).max' (missingSet_nonempty β hlt)
    have hi₀ : ∀ x, β x ≠ i₀ :=
      (Finset.mem_filter.1 (Finset.max'_mem _ (missingSet_nonempty β hlt))).2
    have hstep : X.evalMono β hβ =
        (X.evalMono (SimplexHom.unface i₀ β hi₀)
          (SimplexHom.unface_injective i₀ β hi₀ hβ)).comp (X.face n i₀) := by
      simp only [evalMono, hne, ↓reduceDIte, i₀]
    rw [hstep]
    have himem : i ∈ missingSet β := by
      simp only [missingSet, Finset.mem_filter, Finset.mem_univ, true_and]
      intro x; exact SimplexHom.coface_ne n i (α x)
    have hige : i ≤ i₀ := Finset.le_max' _ i himem
    rcases eq_or_lt_of_le hige with hi_eq | hilt
    · have hunf : SimplexHom.unface i₀ β hi₀ = α := by
        ext x
        apply congrArg Fin.val
        apply SimplexHom.coface_injective n i
        have hc := congrFun (congrArg DFunLike.coe (SimplexHom.coface_comp_unface i₀ β hi₀)) x
        simpa [hi_eq, β] using hc
      have hface : X.face n i₀ = X.face n i := congrArg (X.face n) hi_eq.symm
      rw [hface]
      congr 1
      exact X.evalMono_congr hunf _ hα
    · cases n with
      | zero =>
        exfalso
        have ha0 : a = 0 := Nat.eq_zero_of_le_zero hle
        subst ha0
        have hi0 : i.val = 0 := by omega
        have hi1 : i₀.val = 1 := by omega
        have h0 := hi₀ 0
        have hα0 : (α 0).val = 0 := by omega
        apply h0
        apply Fin.ext
        change (if (α 0).val < i.val then (α 0).val else (α 0).val + 1) = i₀.val
        split_ifs <;> omega
      | succ m =>
        let j : Fin (m + 2) := ⟨i₀.val - 1, by omega⟩
        have hj_succ : j.succ = i₀ := Fin.ext (by dsimp [j]; omega)
        let i' : Fin (m + 2) := ⟨i.val, by omega⟩
        have hi'_cast : i'.castSucc = i := Fin.ext rfl
        have hij : i' ≤ j := by change i.val ≤ i₀.val - 1; omega
        have hj_miss : ∀ x, α x ≠ j := by
          intro x hxj
          apply hi₀ x
          apply Fin.ext
          change (if (α x).val < i.val then (α x).val else (α x).val + 1) = i₀.val
          have : (α x).val = j.val := congrArg Fin.val hxj
          dsimp [j] at this
          split_ifs <;> omega
        let α' := SimplexHom.unface j α hj_miss
        have hα' : Function.Injective α' := SimplexHom.unface_injective j α hj_miss hα
        have hα_eq : (SimplexHom.coface m j).comp α' = α :=
          SimplexHom.coface_comp_unface j α hj_miss
        have hunf_eq : SimplexHom.unface i₀ β hi₀ = (SimplexHom.coface m i').comp α' := by
          ext x
          apply congrArg Fin.val
          apply SimplexHom.coface_injective (m + 1) i₀
          have h1 := congrFun (congrArg DFunLike.coe (SimplexHom.coface_comp_unface i₀ β hi₀)) x
          change ((SimplexHom.coface (m + 1) i₀).comp (SimplexHom.unface i₀ β hi₀)) x = _
          rw [h1]
          change ((SimplexHom.coface (m + 1) i).comp α) x =
            ((SimplexHom.coface (m + 1) i₀).comp ((SimplexHom.coface m i').comp α')) x
          rw [← hα_eq, ← SimplexHom.comp_assoc, ← SimplexHom.comp_assoc, ← hi'_cast, ← hj_succ,
            SimplexHom.coface_comp_coface hij]
        have hih1 := evalMono_comp_coface α' hα' i'
        have hih2 := evalMono_comp_coface α' hα' j
        have hleft : X.evalMono (SimplexHom.unface i₀ β hi₀)
            (SimplexHom.unface_injective i₀ β hi₀ hβ) =
            (X.evalMono α' hα').comp (X.face m i') := by
          simpa [hunf_eq] using hih1
        have hright : X.evalMono α hα = (X.evalMono α' hα').comp (X.face m j) := by
          simpa [hα_eq] using hih2
        rw [hleft, hright, ← hj_succ, ← hi'_cast]
        ext z
        change (X.evalMono α' hα').f ((X.face m i').f ((X.face (m + 1) j.succ).f z)) =
          (X.evalMono α' hα').f ((X.face m j).f ((X.face (m + 1) i'.castSucc).f z))
        exact congrArg (X.evalMono α' hα').f
          (congrFun (congrArg (fun h => h.f) (X.face_face hij)) z)
termination_by _ n _ _ _ => n

/-- Adjacent repeated indices of `α : SimplexHom (m + 1) k`. -/
def repeatSet {m k : ℕ} (α : SimplexHom (m + 1) k) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun j => α j.castSucc = α j.succ

theorem repeatSet_nonempty {m k : ℕ} (α : SimplexHom (m + 1) k) (h : k < m + 1) :
    (repeatSet α).Nonempty := by
  obtain ⟨j, hj⟩ := SimplexHom.isDegenerate_of_gt α h
  exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩

/-- Evaluate a surjective simplex morphism on `SimplicialData` by peeling off the smallest repeated
index. -/
def evalEpi : ∀ {m a : ℕ} (α : SimplexHom m a), Function.Surjective α →
    GComplex.Hom (X.obj a) (X.obj m)
  | 0, a, α, hα => by
    have ha : a = 0 := Nat.eq_zero_of_le_zero (SimplexHom.le_of_surjective α hα)
    subst ha; exact GComplex.Hom.id (X.obj 0)
  | m + 1, a, α, hα =>
    if h : a = m + 1 then
      h ▸ GComplex.Hom.id (X.obj (m + 1))
    else
      have hlt : a < m + 1 := lt_of_le_of_ne (SimplexHom.le_of_surjective α hα) h
      let j₀ := (repeatSet α).min' (repeatSet_nonempty α hlt)
      have hj₀ : α j₀.castSucc = α j₀.succ :=
        (Finset.mem_filter.1 (Finset.min'_mem _ (repeatSet_nonempty α hlt))).2
      have hsurj' : Function.Surjective (α.comp (SimplexHom.coface m j₀.castSucc)) := by
        intro y
        obtain ⟨x, rfl⟩ := hα y
        refine ⟨SimplexHom.codegen m j₀ x, ?_⟩
        exact congrFun (congrArg DFunLike.coe (SimplexHom.factor_codegen α j₀ hj₀)) x
      (X.degen m j₀).comp (evalEpi (α.comp (SimplexHom.coface m j₀.castSucc)) hsurj')

private theorem evalEpi_id (n : ℕ) :
    X.evalEpi (SimplexHom.id n) Function.surjective_id = GComplex.Hom.id (X.obj n) := by
  cases n with
  | zero => rfl
  | succ n => simp [evalEpi]

private theorem evalEpi_eq_id {m a : ℕ} (h : a = m) (α : SimplexHom m a)
    (hα : Function.Surjective α) :
    X.evalEpi α hα = h ▸ GComplex.Hom.id (X.obj m) := by
  subst h
  have : α = SimplexHom.id a := SimplexHom.surjective_eq_id α hα
  subst this
  exact X.evalEpi_id a

private theorem evalEpi_congr {m a : ℕ} {α β : SimplexHom m a} (h : α = β)
    (hα : Function.Surjective α) (hβ : Function.Surjective β) :
    X.evalEpi α hα = X.evalEpi β hβ := by
  subst h; rfl

private theorem evalEpi_comp_codegen :
    ∀ {m a : ℕ} (α : SimplexHom m a) (hα : Function.Surjective α) (j : Fin (m + 1)),
      X.evalEpi (α.comp (SimplexHom.codegen m j))
        (hα.comp (SimplexHom.codegen_surjective m j)) =
        (X.degen m j).comp (X.evalEpi α hα)
  | m, a, α, hα, j => by
    have hle : a ≤ m := SimplexHom.le_of_surjective α hα
    have hne : a ≠ m + 1 := by omega
    have hlt : a < m + 1 := by omega
    set β := α.comp (SimplexHom.codegen m j)
    have hβ : Function.Surjective β := hα.comp (SimplexHom.codegen_surjective m j)
    set j₀ := (repeatSet β).min' (repeatSet_nonempty β hlt)
    have hj₀ : β j₀.castSucc = β j₀.succ :=
      (Finset.mem_filter.1 (Finset.min'_mem _ (repeatSet_nonempty β hlt))).2
    have hstep : X.evalEpi β hβ =
        (X.degen m j₀).comp (X.evalEpi (β.comp (SimplexHom.coface m j₀.castSucc)) (by
          intro y; obtain ⟨x, rfl⟩ := hβ y
          exact ⟨SimplexHom.codegen m j₀ x,
            congrFun (congrArg DFunLike.coe (SimplexHom.factor_codegen β j₀ hj₀)) x⟩)) := by
      simp only [evalEpi, hne, ↓reduceDIte, j₀]
    rw [hstep]
    have hjmem : j ∈ repeatSet β := by
      simp only [repeatSet, Finset.mem_filter, Finset.mem_univ, true_and]
      change α (SimplexHom.codegen m j j.castSucc) = α (SimplexHom.codegen m j j.succ)
      congr 1; apply Fin.ext; dsimp [SimplexHom.codegen]; split_ifs <;> omega
    have hjle : j₀ ≤ j := Finset.min'_le _ j hjmem
    rcases eq_or_lt_of_le hjle with hj_eq | hjlt
    · have hfac : β.comp (SimplexHom.coface m j₀.castSucc) = α := by
        dsimp [β]
        rw [hj_eq, SimplexHom.comp_assoc, SimplexHom.codegen_comp_coface_self, SimplexHom.comp_id]
      have hdeg : X.degen m j₀ = X.degen m j := congrArg (X.degen m) hj_eq
      rw [hdeg]
      congr 1
      exact X.evalEpi_congr hfac _ hα
    · cases m with
      | zero => omega
      | succ r =>
        let j₀' : Fin (r + 1) := ⟨j₀.val, by omega⟩
        have hj₀'_cast : j₀'.castSucc = j₀ := Fin.ext rfl
        let j' : Fin (r + 1) := ⟨j.val - 1, by omega⟩
        have hj'_succ : j'.succ = j := Fin.ext (by dsimp [j']; omega)
        have hjj : j₀' ≤ j' := by change j₀.val ≤ j.val - 1; omega
        have hj₀'_rep : α j₀'.castSucc = α j₀'.succ := by
          have h1 : SimplexHom.codegen (r + 1) j j₀.castSucc = j₀'.castSucc := by
            apply Fin.ext; dsimp [SimplexHom.codegen, j₀']; split_ifs <;> omega
          have h2 : SimplexHom.codegen (r + 1) j j₀.succ = j₀'.succ := by
            apply Fin.ext; dsimp [SimplexHom.codegen, j₀']; split_ifs <;> omega
          change α (SimplexHom.codegen (r + 1) j j₀.castSucc) =
            α (SimplexHom.codegen (r + 1) j j₀.succ) at hj₀
          rwa [h1, h2] at hj₀
        let α' := α.comp (SimplexHom.coface r j₀'.castSucc)
        have hα' : Function.Surjective α' := by
          intro y; obtain ⟨x, rfl⟩ := hα y
          exact ⟨SimplexHom.codegen r j₀' x,
            congrFun (congrArg DFunLike.coe (SimplexHom.factor_codegen α j₀' hj₀'_rep)) x⟩
        have hα_eq : α'.comp (SimplexHom.codegen r j₀') = α :=
          SimplexHom.factor_codegen α j₀' hj₀'_rep
        have hβ_fac : β.comp (SimplexHom.coface (r + 1) j₀.castSucc) =
            α'.comp (SimplexHom.codegen r j') := by
          dsimp [β]
          rw [← hα_eq, SimplexHom.comp_assoc, SimplexHom.comp_assoc, ← hj'_succ,
            ← SimplexHom.comp_assoc (SimplexHom.codegen r j₀'),
            SimplexHom.codegen_comp_codegen hjj,
            SimplexHom.comp_assoc (SimplexHom.codegen r j'), ← hj₀'_cast,
            SimplexHom.codegen_comp_coface_self, SimplexHom.comp_id]
        have hih1 := evalEpi_comp_codegen α' hα' j'
        have hih2 := evalEpi_comp_codegen α' hα' j₀'
        have hleft : X.evalEpi (β.comp (SimplexHom.coface (r + 1) j₀.castSucc)) (by
              intro y; obtain ⟨x, rfl⟩ := hβ y
              exact ⟨SimplexHom.codegen (r + 1) j₀ x,
                congrFun (congrArg DFunLike.coe (SimplexHom.factor_codegen β j₀ hj₀)) x⟩) =
            (X.degen r j').comp (X.evalEpi α' hα') := by
          simpa [hβ_fac] using hih1
        have hright : X.evalEpi α hα = (X.degen r j₀').comp (X.evalEpi α' hα') := by
          simpa [hα_eq] using hih2
        rw [hleft, hright, ← hj₀'_cast, ← hj'_succ]
        ext z
        change (X.degen (r + 1) j₀'.castSucc).f ((X.degen r j').f ((X.evalEpi α' hα').f z)) =
          (X.degen (r + 1) j'.succ).f ((X.degen r j₀').f ((X.evalEpi α' hα').f z))
        exact (congrFun (congrArg (fun h => h.f) (X.degen_degen hjj)) _).symm
termination_by m _ _ _ _ => m

private theorem evalEpi_codegen_comp :
    ∀ {m a : ℕ} (e : SimplexHom m (a + 1)) (he : Function.Surjective e) (j : Fin (a + 1)),
      X.evalEpi ((SimplexHom.codegen a j).comp e)
        ((SimplexHom.codegen_surjective a j).comp he) =
        (X.evalEpi e he).comp (X.degen a j)
  | m, a, e, he, j => by
    have hle : a + 1 ≤ m := SimplexHom.le_of_surjective e he
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have hid : e = SimplexHom.id (a + 1) := SimplexHom.surjective_eq_id e he
      subst hid
      have h1 : (SimplexHom.codegen a j).comp (SimplexHom.id (a + 1)) =
          (SimplexHom.id a).comp (SimplexHom.codegen a j) := by
        rw [SimplexHom.comp_id, SimplexHom.id_comp]
      have h2 := X.evalEpi_comp_codegen (SimplexHom.id a) Function.surjective_id j
      rw [X.evalEpi_id] at h2 ⊢
      have h2' : X.evalEpi ((SimplexHom.codegen a j).comp (SimplexHom.id (a + 1)))
          ((SimplexHom.codegen_surjective a j).comp Function.surjective_id) =
          (X.degen a j).comp (GComplex.Hom.id (X.obj a)) := by
        simpa [h1] using h2
      rw [h2']
      ext z; rfl
    · cases m with
      | zero => omega
      | succ r =>
        obtain ⟨j₀, hj₀⟩ := SimplexHom.isDegenerate_of_gt e hlt
        let e' := e.comp (SimplexHom.coface r j₀.castSucc)
        have he' : Function.Surjective e' := by
          intro y; obtain ⟨x, rfl⟩ := he y
          exact ⟨SimplexHom.codegen r j₀ x,
            congrFun (congrArg DFunLike.coe (SimplexHom.factor_codegen e j₀ hj₀)) x⟩
        have he_eq : e'.comp (SimplexHom.codegen r j₀) = e :=
          SimplexHom.factor_codegen e j₀ hj₀
        have hcomp : (SimplexHom.codegen a j).comp e =
            ((SimplexHom.codegen a j).comp e').comp (SimplexHom.codegen r j₀) := by
          conv_lhs => rw [← he_eq]
          rfl
        have h1 := X.evalEpi_comp_codegen ((SimplexHom.codegen a j).comp e')
          ((SimplexHom.codegen_surjective a j).comp he') j₀
        have h2 := evalEpi_codegen_comp e' he' j
        have h3 := X.evalEpi_comp_codegen e' he' j₀
        have hL : X.evalEpi ((SimplexHom.codegen a j).comp e)
            ((SimplexHom.codegen_surjective a j).comp he) =
            (X.degen r j₀).comp (X.evalEpi ((SimplexHom.codegen a j).comp e')
              ((SimplexHom.codegen_surjective a j).comp he')) := by
          simpa [hcomp] using h1
        have hR : X.evalEpi e he = (X.degen r j₀).comp (X.evalEpi e' he') := by
          simpa [he_eq] using h3
        rw [hL, h2, hR]
        ext z; rfl
termination_by m _ _ _ _ => m

/-- Evaluate an arbitrary simplex morphism via its canonical epi–mono factorization. -/
def map {m n : ℕ} (α : SimplexHom m n) : GComplex.Hom (X.obj n) (X.obj m) :=
  (X.evalEpi (SimplexHom.epiPart α) (SimplexHom.epiPart_surjective α)).comp
    (X.evalMono (SimplexHom.monoPart α) (SimplexHom.monoPart_injective α))

private theorem evalEpi_evalMono_unique {m a₁ a₂ n : ℕ} (ha : a₁ = a₂)
    (f₁ : SimplexHom a₁ n) (f₂ : SimplexHom a₂ n)
    (e₁ : SimplexHom m a₁) (e₂ : SimplexHom m a₂)
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (he₁ : Function.Surjective e₁) (he₂ : Function.Surjective e₂)
    (hfe : f₁.comp e₁ = f₂.comp e₂) :
    (X.evalEpi e₁ he₁).comp (X.evalMono f₁ hf₁) = (X.evalEpi e₂ he₂).comp (X.evalMono f₂ hf₂) := by
  subst ha
  have himg : Finset.image f₁ Finset.univ = Finset.image f₂ Finset.univ := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := he₁ z
      exact ⟨e₂ x, (congrFun (congrArg DFunLike.coe hfe) x).symm⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := he₂ z
      exact ⟨e₁ x, congrFun (congrArg DFunLike.coe hfe) x⟩
  have hf_eq : f₁ = f₂ := by
    have hst₁ : StrictMono f₁ := f₁.monotone.strictMono_of_injective hf₁
    have hst₂ : StrictMono f₂ := f₂.monotone.strictMono_of_injective hf₂
    let S := Finset.image f₁ Finset.univ
    have hcard : S.card = a₁ + 1 := by
      rw [Finset.card_image_of_injective _ hf₁, Finset.card_fin]
    have h1 : ∀ i, f₁ i = S.orderEmbOfFin hcard i := fun i =>
      congrFun (Finset.orderEmbOfFin_unique hcard
        (fun y => Finset.mem_image_of_mem _ (Finset.mem_univ _)) hst₁) i
    have h2 : ∀ i, f₂ i = S.orderEmbOfFin hcard i := fun i =>
      congrFun (Finset.orderEmbOfFin_unique hcard
        (fun y => by rw [show S = Finset.image f₂ Finset.univ from himg]
                     exact Finset.mem_image_of_mem _ (Finset.mem_univ _)) hst₂) i
    ext i; rw [h1 i, h2 i]
  subst hf_eq
  have he_eq : e₁ = e₂ := by
    ext x
    exact congrArg Fin.val (hf₁ (congrFun (congrArg DFunLike.coe hfe) x))
  subst he_eq
  rfl

/-- Any epi–mono factorization evaluates to `X.map`. -/
theorem map_of_epi_mono {m a n : ℕ} (f : SimplexHom a n) (e : SimplexHom m a)
    (hf : Function.Injective f) (he : Function.Surjective e) :
    X.map (f.comp e) = (X.evalEpi e he).comp (X.evalMono f hf) := by
  have hcard : (Finset.image (f.comp e) Finset.univ).card = a + 1 := by
    have himg : Finset.image (f.comp e) Finset.univ = Finset.image f Finset.univ := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, SimplexHom.comp_apply]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨e x, rfl⟩
      · rintro ⟨z, rfl⟩; obtain ⟨x, rfl⟩ := he z; exact ⟨x, rfl⟩
    rw [himg, Finset.card_image_of_injective _ hf, Finset.card_fin]
  have ha : SimplexHom.imagePred (f.comp e) = a := by
    have := SimplexHom.imagePred_succ (f.comp e)
    omega
  exact X.evalEpi_evalMono_unique ha (SimplexHom.monoPart (f.comp e)) f
    (SimplexHom.epiPart (f.comp e)) e (SimplexHom.monoPart_injective _) hf
    (SimplexHom.epiPart_surjective _) he (SimplexHom.monoPart_comp_epiPart (f.comp e))

theorem map_id (n : ℕ) : X.map (SimplexHom.id n) = GComplex.Hom.id (X.obj n) := by
  have h := X.map_of_epi_mono (SimplexHom.id n) (SimplexHom.id n)
    Function.injective_id Function.surjective_id
  rw [SimplexHom.comp_id, X.evalEpi_id, X.evalMono_id] at h
  exact h

theorem map_coface_comp {m n : ℕ} (i : Fin (n + 2)) (α : SimplexHom m n) :
    X.map ((SimplexHom.coface n i).comp α) = (X.map α).comp (X.face n i) := by
  have hfac : (SimplexHom.coface n i).comp α =
      ((SimplexHom.coface n i).comp (SimplexHom.monoPart α)).comp (SimplexHom.epiPart α) := by
    rw [SimplexHom.comp_assoc, SimplexHom.monoPart_comp_epiPart]
  rw [hfac, X.map_of_epi_mono ((SimplexHom.coface n i).comp (SimplexHom.monoPart α))
      (SimplexHom.epiPart α)
      ((SimplexHom.coface_injective n i).comp (SimplexHom.monoPart_injective α))
      (SimplexHom.epiPart_surjective α),
    X.evalMono_comp_coface (SimplexHom.monoPart α) (SimplexHom.monoPart_injective α) i]
  exact GComplex.Hom.ext (LinearMap.ext fun _ => rfl)

theorem map_codegen_comp_aux :
    ∀ {m a n : ℕ} (f : SimplexHom a (n + 1)) (e : SimplexHom m a)
      (_hf : Function.Injective f) (_he : Function.Surjective e) (j : Fin (n + 1)),
      X.map ((SimplexHom.codegen n j).comp (f.comp e)) =
        (X.map (f.comp e)).comp (X.degen n j)
  | m, a, n, f, e, hf, he, j => by
    have hle : a ≤ n + 1 := SimplexHom.le_of_injective f hf
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have hid : f = SimplexHom.id (n + 1) := SimplexHom.injective_eq_id f hf
      subst hid
      have hlhs : (SimplexHom.codegen n j).comp ((SimplexHom.id (n + 1)).comp e) =
          (SimplexHom.id n).comp ((SimplexHom.codegen n j).comp e) := by
        rw [SimplexHom.id_comp, SimplexHom.id_comp]
      rw [hlhs, X.map_of_epi_mono (SimplexHom.id n)
          ((SimplexHom.codegen n j).comp e) Function.injective_id
          ((SimplexHom.codegen_surjective n j).comp he),
        X.map_of_epi_mono (SimplexHom.id (n + 1)) e Function.injective_id he,
        X.evalMono_id, X.evalMono_id, X.evalEpi_codegen_comp e he j]
      exact GComplex.Hom.ext (LinearMap.ext fun _ => rfl)
    · let i₀ := (missingSet f).max' (missingSet_nonempty f hlt)
      have hi₀ : ∀ x, f x ≠ i₀ :=
        (Finset.mem_filter.1 (Finset.max'_mem _ (missingSet_nonempty f hlt))).2
      let f' := SimplexHom.unface i₀ f hi₀
      have hf' : Function.Injective f' := SimplexHom.unface_injective i₀ f hi₀ hf
      have hf_eq : (SimplexHom.coface n i₀).comp f' = f :=
        SimplexHom.coface_comp_unface i₀ f hi₀
      rw [← hf_eq, SimplexHom.comp_assoc (SimplexHom.coface n i₀),
        X.map_coface_comp, ← SimplexHom.comp_assoc]
      by_cases h1 : i₀ = j.castSucc
      · rw [h1, SimplexHom.codegen_comp_coface_self, SimplexHom.id_comp]
        ext z
        change (X.map (f'.comp e)).f z =
          (X.map (f'.comp e)).f ((X.face n j.castSucc).f ((X.degen n j).f z))
        exact congrArg (X.map (f'.comp e)).f
          (congrFun (congrArg (fun h => h.f) (X.face_degen_self j)) z).symm
      · by_cases h2 : i₀ = j.succ
        · rw [h2, SimplexHom.codegen_comp_coface_succ, SimplexHom.id_comp]
          ext z
          change (X.map (f'.comp e)).f z =
            (X.map (f'.comp e)).f ((X.face n j.succ).f ((X.degen n j).f z))
          exact congrArg (X.map (f'.comp e)).f
            (congrFun (congrArg (fun h => h.f) (X.face_degen_succ j)) z).symm
        · cases n with
          | zero =>
            exfalso
            have : j.val = 0 := by omega
            have : i₀.val < 2 := i₀.isLt
            have h1' : i₀.val ≠ j.val := fun e => h1 (Fin.ext e)
            have h2' : i₀.val ≠ j.val + 1 := fun e => h2 (Fin.ext e)
            omega
          | succ r =>
            by_cases hlt' : i₀.val < j.val
            · let i' : Fin (r + 2) := ⟨i₀.val, by omega⟩
              let j' : Fin (r + 1) := ⟨j.val - 1, by omega⟩
              have hi' : i'.castSucc = i₀ := Fin.ext rfl
              have hj' : j'.succ = j := Fin.ext (by dsimp [j']; omega)
              have hij : i' ≤ j'.castSucc := by change i₀.val ≤ j.val - 1; omega
              rw [← hi', ← hj', SimplexHom.codegen_comp_coface_le hij, SimplexHom.comp_assoc,
                X.map_coface_comp, map_codegen_comp_aux f' e hf' he j']
              ext z
              change (X.map (f'.comp e)).f ((X.degen r j').f ((X.face r i').f z)) =
                (X.map (f'.comp e)).f ((X.face (r + 1) i'.castSucc).f
                  ((X.degen (r + 1) j'.succ).f z))
              exact congrArg (X.map (f'.comp e)).f
                (congrFun (congrArg (fun h => h.f) (X.face_degen_le hij)) z).symm
            · have hgt' : j.val + 1 < i₀.val := by
                have h1' : i₀.val ≠ j.val := fun e => h1 (Fin.ext e)
                have h2' : i₀.val ≠ j.val + 1 := fun e => h2 (Fin.ext e)
                omega
              let i' : Fin (r + 2) := ⟨i₀.val - 1, by omega⟩
              let j' : Fin (r + 1) := ⟨j.val, by omega⟩
              have hi' : i'.succ = i₀ := Fin.ext (by dsimp [i']; omega)
              have hj' : j'.castSucc = j := Fin.ext rfl
              have hij : j'.castSucc < i' := by change j.val < i₀.val - 1; omega
              rw [← hi', ← hj', SimplexHom.codegen_comp_coface_gt hij, SimplexHom.comp_assoc,
                X.map_coface_comp, map_codegen_comp_aux f' e hf' he j']
              ext z
              change (X.map (f'.comp e)).f ((X.degen r j').f ((X.face r i').f z)) =
                (X.map (f'.comp e)).f ((X.face (r + 1) i'.succ).f
                  ((X.degen (r + 1) j'.castSucc).f z))
              exact congrArg (X.map (f'.comp e)).f
                (congrFun (congrArg (fun h => h.f) (X.face_degen_gt hij)) z).symm
termination_by _ _ n _ _ _ _ _ => n

theorem map_codegen_comp {m n : ℕ} (j : Fin (n + 1)) (α : SimplexHom m (n + 1)) :
    X.map ((SimplexHom.codegen n j).comp α) = (X.map α).comp (X.degen n j) := by
  rw [← SimplexHom.monoPart_comp_epiPart α]
  exact X.map_codegen_comp_aux _ _ (SimplexHom.monoPart_injective α)
    (SimplexHom.epiPart_surjective α) j

private theorem map_comp_mono :
    ∀ {l a n : ℕ} (f : SimplexHom a n) (hf : Function.Injective f) (α : SimplexHom l a),
      X.map (f.comp α) = (X.map α).comp (X.evalMono f hf)
  | l, a, 0, f, hf, α => by
    have ha : a = 0 := Nat.eq_zero_of_le_zero (SimplexHom.le_of_injective f hf)
    subst ha
    have hf_id : f = SimplexHom.id 0 := SimplexHom.injective_eq_id f hf
    subst hf_id
    rw [SimplexHom.id_comp, X.evalMono_id]
    ext z; rfl
  | l, a, n + 1, f, hf, α => by
    have hle : a ≤ n + 1 := SimplexHom.le_of_injective f hf
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have hf_id : f = SimplexHom.id (n + 1) := SimplexHom.injective_eq_id f hf
      subst hf_id
      rw [SimplexHom.id_comp, X.evalMono_id]
      ext z; rfl
    · let i₀ := (missingSet f).max' (missingSet_nonempty f hlt)
      have hi₀ : ∀ x, f x ≠ i₀ :=
        (Finset.mem_filter.1 (Finset.max'_mem _ (missingSet_nonempty f hlt))).2
      let f' := SimplexHom.unface i₀ f hi₀
      have hf' : Function.Injective f' := SimplexHom.unface_injective i₀ f hi₀ hf
      have hf_eq : (SimplexHom.coface n i₀).comp f' = f :=
        SimplexHom.coface_comp_unface i₀ f hi₀
      have hstep : X.evalMono f hf = (X.evalMono f' hf').comp (X.face n i₀) := by
        simpa [hf_eq] using X.evalMono_comp_coface f' hf' i₀
      rw [hstep, ← hf_eq, SimplexHom.comp_assoc, X.map_coface_comp, map_comp_mono f' hf' α]
      ext z; rfl

private theorem map_comp_epi :
    ∀ {l m a : ℕ} (e : SimplexHom m a) (he : Function.Surjective e) (α : SimplexHom l m),
      X.map (e.comp α) = (X.map α).comp (X.evalEpi e he)
  | l, 0, a, e, he, α => by
    have ha : a = 0 := Nat.eq_zero_of_le_zero (SimplexHom.le_of_surjective e he)
    subst ha
    have he_id : e = SimplexHom.id 0 := SimplexHom.surjective_eq_id e he
    subst he_id
    rw [SimplexHom.id_comp, X.evalEpi_id]
    ext z; rfl
  | l, m + 1, a, e, he, α => by
    have hle : a ≤ m + 1 := SimplexHom.le_of_surjective e he
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have he_id : e = SimplexHom.id (m + 1) := SimplexHom.surjective_eq_id e he
      subst he_id
      rw [SimplexHom.id_comp, X.evalEpi_id]
      ext z; rfl
    · let j₀ := (repeatSet e).min' (repeatSet_nonempty e hlt)
      have hj₀ : e j₀.castSucc = e j₀.succ :=
        (Finset.mem_filter.1 (Finset.min'_mem _ (repeatSet_nonempty e hlt))).2
      let e' := e.comp (SimplexHom.coface m j₀.castSucc)
      have he' : Function.Surjective e' := by
        intro y; obtain ⟨x, rfl⟩ := he y
        exact ⟨SimplexHom.codegen m j₀ x,
          congrFun (congrArg DFunLike.coe (SimplexHom.factor_codegen e j₀ hj₀)) x⟩
      have he_eq : e'.comp (SimplexHom.codegen m j₀) = e :=
        SimplexHom.factor_codegen e j₀ hj₀
      have hstep : X.evalEpi e he = (X.degen m j₀).comp (X.evalEpi e' he') := by
        simpa [he_eq] using X.evalEpi_comp_codegen e' he' j₀
      rw [hstep, ← he_eq, SimplexHom.comp_assoc, map_comp_epi e' he', X.map_codegen_comp]
      ext z; rfl

theorem map_comp {l m n : ℕ} (β : SimplexHom m n) (α : SimplexHom l m) :
    X.map (β.comp α) = (X.map α).comp (X.map β) := by
  conv_lhs => rw [← SimplexHom.monoPart_comp_epiPart β]
  rw [SimplexHom.comp_assoc, X.map_comp_mono _ (SimplexHom.monoPart_injective β),
    X.map_comp_epi _ (SimplexHom.epiPart_surjective β)]
  ext z; rfl

/-- Package `SimplicialData` as a full `SimplicialGComplex`. -/
def toSimplicialGComplex : SimplicialGComplex k where
  obj := X.obj
  map := X.map
  map_id := X.map_id
  map_comp := X.map_comp

theorem toSimplicialGComplex_coface (n : ℕ) (i : Fin (n + 2)) :
    X.toSimplicialGComplex.map (SimplexHom.coface n i) = X.face n i := by
  have h := X.map_coface_comp i (SimplexHom.id n)
  rw [SimplexHom.comp_id, X.map_id] at h
  exact h.trans (by ext z; rfl)

theorem toSimplicialGComplex_codegen (n : ℕ) (j : Fin (n + 1)) :
    X.toSimplicialGComplex.map (SimplexHom.codegen n j) = X.degen n j := by
  have h := X.map_codegen_comp j (SimplexHom.id (n + 1))
  rw [SimplexHom.comp_id, X.map_id] at h
  exact h.trans (by ext z; rfl)

end SimplicialData

/-! ### Total complex, diagonal product, and universal operator evaluation -/

section TotalAndEZ

variable {k : Type} [CommRing k]

theorem sgnPow_comp_sgn (A : GComplex k) (s : ℕ) :
    sgnPow A s ∘ₗ A.sgn = sgnPow A (s + 1) := by
  dsimp [sgnPow]
  split_ifs with h1 h2
  · omega
  · exact LinearMap.id_comp _
  · exact A.sgn_comp_sgn
  · omega

theorem sgnPow_succ_comp_sgn (A : GComplex k) (s : ℕ) :
    sgnPow A (s + 1) ∘ₗ A.sgn = sgnPow A s := by
  rw [← sgnPow_comp_sgn, LinearMap.comp_assoc, A.sgn_comp_sgn, LinearMap.comp_id]

theorem sgnPow_comp_shiftN_sgn (A : GComplex k) (r s : ℕ) :
    sgnPow A s ∘ₗ (shiftN A r).sgn = ((Int.negOnePow r : ℤ) : k) • sgnPow A (s + 1) := by
  change sgnPow A s ∘ₗ (((Int.negOnePow r : ℤ) : k) • A.sgn) = _
  rw [LinearMap.comp_smul, sgnPow_comp_sgn]

theorem sgnPow_succ_comp_shiftN_sgn (A : GComplex k) (r s : ℕ) :
    sgnPow A (s + 1) ∘ₗ (shiftN A r).sgn = ((Int.negOnePow r : ℤ) : k) • sgnPow A s := by
  change sgnPow A (s + 1) ∘ₗ (((Int.negOnePow r : ℤ) : k) • A.sgn) = _
  rw [LinearMap.comp_smul, sgnPow_succ_comp_sgn]

theorem sgnPow_comp_hom {A B : GComplex k} (φ : GComplex.Hom A B) (s : ℕ) :
    sgnPow B s ∘ₗ φ.f = φ.f ∘ₗ sgnPow A s := by
  dsimp [sgnPow]
  split_ifs
  · exact (LinearMap.id_comp _).trans (LinearMap.comp_id _).symm
  · refine LinearMap.ext fun x => (φ.sgn_apply x).symm

/-- Shift-tensor comparison `(A[r]) ⊗ (B[s]) → (A ⊗ B)[n]` for `r + s = n`. -/
def shiftTensorHomAt (A B : GComplex k) (r s n : ℕ) (h : r + s = n) :
    GComplex.Hom ((shiftN A r).tensor (shiftN B s)) (shiftN (A.tensor B) n) := by
  subst h; exact shiftTensorHom A B r s

/-- Inverse shift-tensor comparison `(A ⊗ B)[n] → (A[r]) ⊗ (B[s])` for `r + s = n`. -/
def shiftTensorHomInvAt (A B : GComplex k) (r s n : ℕ) (h : r + s = n) :
    GComplex.Hom (shiftN (A.tensor B) n) ((shiftN A r).tensor (shiftN B s)) := by
  subst h; exact shiftTensorHomInv A B r s

theorem shiftTensorHomAt_tmul (A B : GComplex k) (r s n : ℕ) (h : r + s = n)
    (x : A.V) (y : B.V) :
    (shiftTensorHomAt A B r s n h).f (x ⊗ₜ[k] y) = (sgnPow A s x) ⊗ₜ[k] y := by
  subst h; rfl

theorem shiftTensorHomInvAt_tmul (A B : GComplex k) (r s n : ℕ) (h : r + s = n)
    (x : A.V) (y : B.V) :
    (shiftTensorHomInvAt A B r s n h).f (x ⊗ₜ[k] y) = (sgnPow A s x) ⊗ₜ[k] y := by
  subst h; rfl

theorem shiftTensorHomAt_comp_inv (A B : GComplex k) (r s n : ℕ) (h : r + s = n) :
    (shiftTensorHomAt A B r s n h).comp (shiftTensorHomInvAt A B r s n h) =
      GComplex.Hom.id _ := by
  subst h; exact shiftTensorHom_comp_inv A B r s

theorem shiftTensorHomInvAt_comp (A B : GComplex k) (r s n : ℕ) (h : r + s = n) :
    (shiftTensorHomInvAt A B r s n h).comp (shiftTensorHomAt A B r s n h) =
      GComplex.Hom.id _ := by
  subst h; exact shiftTensorHomInv_comp A B r s

namespace SimplicialGComplex

/-- The negative alternating simplicial boundary `- ∑ (-1)^i ∂_i : X_{n+1} → X_n`,
matching the sign convention of `Trace.rawBoundaryLayer`. -/
def simplicialD (X : SimplicialGComplex k) (n : ℕ) :
    GComplex.Hom (X.obj (n + 1)) (X.obj n) :=
  homSum Finset.univ fun i : Fin (n + 2) =>
    homZsmul (-(Int.negOnePow i.val : ℤ)) (X.map (SimplexHom.coface n i))

theorem simplicialD_apply (X : SimplicialGComplex k) (n : ℕ) (x : (X.obj (n + 1)).V) :
    (X.simplicialD n).f x =
      ∑ i : Fin (n + 2), (-(Int.negOnePow i.val : ℤ) : k) •
        (X.map (SimplexHom.coface n i)).f x := by
  unfold simplicialD homSum homZsmul
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Int.cast_neg]

private theorem alternating_coface_sum_zero {α : Type*} [AddCommGroup α] (n : ℕ)
    (F : Fin (n + 3) → Fin (n + 2) → α)
    (hF : ∀ (i j : Fin (n + 2)), i ≤ j → F j.succ i = F i.castSucc j) :
    ∑ i : Fin (n + 2), ∑ j : Fin (n + 3),
      ((Int.negOnePow ((i.val : ℤ) + (j.val : ℤ)) : ℤ) • F j i) = 0 := by
  let P : Fin (n + 2) × Fin (n + 3) → Prop := fun p => p.1.castSucc < p.2
  classical
  rw [← Finset.sum_product', Finset.univ_product_univ]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := P)]
  have hbij : ∑ p ∈ Finset.univ.filter P,
        ((Int.negOnePow ((p.1.val : ℤ) + (p.2.val : ℤ)) : ℤ) • F p.2 p.1) =
      - ∑ p ∈ Finset.univ.filter (fun p => ¬ P p),
          ((Int.negOnePow ((p.1.val : ℤ) + (p.2.val : ℤ)) : ℤ) • F p.2 p.1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp => (⟨p.2.val - 1,
        by have := (Finset.mem_filter.1 hp).2; dsimp [P] at this; omega⟩, p.1.castSucc))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.1.val < p.2.val := (Finset.mem_filter.1 hp).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_lt]
      change p.1.val ≤ p.2.val - 1; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1.val < p₁.2.val := (Finset.mem_filter.1 hp₁).2
      have h2 : p₂.1.val < p₂.2.val := (Finset.mem_filter.1 hp₂).2
      have hf1 := congrArg (fun x => x.1.val) heq
      have hf2 := congrArg (fun x => x.2.val) heq
      dsimp at hf1 hf2
      exact Prod.ext (Fin.ext hf2) (Fin.ext (by omega))
    · intro q hq
      have hle : q.2.val ≤ q.1.val := not_lt.1 (Finset.mem_filter.1 hq).2
      refine ⟨(⟨q.2.val, by omega⟩, q.1.succ), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
        change q.2.val < q.1.val + 1; omega
      · exact Prod.ext (Fin.ext (by dsimp)) (Fin.ext rfl)
    · intro p hp
      have hlt : p.1.val < p.2.val := (Finset.mem_filter.1 hp).2
      let j : Fin (n + 2) := ⟨p.2.val - 1, by omega⟩
      have hj : j.succ = p.2 := Fin.ext (by dsimp [j]; omega)
      have hij : p.1 ≤ j := by change p.1.val ≤ p.2.val - 1; omega
      have hFv : F p.2 p.1 = F p.1.castSucc j := hj ▸ hF p.1 j hij
      rw [hFv, ← neg_smul]
      congr 1
      have hexp : (p.1.val : ℤ) + (p.2.val : ℤ) =
          ((⟨p.2.val - 1, by omega⟩ : Fin (n + 2)).val : ℤ) + (p.1.castSucc.val : ℤ) + 1 := by
        dsimp; omega
      rw [hexp, Int.negOnePow_succ, Units.val_neg]
  rw [hbij, neg_add_cancel]

theorem simplicialD_comp_simplicialD (X : SimplicialGComplex k) (n : ℕ) :
    (X.simplicialD n).comp (X.simplicialD (n + 1)) = homZero (X.obj (n + 2)) (X.obj n) := by
  refine GComplex.Hom.ext (LinearMap.ext fun x => ?_)
  change (X.simplicialD n).f ((X.simplicialD (n + 1)).f x) = 0
  rw [simplicialD_apply, simplicialD_apply]
  simp only [map_sum, map_smul, Finset.smul_sum]
  have hterm : ∀ (i : Fin (n + 2)) (j : Fin (n + 3)),
      (-(Int.negOnePow i.val : ℤ) : k) • (-(Int.negOnePow j.val : ℤ) : k) •
        (X.map (SimplexHom.coface n i)).f ((X.map (SimplexHom.coface (n + 1) j)).f x) =
      (Int.negOnePow ((i.val : ℤ) + (j.val : ℤ)) : ℤ) •
        (X.map ((SimplexHom.coface (n + 1) j).comp (SimplexHom.coface n i))).f x := by
    intro i j
    rw [X.map_comp, smul_smul, neg_mul_neg, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
      Int.cast_smul_eq_zsmul]
    rfl
  simp_rw [hterm]
  exact alternating_coface_sum_zero n
    (fun j i => (X.map ((SimplexHom.coface (n + 1) j).comp (SimplexHom.coface n i))).f x)
    (fun i j hij => by rw [SimplexHom.coface_comp_coface hij])

/-- Internal complex of the totalization: `⨁_n (X_n)[n]`. -/
abbrev totInternal (X : SimplicialGComplex k) : GComplex k :=
  GComplex.sum ℕ fun n => shiftN (X.obj n) n

/-- Underlying carrier module of the total complex `tot X`. -/
abbrev TotV (X : SimplicialGComplex k) : Type := X.totInternal.V

/-- Total simplicial boundary on `totInternal X`. -/
def totBoundary (X : SimplicialGComplex k) : X.TotV →ₗ[k] X.TotV :=
  sumLinearMap (fun m => shiftN (X.obj m) m) fun n =>
    match n with
    | 0 => 0
    | n + 1 => GComplex.sumIncl (fun m => shiftN (X.obj m) m) n ∘ₗ (X.simplicialD n).f

theorem totBoundary_incl_zero (X : SimplicialGComplex k) (x : (X.obj 0).V) :
    X.totBoundary (GComplex.sumIncl (fun m => shiftN (X.obj m) m) 0 x) = 0 :=
  sumLinearMap_incl (fun m => shiftN (X.obj m) m) _ 0 x

theorem totBoundary_incl_succ (X : SimplicialGComplex k) (n : ℕ) (x : (X.obj (n + 1)).V) :
    X.totBoundary (GComplex.sumIncl (fun m => shiftN (X.obj m) m) (n + 1) x) =
      GComplex.sumIncl (fun m => shiftN (X.obj m) m) n ((X.simplicialD n).f x) :=
  sumLinearMap_incl (fun m => shiftN (X.obj m) m) _ (n + 1) x

theorem totBoundary_sq (X : SimplicialGComplex k) :
    X.totBoundary ∘ₗ X.totBoundary = 0 := by
  refine GComplex.sum_ext (A := fun m => shiftN (X.obj m) m) fun n x => ?_
  cases n with
  | zero =>
    change X.totBoundary (X.totBoundary (GComplex.sumIncl _ 0 x)) = 0
    rw [totBoundary_incl_zero, map_zero]
  | succ n =>
    cases n with
    | zero =>
      change X.totBoundary (X.totBoundary (GComplex.sumIncl _ 1 x)) = 0
      rw [totBoundary_incl_succ, totBoundary_incl_zero]
    | succ n =>
      change X.totBoundary (X.totBoundary (GComplex.sumIncl _ (n + 2) x)) = 0
      rw [totBoundary_incl_succ, totBoundary_incl_succ]
      have h0 := congrArg (fun φ : GComplex.Hom (X.obj (n + 2)) (X.obj n) => φ.f x)
        (X.simplicialD_comp_simplicialD n)
      change (X.simplicialD n).f ((X.simplicialD (n + 1)).f x) = 0 at h0
      rw [h0, map_zero]

theorem totBoundary_anti (X : SimplicialGComplex k) :
    X.totInternal.d ∘ₗ X.totBoundary = -(X.totBoundary ∘ₗ X.totInternal.d) := by
  refine GComplex.sum_ext (A := fun m => shiftN (X.obj m) m) fun n x => ?_
  cases n with
  | zero =>
    change X.totInternal.d (X.totBoundary (GComplex.sumIncl _ 0 x)) =
      -X.totBoundary (X.totInternal.d (GComplex.sumIncl _ 0 x))
    rw [totBoundary_incl_zero, GComplex.sum_d_incl, totBoundary_incl_zero, map_zero, neg_zero]
  | succ n =>
    change X.totInternal.d (X.totBoundary (GComplex.sumIncl _ (n + 1) x)) =
      -X.totBoundary (X.totInternal.d (GComplex.sumIncl _ (n + 1) x))
    rw [totBoundary_incl_succ, GComplex.sum_d_incl, GComplex.sum_d_incl, totBoundary_incl_succ,
      ← map_neg]
    congr 1
    change ((Int.negOnePow n : ℤ) : k) • (X.obj n).d ((X.simplicialD n).f x) =
      -((X.simplicialD n).f (((Int.negOnePow (n + 1 : ℕ) : ℤ) : k) • (X.obj (n + 1)).d x))
    rw [map_smul, (X.simplicialD n).comm_apply, Nat.cast_add, Nat.cast_one, Int.negOnePow_succ,
      Units.val_neg, Int.cast_neg, neg_smul, neg_neg]

theorem totBoundary_mem (X : SimplicialGComplex k) {h q : ℤ} {x : X.totInternal.V}
    (hx : x ∈ X.totInternal.deg h q) : X.totBoundary x ∈ X.totInternal.deg (h + 1) q := by
  refine GComplex.sum_deg_le (A := fun m => shiftN (X.obj m) m)
    (S := (X.totInternal.deg (h + 1) q).comap X.totBoundary) (fun n y hy => ?_) hx
  cases n with
  | zero =>
    change X.totBoundary (GComplex.sumIncl _ 0 y) ∈ X.totInternal.deg (h + 1) q
    rw [totBoundary_incl_zero]; exact zero_mem _
  | succ n =>
    change X.totBoundary (GComplex.sumIncl _ (n + 1) y) ∈ X.totInternal.deg (h + 1) q
    rw [totBoundary_incl_succ]
    refine GComplex.sumIncl_mem (fun m => shiftN (X.obj m) m) n ?_
    change (X.simplicialD n).f y ∈ (X.obj n).deg (h + 1 + n) q
    have hy' : y ∈ (X.obj (n + 1)).deg (h + 1 + n) q := by
      have h' : h + ((n + 1 : ℕ) : ℤ) = h + 1 + n := by push_cast; ring
      rwa [← h']
    exact (X.simplicialD n).deg_le (h + 1 + n) q hy'

/-- The total bigraded chain complex of a simplicial `GComplex`. -/
def tot (X : SimplicialGComplex k) : GComplex k where
  V := X.totInternal.V
  acg := X.totInternal.acg
  mod := X.totInternal.mod
  deg := X.totInternal.deg
  d := X.totInternal.d + X.totBoundary
  sgn := X.totInternal.sgn
  isInternal := X.totInternal.isInternal
  d_sq := by
    rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, X.totInternal.d_sq,
      X.totBoundary_sq, X.totBoundary_anti, zero_add, add_zero, neg_add_cancel]
  d_deg h q x hx := add_mem (X.totInternal.d_deg h q x hx) (X.totBoundary_mem hx)
  sgn_deg := X.totInternal.sgn_deg

/-- Summand inclusion `(X_n).V → (tot X).V`, keeping the `X_n` module structure intact. -/
def totIncl (X : SimplicialGComplex k) (n : ℕ) : (X.obj n).V →ₗ[k] X.tot.V :=
  GComplex.sumIncl (fun m => shiftN (X.obj m) m) n

/-- Universal linear map out of `(tot X).V` defined on each simplicial degree `(X_n).V`. -/
def totLift (X : SimplicialGComplex k) {W : Type} [AddCommGroup W] [Module k W]
    (F : ∀ n, (X.obj n).V →ₗ[k] W) : X.tot.V →ₗ[k] W :=
  sumLinearMap (fun m => shiftN (X.obj m) m) F

theorem totLift_incl (X : SimplicialGComplex k) {W : Type} [AddCommGroup W] [Module k W]
    (F : ∀ n, (X.obj n).V →ₗ[k] W) (n : ℕ) (x : (X.obj n).V) :
    totLift X F (totIncl X n x) = F n x :=
  sumLinearMap_incl (fun m => shiftN (X.obj m) m) F n x

theorem tot_ext (X : SimplicialGComplex k) {W : Type} [AddCommGroup W] [Module k W]
    {f g : X.tot.V →ₗ[k] W} (h : ∀ n x, f (totIncl X n x) = g (totIncl X n x)) : f = g :=
  GComplex.sum_ext (A := fun m => shiftN (X.obj m) m) h

theorem totIncl_mem (X : SimplicialGComplex k) (n : ℕ) {h q : ℤ} {x : (X.obj n).V}
    (hx : x ∈ (X.obj n).deg (h + n) q) : totIncl X n x ∈ X.tot.deg h q :=
  GComplex.sumIncl_mem (fun m => shiftN (X.obj m) m) n hx

theorem tot_deg_le (X : SimplicialGComplex k) {h q : ℤ} {S : Submodule k X.tot.V}
    (hS : ∀ n (x : (X.obj n).V), x ∈ (X.obj n).deg (h + n) q → totIncl X n x ∈ S) :
    X.tot.deg h q ≤ S :=
  GComplex.sum_deg_le (A := fun m => shiftN (X.obj m) m) hS

theorem tot_d_incl_zero (X : SimplicialGComplex k) (x : (X.obj 0).V) :
    X.tot.d (totIncl X 0 x) = totIncl X 0 ((X.obj 0).d x) := by
  change X.totInternal.d (GComplex.sumIncl (fun m => shiftN (X.obj m) m) 0 x) +
      X.totBoundary (GComplex.sumIncl (fun m => shiftN (X.obj m) m) 0 x) = _
  rw [GComplex.sum_d_incl, totBoundary_incl_zero, add_zero]
  change GComplex.sumIncl (fun m => shiftN (X.obj m) m) 0
      (((Int.negOnePow (0 : ℕ) : ℤ) : k) • (X.obj 0).d x) = _
  rw [Nat.cast_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
  rfl

theorem tot_d_incl_succ (X : SimplicialGComplex k) (n : ℕ) (x : (X.obj (n + 1)).V) :
    X.tot.d (totIncl X (n + 1) x) =
      totIncl X (n + 1) (((Int.negOnePow (n + 1 : ℕ) : ℤ) : k) • (X.obj (n + 1)).d x) +
        totIncl X n ((X.simplicialD n).f x) := by
  change X.totInternal.d (GComplex.sumIncl (fun m => shiftN (X.obj m) m) (n + 1) x) +
      X.totBoundary (GComplex.sumIncl (fun m => shiftN (X.obj m) m) (n + 1) x) = _
  rw [GComplex.sum_d_incl, totBoundary_incl_succ]
  rfl

/-- Pointwise tensor product (diagonal) of two simplicial `GComplex`es. -/
abbrev diagProd (X Y : SimplicialGComplex k) : SimplicialGComplex k where
  obj n := (X.obj n).tensor (Y.obj n)
  map α := (X.map α).tensorMap (Y.map α)
  map_id n := by
    refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
    change (X.map (SimplexHom.id n)).f x ⊗ₜ[k] (Y.map (SimplexHom.id n)).f y = x ⊗ₜ[k] y
    rw [X.map_id, Y.map_id]; rfl
  map_comp β α := by
    refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
    change (X.map (β.comp α)).f x ⊗ₜ[k] (Y.map (β.comp α)).f y =
      (X.map α).f ((X.map β).f x) ⊗ₜ[k] (Y.map α).f ((Y.map β).f y)
    rw [X.map_comp, Y.map_comp]; rfl

/-! ### Functorial evaluation of `UnivPair` and `UnivBipair` -/

/-- Evaluate a universal pair `u : UnivPair m n` on `diagProd X Y`. -/
def evalPair (X Y : SimplicialGComplex k) {m n : ℕ} (u : UnivPair m n) :
    GComplex.Hom ((diagProd X Y).obj n) ((diagProd X Y).obj m) :=
  homSum u.support fun p => homZsmul (u p) ((X.map p.1).tensorMap (Y.map p.2))

/-- Evaluate a universal bipair `u : UnivBipair a b r s` on `X_r ⊗ Y_s → X_a ⊗ Y_b`. -/
def evalBipair (X Y : SimplicialGComplex k) {a b r s : ℕ} (u : UnivBipair a b r s) :
    GComplex.Hom ((X.obj r).tensor (Y.obj s)) ((X.obj a).tensor (Y.obj b)) :=
  homSum u.support fun p => homZsmul (u p) ((X.map p.1).tensorMap (Y.map p.2))

theorem evalPair_f (X Y : SimplicialGComplex k) {m n : ℕ} (u : UnivPair m n) :
    (evalPair X Y u).f =
      u.sum fun p c => (c : k) • ((X.map p.1).tensorMap (Y.map p.2)).f := rfl

theorem evalBipair_f (X Y : SimplicialGComplex k) {a b r s : ℕ} (u : UnivBipair a b r s) :
    (evalBipair X Y u).f =
      u.sum fun p c => (c : k) • ((X.map p.1).tensorMap (Y.map p.2)).f := rfl

theorem evalPair_zero (X Y : SimplicialGComplex k) {m n : ℕ} :
    evalPair X Y (0 : UnivPair m n) = homZero _ _ := by
  refine GComplex.Hom.ext ?_
  rw [evalPair_f, Finsupp.sum_zero_index]; rfl

theorem evalPair_add (X Y : SimplicialGComplex k) {m n : ℕ} (u v : UnivPair m n) :
    (evalPair X Y (u + v)).f = (evalPair X Y u).f + (evalPair X Y v).f := by
  rw [evalPair_f, evalPair_f, evalPair_f]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul])

theorem evalPair_neg (X Y : SimplicialGComplex k) {m n : ℕ} (u : UnivPair m n) :
    (evalPair X Y (-u)).f = -(evalPair X Y u).f := by
  rw [evalPair_f, evalPair_f, Finsupp.sum_neg_index (fun _ => by simp)]
  simp only [Finsupp.sum, Int.cast_neg, neg_smul, Finset.sum_neg_distrib]

theorem evalPair_sub (X Y : SimplicialGComplex k) {m n : ℕ} (u v : UnivPair m n) :
    (evalPair X Y (u - v)).f = (evalPair X Y u).f - (evalPair X Y v).f := by
  rw [sub_eq_add_neg, evalPair_add, evalPair_neg, sub_eq_add_neg]

theorem evalPair_zsmul (X Y : SimplicialGComplex k) {m n : ℕ} (a : ℤ) (u : UnivPair m n) :
    (evalPair X Y (a • u)).f = (a : k) • (evalPair X Y u).f := by
  rw [evalPair_f, evalPair_f]
  rw [Finsupp.sum_smul_index' (fun _ => by simp)]
  simp only [Finsupp.sum, Finset.smul_sum, smul_smul, ← Int.cast_mul]
  rfl

theorem evalPair_single (X Y : SimplicialGComplex k) {m n : ℕ}
    (p : SimplexHom m n × SimplexHom m n) (c : ℤ) :
    (evalPair X Y (Finsupp.single p c)).f = (c : k) • ((X.map p.1).tensorMap (Y.map p.2)).f := by
  rw [evalPair_f, Finsupp.sum_single_index (by simp)]

theorem evalPair_sum {ι : Type*} (X Y : SimplicialGComplex k) {m n : ℕ}
    (s : Finset ι) (f : ι → UnivPair m n) :
    (evalPair X Y (∑ i ∈ s, f i)).f = ∑ i ∈ s, (evalPair X Y (f i)).f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalPair_zero]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, evalPair_add, ih, Finset.sum_insert ha]

theorem evalBipair_zero (X Y : SimplicialGComplex k) {a b r s : ℕ} :
    evalBipair X Y (0 : UnivBipair a b r s) = homZero _ _ := by
  refine GComplex.Hom.ext ?_
  rw [evalBipair_f, Finsupp.sum_zero_index]; rfl

theorem evalBipair_add (X Y : SimplicialGComplex k) {a b r s : ℕ} (u v : UnivBipair a b r s) :
    (evalBipair X Y (u + v)).f = (evalBipair X Y u).f + (evalBipair X Y v).f := by
  rw [evalBipair_f, evalBipair_f, evalBipair_f]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul])

theorem evalBipair_neg (X Y : SimplicialGComplex k) {a b r s : ℕ} (u : UnivBipair a b r s) :
    (evalBipair X Y (-u)).f = -(evalBipair X Y u).f := by
  rw [evalBipair_f, evalBipair_f, Finsupp.sum_neg_index (fun _ => by simp)]
  simp only [Finsupp.sum, Int.cast_neg, neg_smul, Finset.sum_neg_distrib]

theorem evalBipair_sub (X Y : SimplicialGComplex k) {a b r s : ℕ} (u v : UnivBipair a b r s) :
    (evalBipair X Y (u - v)).f = (evalBipair X Y u).f - (evalBipair X Y v).f := by
  rw [sub_eq_add_neg, evalBipair_add, evalBipair_neg, sub_eq_add_neg]

theorem evalBipair_zsmul (X Y : SimplicialGComplex k) {a b r s : ℕ}
    (c : ℤ) (u : UnivBipair a b r s) :
    (evalBipair X Y (c • u)).f = (c : k) • (evalBipair X Y u).f := by
  rw [evalBipair_f, evalBipair_f]
  rw [Finsupp.sum_smul_index' (fun _ => by simp)]
  simp only [Finsupp.sum, Finset.smul_sum, smul_smul, ← Int.cast_mul]
  rfl

theorem evalBipair_single (X Y : SimplicialGComplex k) {a b r s : ℕ}
    (p : SimplexHom a r × SimplexHom b s) (c : ℤ) :
    (evalBipair X Y (Finsupp.single p c)).f =
      (c : k) • ((X.map p.1).tensorMap (Y.map p.2)).f := by
  rw [evalBipair_f, Finsupp.sum_single_index (by simp)]

theorem evalBipair_sum {ι : Type*} (X Y : SimplicialGComplex k) {a b r s : ℕ}
    (t : Finset ι) (f : ι → UnivBipair a b r s) :
    (evalBipair X Y (∑ i ∈ t, f i)).f = ∑ i ∈ t, (evalBipair X Y (f i)).f := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [evalBipair_zero]; rfl
  | insert x t hx ih => rw [Finset.sum_insert hx, evalBipair_add, ih, Finset.sum_insert hx]

theorem evalBipair_mapPairs (X Y : SimplicialGComplex k) {a b r s a' b' r' s' : ℕ}
    (φ : SimplexHom a r × SimplexHom b s → SimplexHom a' r' × SimplexHom b' s')
    (u : UnivBipair a b r s) :
    (evalBipair X Y (Univ.mapPairs φ u)).f =
      u.sum fun p c => (c : k) • ((X.map (φ p).1).tensorMap (Y.map (φ p).2)).f := by
  induction u using Finsupp.induction_linear with
  | zero => simp [Univ.mapPairs_zero, evalBipair_zero]; rfl
  | add u₁ u₂ h₁ h₂ =>
    rw [Univ.mapPairs_add, evalBipair_add, h₁, h₂]
    exact (Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul])).symm
  | single p c =>
    rw [Univ.mapPairs_single, evalBipair_single, Finsupp.sum_single_index (by simp)]

theorem evalPair_mapPairs (X Y : SimplicialGComplex k) {m n m' n' : ℕ}
    (φ : SimplexHom m n × SimplexHom m n → SimplexHom m' n' × SimplexHom m' n')
    (u : UnivPair m n) :
    (evalPair X Y (Univ.mapPairs φ u)).f =
      u.sum fun p c => (c : k) • ((X.map (φ p).1).tensorMap (Y.map (φ p).2)).f :=
  evalBipair_mapPairs X Y φ u

theorem evalPair_postBoundary (X Y : SimplicialGComplex k) {m n : ℕ} (u : UnivPair (m + 1) n) :
    (evalPair X Y (Univ.postBoundary u)).f =
      -(((diagProd X Y).simplicialD m).f ∘ₗ (evalPair X Y u).f) := by
  unfold Univ.postBoundary
  rw [evalPair_sum]
  refine LinearMap.ext fun z => ?_
  rw [LinearMap.neg_apply, LinearMap.comp_apply, simplicialD_apply]
  simp_rw [LinearMap.sum_apply, evalPair_zsmul, LinearMap.smul_apply, evalPair_mapPairs]
  simp only [evalPair_f, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, Finset.smul_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hcomp : ((X.map (p.1.comp (SimplexHom.coface m i))).tensorMap
      (Y.map (p.2.comp (SimplexHom.coface m i)))).f z =
      ((diagProd X Y).map (SimplexHom.coface m i)).f
        (((X.map p.1).tensorMap (Y.map p.2)).f z) := by
    rw [X.map_comp, Y.map_comp]
    exact LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) z
  rw [hcomp, neg_smul, neg_neg]

theorem evalPair_preBoundary (X Y : SimplicialGComplex k) {m n : ℕ} (u : UnivPair m n) :
    (evalPair X Y (Univ.preBoundary u)).f =
      -((evalPair X Y u).f ∘ₗ ((diagProd X Y).simplicialD n).f) := by
  unfold Univ.preBoundary
  rw [evalPair_sum]
  refine LinearMap.ext fun z => ?_
  rw [LinearMap.neg_apply, LinearMap.comp_apply, evalPair_f, Finsupp.sum, LinearMap.sum_apply,
    simplicialD_apply]
  simp_rw [LinearMap.sum_apply, evalPair_zsmul, LinearMap.smul_apply, evalPair_mapPairs]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomp : ((X.map ((SimplexHom.coface n i).comp p.1)).tensorMap
      (Y.map ((SimplexHom.coface n i).comp p.2))).f z =
      ((X.map p.1).tensorMap (Y.map p.2)).f
        (((diagProd X Y).map (SimplexHom.coface n i)).f z) := by
    rw [X.map_comp, Y.map_comp]
    exact LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) z
  rw [hcomp, neg_smul, smul_neg, neg_neg, smul_comm]

theorem evalBipair_postBoundary (X Y : SimplicialGComplex k) {m r s : ℕ}
    (u : UnivBipair (m + 1) (m + 1) r s) :
    (evalBipair X Y (Univ.bipairPostBoundary u)).f =
      -(((diagProd X Y).simplicialD m).f ∘ₗ (evalBipair X Y u).f) := by
  unfold Univ.bipairPostBoundary
  rw [evalBipair_sum]
  refine LinearMap.ext fun z => ?_
  rw [LinearMap.neg_apply, LinearMap.comp_apply, simplicialD_apply]
  simp_rw [LinearMap.sum_apply, evalBipair_zsmul, LinearMap.smul_apply, evalBipair_mapPairs]
  simp only [evalBipair_f, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, Finset.smul_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hcomp : ((X.map (p.1.comp (SimplexHom.coface m i))).tensorMap
      (Y.map (p.2.comp (SimplexHom.coface m i)))).f z =
      ((diagProd X Y).map (SimplexHom.coface m i)).f
        (((X.map p.1).tensorMap (Y.map p.2)).f z) := by
    rw [X.map_comp, Y.map_comp]
    exact LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) z
  rw [hcomp, neg_smul, neg_neg]

theorem evalBipair_preBoundaryL (X Y : SimplicialGComplex k) {m r s : ℕ}
    (u : UnivBipair m m r s) :
    (evalBipair X Y (Univ.bipairPreBoundaryL u)).f =
      -((evalBipair X Y u).f ∘ₗ ((X.simplicialD r).tensorMap (GComplex.Hom.id (Y.obj s))).f) := by
  unfold Univ.bipairPreBoundaryL
  rw [evalBipair_sum]
  refine TensorProduct.ext' fun x y => ?_
  simp_rw [LinearMap.sum_apply, evalBipair_zsmul, LinearMap.smul_apply, evalBipair_mapPairs]
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, evalBipair_f, Finsupp.sum,
    LinearMap.sum_apply, LinearMap.smul_apply]
  change ∑ i : Fin (r + 2), ((Int.negOnePow i.val : ℤ) : k) •
      ∑ p ∈ u.support, (u p : k) •
        ((X.map ((SimplexHom.coface r i).comp p.1)).f x ⊗ₜ[k] (Y.map p.2).f y) =
    -∑ p ∈ u.support, (u p : k) •
      ((X.map p.1).f ((X.simplicialD r).f x) ⊗ₜ[k] (Y.map p.2).f y)
  simp only [simplicialD_apply, map_sum, map_smul, TensorProduct.sum_tmul,
    ← TensorProduct.smul_tmul', Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [X.map_comp]
  change ((Int.negOnePow i.val : ℤ) : k) • (u p : k) •
      ((X.map p.1).f ((X.map (SimplexHom.coface r i)).f x) ⊗ₜ[k] (Y.map p.2).f y) =
    -((u p : k) • (-(Int.negOnePow i.val : ℤ) : k) •
      ((X.map p.1).f ((X.map (SimplexHom.coface r i)).f x) ⊗ₜ[k] (Y.map p.2).f y))
  rw [neg_smul, smul_neg, neg_neg, smul_comm]

theorem evalBipair_preBoundaryR (X Y : SimplicialGComplex k) {m r s : ℕ}
    (u : UnivBipair m m r s) :
    (evalBipair X Y (Univ.bipairPreBoundaryR u)).f =
      -((evalBipair X Y u).f ∘ₗ ((GComplex.Hom.id (X.obj r)).tensorMap (Y.simplicialD s)).f) := by
  unfold Univ.bipairPreBoundaryR
  rw [evalBipair_sum]
  refine TensorProduct.ext' fun x y => ?_
  simp_rw [LinearMap.sum_apply, evalBipair_zsmul, LinearMap.smul_apply, evalBipair_mapPairs]
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, evalBipair_f, Finsupp.sum,
    LinearMap.sum_apply, LinearMap.smul_apply]
  change ∑ i : Fin (s + 2), ((Int.negOnePow i.val : ℤ) : k) •
      ∑ p ∈ u.support, (u p : k) •
        ((X.map p.1).f x ⊗ₜ[k] (Y.map ((SimplexHom.coface s i).comp p.2)).f y) =
    -∑ p ∈ u.support, (u p : k) •
      ((X.map p.1).f x ⊗ₜ[k] (Y.map p.2).f ((Y.simplicialD s).f y))
  simp only [simplicialD_apply, map_sum, map_smul, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Y.map_comp]
  change ((Int.negOnePow i.val : ℤ) : k) • (u p : k) •
      ((X.map p.1).f x ⊗ₜ[k] (Y.map p.2).f ((Y.map (SimplexHom.coface s i)).f y)) =
    -((u p : k) • (-(Int.negOnePow i.val : ℤ) : k) •
      ((X.map p.1).f x ⊗ₜ[k] (Y.map p.2).f ((Y.map (SimplexHom.coface s i)).f y)))
  rw [neg_smul, smul_neg, neg_neg, smul_comm]

theorem evalPair_awCompose (X Y : SimplicialGComplex k) {m r s n : ℕ} (h : r + s = n)
    (u : UnivBipair m m r s) :
    (evalPair X Y (Univ.awCompose r s n h u)).f =
      (evalBipair X Y u).f ∘ₗ
        ((X.map (SimplexHom.front r s n h)).tensorMap (Y.map (SimplexHom.back r s n h))).f := by
  unfold Univ.awCompose
  change (evalBipair X Y (Univ.mapPairs _ u)).f = _
  rw [evalBipair_mapPairs]
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, evalBipair_f, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (u p : k) • ((X.map ((SimplexHom.front r s n h).comp p.1)).f x ⊗ₜ[k]
      (Y.map ((SimplexHom.back r s n h).comp p.2)).f y) =
    (u p : k) • ((X.map p.1).f ((X.map (SimplexHom.front r s n h)).f x) ⊗ₜ[k]
      (Y.map p.2).f ((Y.map (SimplexHom.back r s n h)).f y))
  rw [X.map_comp, Y.map_comp]; rfl

theorem evalBipair_awPost (X Y : SimplicialGComplex k) {r s : ℕ} (p q n : ℕ) (h : p + q = n)
    (u : UnivBipair n n r s) :
    (evalBipair X Y (Univ.awPost p q n h u)).f =
      ((X.map (SimplexHom.front p q n h)).tensorMap (Y.map (SimplexHom.back p q n h))).f ∘ₗ
        (evalBipair X Y u).f := by
  unfold Univ.awPost
  rw [evalBipair_mapPairs]
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, evalBipair_f, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun pair _ => ?_
  congr 1
  rw [X.map_comp, Y.map_comp]
  exact LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) z

theorem evalPair_preComp (X Y : SimplicialGComplex k) {m a b : ℕ} (γ : SimplexHom a b)
    (u : UnivPair m a) :
    (evalPair X Y (Univ.preComp γ u)).f =
      (evalPair X Y u).f ∘ₗ ((diagProd X Y).map γ).f := by
  unfold Univ.preComp
  rw [evalPair_mapPairs]
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, evalPair_f, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [X.map_comp, Y.map_comp]
  exact LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) z

theorem evalBipair_castDom (X Y : SimplicialGComplex k) {m m' r s : ℕ} (h : m = m')
    (u : UnivBipair m m r s) :
    evalBipair X Y (Univ.castDom h u) = h ▸ evalBipair X Y u := by
  subst h; rw [Univ.castDom_refl]

/-! ### Universal Eilenberg–Zilber shuffle, Alexander–Whitney map, and homotopy -/

/-- Layerwise Eilenberg–Zilber shuffle `(X_r)[r] ⊗ (Y_s)[s] → totInternal (diagProd X Y)`. -/
def ezLayer (X Y : SimplicialGComplex k) (r s : ℕ) :
    GComplex.Hom ((shiftN (X.obj r) r).tensor (shiftN (Y.obj s) s)) (diagProd X Y).totInternal :=
  (GComplex.sumInclHom (fun n => shiftN ((diagProd X Y).obj n) n) (r + s)).comp
    ((shiftNMap (r + s) (evalBipair X Y (Univ.univEZ r s))).comp
      (shiftTensorHom (X.obj r) (Y.obj s) r s))

/-- Internal Eilenberg–Zilber shuffle
`totInternal X ⊗ totInternal Y → totInternal (diagProd X Y)`. -/
def ezInternal (X Y : SimplicialGComplex k) :
    GComplex.Hom (X.totInternal.tensor Y.totInternal) (diagProd X Y).totInternal :=
  GComplex.tensorSumLiftHom (fun r => shiftN (X.obj r) r) (fun s => shiftN (Y.obj s) s)
    (ezLayer X Y)

theorem ezInternal_incl (X Y : SimplicialGComplex k) (r s : ℕ)
    (x : (X.obj r).V) (y : (Y.obj s).V) :
    (ezInternal X Y).f
        (GComplex.sumIncl (fun i => shiftN (X.obj i) i) r x ⊗ₜ[k]
          GComplex.sumIncl (fun j => shiftN (Y.obj j) j) s y) =
      GComplex.sumIncl (fun n => shiftN ((diagProd X Y).obj n) n) (r + s)
        ((evalBipair X Y (Univ.univEZ r s)).f (sgnPow (X.obj r) s x ⊗ₜ[k] y)) := by
  rw [ezInternal, GComplex.tensorSumLiftHom_incl]
  rfl

theorem ezInternal_incl_at (X Y : SimplicialGComplex k) (r s n : ℕ) (h : r + s = n)
    (x : (X.obj r).V) (y : (Y.obj s).V) :
    (ezInternal X Y).f
        (GComplex.sumIncl (fun i => shiftN (X.obj i) i) r x ⊗ₜ[k]
          GComplex.sumIncl (fun j => shiftN (Y.obj j) j) s y) =
      GComplex.sumIncl (fun m => shiftN ((diagProd X Y).obj m) m) n
        ((evalBipair X Y (Univ.univEZAt n r s h)).f (sgnPow (X.obj r) s x ⊗ₜ[k] y)) := by
  subst h
  rw [ezInternal_incl, Univ.univEZAt, Univ.castDom_refl]

/-- The Eilenberg–Zilber shuffle chain map `tot X ⊗ tot Y → tot (diagProd X Y)`. -/
def ezHom (X Y : SimplicialGComplex k) :
    GComplex.Hom (X.tot.tensor Y.tot) (diagProd X Y).tot where
  f := (ezInternal X Y).f
  comm := by
    refine TensorProduct.ext' fun u v => ?_
    let L := (ezInternal X Y).f ∘ₗ (X.tot.tensor Y.tot).d
    let R := (diagProd X Y).tot.d ∘ₗ (ezInternal X Y).f
    suffices h : L = R from LinearMap.congr_fun h (u ⊗ₜ[k] v)
    refine TensorProduct.ext' fun u v => ?_
    let L₁ := L ∘ₗ (TensorProduct.mk k X.tot.V Y.tot.V).flip v
    let R₁ := R ∘ₗ (TensorProduct.mk k X.tot.V Y.tot.V).flip v
    suffices h₁ : L₁ = R₁ from LinearMap.congr_fun h₁ u
    refine GComplex.sum_ext (A := fun r => shiftN (X.obj r) r) fun r x => ?_
    let L₂ := L ∘ₗ TensorProduct.mk k X.tot.V Y.tot.V (GComplex.sumIncl _ r x)
    let R₂ := R ∘ₗ TensorProduct.mk k X.tot.V Y.tot.V (GComplex.sumIncl _ r x)
    suffices h₂ : L₂ = R₂ from LinearMap.congr_fun h₂ v
    refine GComplex.sum_ext (A := fun s => shiftN (Y.obj s) s) fun s y => ?_
    let x' := GComplex.sumIncl (fun i => shiftN (X.obj i) i) r x
    let y' := GComplex.sumIncl (fun j => shiftN (Y.obj j) j) s y
    have hint := (ezInternal X Y).comm_apply (x' ⊗ₜ[k] y')
    change (ezInternal X Y).f
        ((X.totInternal.d x' + X.totBoundary x') ⊗ₜ[k] y' +
          X.totInternal.sgn x' ⊗ₜ[k] (Y.totInternal.d y' + Y.totBoundary y')) =
      (diagProd X Y).totInternal.d ((ezInternal X Y).f (x' ⊗ₜ[k] y')) +
        (diagProd X Y).totBoundary ((ezInternal X Y).f (x' ⊗ₜ[k] y'))
    rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add, map_add]
    have hsplit : (ezInternal X Y).f (X.totInternal.d x' ⊗ₜ[k] y') +
        (ezInternal X Y).f (X.totInternal.sgn x' ⊗ₜ[k] Y.totInternal.d y') =
        (diagProd X Y).totInternal.d ((ezInternal X Y).f (x' ⊗ₜ[k] y')) := by
      rw [← map_add]; exact hint
    have hbdry : (ezInternal X Y).f (X.totBoundary x' ⊗ₜ[k] y') +
        (ezInternal X Y).f (X.totInternal.sgn x' ⊗ₜ[k] Y.totBoundary y') =
        (diagProd X Y).totBoundary ((ezInternal X Y).f (x' ⊗ₜ[k] y')) := by
      cases hsum : r + s with
      | zero =>
        obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
        dsimp only [x', y']
        rw [totBoundary_incl_zero, totBoundary_incl_zero, ezInternal_incl,
          totBoundary_incl_zero]
        simp
      | succ n =>
        have hLHS := ezInternal_incl_at X Y r s (n + 1) hsum x y
        change (ezInternal X Y).f (x' ⊗ₜ[k] y') = _ at hLHS
        rw [hLHS, totBoundary_incl_succ]
        have hpost := LinearMap.congr_fun
          (evalBipair_postBoundary X Y (Univ.univEZAt (n + 1) r s hsum))
          (sgnPow (X.obj r) s x ⊗ₜ[k] y)
        rw [Univ.bipairPostBoundary_univEZAt n r s hsum, evalBipair_add] at hpost
        have hpost' : ((diagProd X Y).simplicialD n).f
            ((evalBipair X Y (Univ.univEZAt (n + 1) r s hsum)).f
              (sgnPow (X.obj r) s x ⊗ₜ[k] y)) =
            -(evalBipair X Y (Univ.ezPreBoundaryL n r s hsum)).f
              (sgnPow (X.obj r) s x ⊗ₜ[k] y) +
            -(evalBipair X Y (Univ.ezPreBoundaryR n r s hsum)).f
              (sgnPow (X.obj r) s x ⊗ₜ[k] y) := by
          have h1 : (evalBipair X Y (Univ.ezPreBoundaryL n r s hsum)).f
                (sgnPow (X.obj r) s x ⊗ₜ[k] y) +
              (evalBipair X Y (Univ.ezPreBoundaryR n r s hsum)).f
                (sgnPow (X.obj r) s x ⊗ₜ[k] y) =
              -(((diagProd X Y).simplicialD n).f
                ((evalBipair X Y (Univ.univEZAt (n + 1) r s hsum)).f
                  (sgnPow (X.obj r) s x ⊗ₜ[k] y))) := hpost
          have := congrArg Neg.neg h1
          simpa only [neg_neg, neg_add] using this.symm
        rw [hpost', map_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · cases r with
          | zero =>
            dsimp only [x']
            rw [totBoundary_incl_zero, TensorProduct.zero_tmul, map_zero,
              Univ.ezPreBoundaryL_zero, evalBipair_zero]
            simp [homZero]
          | succ r' =>
            dsimp only [x', y']
            rw [totBoundary_incl_succ, ezInternal_incl_at X Y r' s n (by omega),
              Univ.ezPreBoundaryL_succ]
            have hpreL := LinearMap.congr_fun
              (evalBipair_preBoundaryL X Y (Univ.univEZAt n r' s (by omega)))
              (sgnPow (X.obj (r' + 1)) s x ⊗ₜ[k] y)
            change (evalBipair X Y (Univ.bipairPreBoundaryL _)).f _ =
              -(evalBipair X Y (Univ.univEZAt n r' s (by omega))).f
                ((X.simplicialD r').f (sgnPow (X.obj (r' + 1)) s x) ⊗ₜ[k] y) at hpreL
            rw [hpreL, neg_neg]
            congr 2
            have hcomm : sgnPow (X.obj r') s ((X.simplicialD r').f x) =
                (X.simplicialD r').f (sgnPow (X.obj (r' + 1)) s x) :=
              LinearMap.congr_fun (sgnPow_comp_hom (X.simplicialD r') s) x
            rw [hcomm]
        · cases s with
          | zero =>
            dsimp only [y']
            rw [totBoundary_incl_zero, TensorProduct.tmul_zero, map_zero,
              Univ.ezPreBoundaryR_zero, evalBipair_zero]
            simp [homZero]
          | succ s' =>
            dsimp only [x', y']
            rw [GComplex.sum_sgn_incl, totBoundary_incl_succ,
              ezInternal_incl_at X Y r s' n (by omega), Univ.ezPreBoundaryR_succ,
              evalBipair_zsmul, LinearMap.smul_apply]
            have hpreR := LinearMap.congr_fun
              (evalBipair_preBoundaryR X Y (Univ.univEZAt n r s' (by omega)))
              (sgnPow (X.obj r) (s' + 1) x ⊗ₜ[k] y)
            change (evalBipair X Y (Univ.bipairPreBoundaryR _)).f _ =
              -(evalBipair X Y (Univ.univEZAt n r s' (by omega))).f
                (sgnPow (X.obj r) (s' + 1) x ⊗ₜ[k] (Y.simplicialD s').f y) at hpreR
            rw [hpreR, smul_neg, neg_neg, ← map_smul]
            congr 2
            change sgnPow (X.obj r) s' ((shiftN (X.obj r) r).sgn x) ⊗ₜ[k] (Y.simplicialD s').f y =
              ((Int.negOnePow (r : ℤ) : ℤ) : k) •
                (sgnPow (X.obj r) (s' + 1) x ⊗ₜ[k] (Y.simplicialD s').f y)
            rw [show sgnPow (X.obj r) s' ((shiftN (X.obj r) r).sgn x) =
                ((Int.negOnePow r : ℤ) : k) • sgnPow (X.obj r) (s' + 1) x from
                LinearMap.congr_fun (sgnPow_comp_shiftN_sgn (X.obj r) r s') x,
              ← TensorProduct.smul_tmul']
    calc (ezInternal X Y).f (X.totInternal.d x' ⊗ₜ[k] y') +
          (ezInternal X Y).f (X.totBoundary x' ⊗ₜ[k] y') +
          ((ezInternal X Y).f (X.totInternal.sgn x' ⊗ₜ[k] Y.totInternal.d y') +
            (ezInternal X Y).f (X.totInternal.sgn x' ⊗ₜ[k] Y.totBoundary y'))
        = ((ezInternal X Y).f (X.totInternal.d x' ⊗ₜ[k] y') +
            (ezInternal X Y).f (X.totInternal.sgn x' ⊗ₜ[k] Y.totInternal.d y')) +
          ((ezInternal X Y).f (X.totBoundary x' ⊗ₜ[k] y') +
            (ezInternal X Y).f (X.totInternal.sgn x' ⊗ₜ[k] Y.totBoundary y')) := by abel
      _ = _ := by rw [hsplit, hbdry]
  deg_le h q := (ezInternal X Y).deg_le h q

/-- Layerwise Alexander–Whitney map `(X_n ⊗ Y_n)[n] → totInternal X ⊗ totInternal Y`. -/
def awLayer (X Y : SimplicialGComplex k) (n : ℕ) :
    GComplex.Hom (shiftN ((diagProd X Y).obj n) n) (X.totInternal.tensor Y.totInternal) :=
  homSum (Finset.univ : Finset (Fin (n + 1))) fun p =>
    let q := n - p.val
    let h : p.val + q = n := by omega
    ((GComplex.sumInclHom (fun i => shiftN (X.obj i) i) p.val).tensorMap
      (GComplex.sumInclHom (fun j => shiftN (Y.obj j) j) q)).comp
      ((shiftTensorHomInvAt (X.obj p.val) (Y.obj q) p.val q n h).comp
        (shiftNMap n ((X.map (SimplexHom.front p.val q n h)).tensorMap
          (Y.map (SimplexHom.back p.val q n h)))))

/-- Internal Alexander–Whitney map `totInternal (diagProd X Y) → totInternal X ⊗ totInternal Y`. -/
def awInternal (X Y : SimplicialGComplex k) :
    GComplex.Hom (diagProd X Y).totInternal (X.totInternal.tensor Y.totInternal) :=
  GComplex.sumLiftHom (awLayer X Y)

theorem awInternal_incl (X Y : SimplicialGComplex k) (n : ℕ)
    (x : (X.obj n).V) (y : (Y.obj n).V) :
    (awInternal X Y).f
        (GComplex.sumIncl (fun m => shiftN ((diagProd X Y).obj m) m) n (x ⊗ₜ[k] y)) =
      ∑ p : Fin (n + 1),
        GComplex.sumIncl (fun i => shiftN (X.obj i) i) p.val
          (sgnPow (X.obj p.val) (n - p.val)
            ((X.map (SimplexHom.front p.val (n - p.val) n (by omega))).f x)) ⊗ₜ[k]
        GComplex.sumIncl (fun j => shiftN (Y.obj j) j) (n - p.val)
          ((Y.map (SimplexHom.back p.val (n - p.val) n (by omega))).f y) := by
  rw [awInternal, GComplex.sumLiftHom_incl]
  unfold awLayer homSum
  simp only [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  change ((GComplex.sumInclHom (fun i => shiftN (X.obj i) i) p.val).tensorMap
      (GComplex.sumInclHom (fun j => shiftN (Y.obj j) j) (n - p.val))).f
    ((shiftTensorHomInvAt _ _ p.val (n - p.val) n (by omega)).f
      ((X.map (SimplexHom.front p.val (n - p.val) n (by omega))).f x ⊗ₜ[k]
        (Y.map (SimplexHom.back p.val (n - p.val) n (by omega))).f y)) = _
  rw [shiftTensorHomInvAt_tmul]
  exact TensorProduct.map_tmul _ _ _ _

private theorem awTerm_congr (X Y : SimplicialGComplex k) {n p p' q q' : ℕ}
    (hp : p = p') (hq : q = q') (h : p + q = n) (h' : p' + q' = n)
    (x : (X.obj n).V) (y : (Y.obj n).V) :
    GComplex.sumIncl (fun i => shiftN (X.obj i) i) p
      (sgnPow (X.obj p) q ((X.map (SimplexHom.front p q n h)).f x)) ⊗ₜ[k]
    GComplex.sumIncl (fun j => shiftN (Y.obj j) j) q
      ((Y.map (SimplexHom.back p q n h)).f y) =
    GComplex.sumIncl (fun i => shiftN (X.obj i) i) p'
      (sgnPow (X.obj p') q' ((X.map (SimplexHom.front p' q' n h')).f x)) ⊗ₜ[k]
    GComplex.sumIncl (fun j => shiftN (Y.obj j) j) q'
      ((Y.map (SimplexHom.back p' q' n h')).f y) := by
  subst hp; subst hq; rfl

private theorem awHom_comm_succ_termL (X Y : SimplicialGComplex k) (m : ℕ) (p : Fin (m + 1))
    (x : (X.obj (m + 1)).V) (y : (Y.obj (m + 1)).V) :
    let q := m - p.val
    let hpq : p.val + q = m := by omega
    TensorProduct.map X.totBoundary (LinearMap.id : Y.TotV →ₗ[k] Y.TotV)
      (GComplex.sumIncl (fun i => shiftN (X.obj i) i) p.succ.val
        (sgnPow (X.obj p.succ.val) (m + 1 - p.succ.val)
          ((X.map (SimplexHom.front p.succ.val
            (m + 1 - p.succ.val) (m + 1) (by omega))).f x)) ⊗ₜ[k]
      GComplex.sumIncl (fun j => shiftN (Y.obj j) j) (m + 1 - p.succ.val)
        ((Y.map (SimplexHom.back p.succ.val
          (m + 1 - p.succ.val) (m + 1) (by omega))).f y)) =
      (∑ i : Fin (p.val + 1), (-(Int.negOnePow i.val : ℤ) : k) •
        (GComplex.sumIncl (fun j => shiftN (X.obj j) j) p.val
          (sgnPow (X.obj p.val) q
            ((X.map ((SimplexHom.coface m ⟨i.val, by omega⟩).comp
              (SimplexHom.front p.val q m hpq))).f x)) ⊗ₜ[k]
        GComplex.sumIncl (fun j => shiftN (Y.obj j) j) q
          ((Y.map ((SimplexHom.coface m ⟨i.val, by omega⟩).comp
            (SimplexHom.back p.val q m hpq))).f y))) +
      (-(Int.negOnePow ((p.val + 1 : ℕ) : ℤ) : ℤ) : k) •
        (GComplex.sumIncl (fun j => shiftN (X.obj j) j) p.val
          (sgnPow (X.obj p.val) q
            ((X.map (SimplexHom.front p.val (q + 1) (m + 1) (by omega))).f x)) ⊗ₜ[k]
        GComplex.sumIncl (fun j => shiftN (Y.obj j) j) q
          ((Y.map (SimplexHom.back (p.val + 1) q (m + 1) (by omega))).f y)) := by
  intro q hpq
  rw [awTerm_congr X Y (p' := p.val + 1) (q' := q) (Fin.val_succ p)
    (by rw [Fin.val_succ]; dsimp [q]; omega) (by omega) (by omega),
    TensorProduct.map_tmul, LinearMap.id_apply, totBoundary_incl_succ]
  have hcomm : (X.simplicialD p.val).f (sgnPow (X.obj (p.val + 1)) q
        ((X.map (SimplexHom.front (p.val + 1) q (m + 1) (by omega))).f x)) =
      sgnPow (X.obj p.val) q ((X.simplicialD p.val).f
        ((X.map (SimplexHom.front (p.val + 1) q (m + 1) (by omega))).f x)) :=
    (LinearMap.congr_fun (sgnPow_comp_hom (X.simplicialD p.val) q) _).symm
  rw [hcomm, simplicialD_apply, map_sum, map_sum, TensorProduct.sum_tmul, Fin.sum_univ_castSucc]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · rw [map_smul, map_smul, ← TensorProduct.smul_tmul', Fin.val_castSucc]
    congr 1
    have h1 := SimplexHom.front_comp_coface_le hpq i
    have h2 := SimplexHom.back_eq_coface_le_comp_back hpq i
    rw [← h1, ← h2, X.map_comp]; rfl
  · rw [map_smul, map_smul, ← TensorProduct.smul_tmul', Fin.val_last]
    congr 1
    rw [← SimplexHom.front_comp_coface_last hpq, X.map_comp]; rfl

private theorem awHom_comm_succ_termR (X Y : SimplicialGComplex k) (m : ℕ) (p : Fin (m + 1))
    (x : (X.obj (m + 1)).V) (y : (Y.obj (m + 1)).V) :
    let q := m - p.val
    let hpq : p.val + q = m := by omega
    TensorProduct.map X.totInternal.sgn Y.totBoundary
      (GComplex.sumIncl (fun i => shiftN (X.obj i) i) p.castSucc.val
        (sgnPow (X.obj p.castSucc.val) (m + 1 - p.castSucc.val)
          ((X.map (SimplexHom.front p.castSucc.val
            (m + 1 - p.castSucc.val) (m + 1) (by omega))).f x)) ⊗ₜ[k]
      GComplex.sumIncl (fun j => shiftN (Y.obj j) j) (m + 1 - p.castSucc.val)
        ((Y.map (SimplexHom.back p.castSucc.val
          (m + 1 - p.castSucc.val) (m + 1) (by omega))).f y)) =
      (-(Int.negOnePow (p.val : ℤ) : ℤ) : k) •
        (GComplex.sumIncl (fun j => shiftN (X.obj j) j) p.val
          (sgnPow (X.obj p.val) q
            ((X.map (SimplexHom.front p.val (q + 1) (m + 1) (by omega))).f x)) ⊗ₜ[k]
        GComplex.sumIncl (fun j => shiftN (Y.obj j) j) q
          ((Y.map (SimplexHom.back (p.val + 1) q (m + 1) (by omega))).f y)) +
      ∑ r : Fin (q + 1), (-(Int.negOnePow ((p.val + r.val + 1 : ℕ) : ℤ) : ℤ) : k) •
        (GComplex.sumIncl (fun j => shiftN (X.obj j) j) p.val
          (sgnPow (X.obj p.val) q
            ((X.map ((SimplexHom.coface m ⟨p.val + r.val + 1, by omega⟩).comp
              (SimplexHom.front p.val q m hpq))).f x)) ⊗ₜ[k]
        GComplex.sumIncl (fun j => shiftN (Y.obj j) j) q
          ((Y.map ((SimplexHom.coface m ⟨p.val + r.val + 1, by omega⟩).comp
            (SimplexHom.back p.val q m hpq))).f y)) := by
  intro q hpq
  rw [awTerm_congr X Y (p' := p.val) (q' := q + 1) (Fin.val_castSucc p)
    (by rw [Fin.val_castSucc]; dsimp [q]; omega) (by omega) (by omega),
    TensorProduct.map_tmul, GComplex.sum_sgn_incl, totBoundary_incl_succ]
  have hsgn : (shiftN (X.obj p.val) p.val).sgn
        (sgnPow (X.obj p.val) (q + 1)
          ((X.map (SimplexHom.front p.val (q + 1) (m + 1) (by omega))).f x)) =
      ((Int.negOnePow (p.val : ℤ) : ℤ) : k) •
        sgnPow (X.obj p.val) q
          ((X.map (SimplexHom.front p.val (q + 1) (m + 1) (by omega))).f x) := by
    have hcomm : (shiftN (X.obj p.val) p.val).sgn ∘ₗ sgnPow (X.obj p.val) (q + 1) =
        ((Int.negOnePow (p.val : ℤ) : ℤ) : k) • sgnPow (X.obj p.val) q := by
      change (((Int.negOnePow (p.val : ℤ) : ℤ) : k) • (X.obj p.val).sgn) ∘ₗ
        sgnPow (X.obj p.val) (q + 1) = _
      rw [LinearMap.smul_comp]
      congr 1
      dsimp [sgnPow]; split_ifs with h1 h2
      · omega
      · exact LinearMap.comp_id _
      · exact (X.obj p.val).sgn_comp_sgn
      · omega
    exact LinearMap.congr_fun hcomm _
  rw [hsgn, map_smul, ← TensorProduct.smul_tmul', simplicialD_apply, map_sum,
    TensorProduct.tmul_sum, Finset.smul_sum, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r _ => ?_)
  · rw [Fin.val_zero, Nat.cast_zero, Int.negOnePow_zero, Units.val_one, map_smul,
      TensorProduct.tmul_smul, smul_smul, Int.cast_one, mul_neg_one,
      ← SimplexHom.back_comp_coface_zero hpq, Y.map_comp]
    rfl
  · rw [Fin.val_succ, map_smul, TensorProduct.tmul_smul, smul_smul,
      mul_neg, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
      show (p.val : ℤ) + ((r.val + 1 : ℕ) : ℤ) = ((p.val + r.val + 1 : ℕ) : ℤ) by
        push_cast; ring,
      ← SimplexHom.front_eq_coface_gt_comp_front hpq r,
      ← SimplexHom.back_comp_coface_succ hpq r, Y.map_comp]
    rfl

private theorem awHom_comm_succ_term (X Y : SimplicialGComplex k) (m : ℕ) (p : Fin (m + 1))
    (x : (X.obj (m + 1)).V) (y : (Y.obj (m + 1)).V) :
    ∑ i : Fin (m + 2),
      (-(Int.negOnePow i.val : ℤ) : k) •
        (GComplex.sumIncl (fun j => shiftN (X.obj j) j) p.val
          (sgnPow (X.obj p.val) (m - p.val)
            ((X.map ((SimplexHom.coface m i).comp
              (SimplexHom.front p.val (m - p.val) m (by omega)))).f x)) ⊗ₜ[k]
        GComplex.sumIncl (fun j => shiftN (Y.obj j) j) (m - p.val)
          ((Y.map ((SimplexHom.coface m i).comp
            (SimplexHom.back p.val (m - p.val) m (by omega)))).f y)) =
    TensorProduct.map X.totBoundary (LinearMap.id : Y.TotV →ₗ[k] Y.TotV)
      (GComplex.sumIncl (fun i => shiftN (X.obj i) i) p.succ.val
        (sgnPow (X.obj p.succ.val) (m + 1 - p.succ.val)
          ((X.map (SimplexHom.front p.succ.val
            (m + 1 - p.succ.val) (m + 1) (by omega))).f x)) ⊗ₜ[k]
      GComplex.sumIncl (fun j => shiftN (Y.obj j) j) (m + 1 - p.succ.val)
        ((Y.map (SimplexHom.back p.succ.val
          (m + 1 - p.succ.val) (m + 1) (by omega))).f y)) +
    TensorProduct.map X.totInternal.sgn Y.totBoundary
      (GComplex.sumIncl (fun i => shiftN (X.obj i) i) p.castSucc.val
        (sgnPow (X.obj p.castSucc.val) (m + 1 - p.castSucc.val)
          ((X.map (SimplexHom.front p.castSucc.val
            (m + 1 - p.castSucc.val) (m + 1) (by omega))).f x)) ⊗ₜ[k]
      GComplex.sumIncl (fun j => shiftN (Y.obj j) j) (m + 1 - p.castSucc.val)
        ((Y.map (SimplexHom.back p.castSucc.val
          (m + 1 - p.castSucc.val) (m + 1) (by omega))).f y)) := by
  let q := m - p.val
  have hpq : p.val + q = m := by omega
  rw [awHom_comm_succ_termL X Y m p x y, awHom_comm_succ_termR X Y m p x y]
  let e : Fin (p.val + 1) ⊕ Fin (q + 1) ≃ Fin (m + 2) :=
    finSumFinEquiv.trans (finCongr (by omega))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  have hcancel :
      (-(Int.negOnePow ((p.val + 1 : ℕ) : ℤ) : ℤ) : k) •
        (GComplex.sumIncl (fun j => shiftN (X.obj j) j) p.val
          (sgnPow (X.obj p.val) q
            ((X.map (SimplexHom.front p.val (q + 1) (m + 1) (by omega))).f x)) ⊗ₜ[k]
        GComplex.sumIncl (fun j => shiftN (Y.obj j) j) q
          ((Y.map (SimplexHom.back (p.val + 1) q (m + 1) (by omega))).f y)) +
      (-(Int.negOnePow (p.val : ℤ) : ℤ) : k) •
        (GComplex.sumIncl (fun j => shiftN (X.obj j) j) p.val
          (sgnPow (X.obj p.val) q
            ((X.map (SimplexHom.front p.val (q + 1) (m + 1) (by omega))).f x)) ⊗ₜ[k]
        GComplex.sumIncl (fun j => shiftN (Y.obj j) j) q
          ((Y.map (SimplexHom.back (p.val + 1) q (m + 1) (by omega))).f y)) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg, Int.cast_neg, neg_neg,
      ← add_smul, add_neg_cancel, zero_smul]
  have hRpart : ∑ r : Fin (q + 1),
        (-(Int.negOnePow (e (Sum.inr r)).val : ℤ) : k) •
          (GComplex.sumIncl (fun j => shiftN (X.obj j) j) p.val
            (sgnPow (X.obj p.val) q
              ((X.map ((SimplexHom.coface m (e (Sum.inr r))).comp
                (SimplexHom.front p.val q m hpq))).f x)) ⊗ₜ[k]
          GComplex.sumIncl (fun j => shiftN (Y.obj j) j) q
            ((Y.map ((SimplexHom.coface m (e (Sum.inr r))).comp
              (SimplexHom.back p.val q m hpq))).f y)) =
      ∑ r : Fin (q + 1), (-(Int.negOnePow ((p.val + r.val + 1 : ℕ) : ℤ) : ℤ) : k) •
        (GComplex.sumIncl (fun j => shiftN (X.obj j) j) p.val
          (sgnPow (X.obj p.val) q
            ((X.map ((SimplexHom.coface m ⟨p.val + r.val + 1, by omega⟩).comp
              (SimplexHom.front p.val q m hpq))).f x)) ⊗ₜ[k]
        GComplex.sumIncl (fun j => shiftN (Y.obj j) j) q
          ((Y.map ((SimplexHom.coface m ⟨p.val + r.val + 1, by omega⟩).comp
            (SimplexHom.back p.val q m hpq))).f y)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have he : e (Sum.inr r) = ⟨p.val + r.val + 1, by omega⟩ := Fin.ext (by simp [e]; omega)
    rw [he]
  have hLpart : ∑ i : Fin (p.val + 1),
        (-(Int.negOnePow (e (Sum.inl i)).val : ℤ) : k) •
          (GComplex.sumIncl (fun j => shiftN (X.obj j) j) p.val
            (sgnPow (X.obj p.val) q
              ((X.map ((SimplexHom.coface m (e (Sum.inl i))).comp
                (SimplexHom.front p.val q m hpq))).f x)) ⊗ₜ[k]
          GComplex.sumIncl (fun j => shiftN (Y.obj j) j) q
            ((Y.map ((SimplexHom.coface m (e (Sum.inl i))).comp
              (SimplexHom.back p.val q m hpq))).f y)) =
      ∑ i : Fin (p.val + 1), (-(Int.negOnePow i.val : ℤ) : k) •
        (GComplex.sumIncl (fun j => shiftN (X.obj j) j) p.val
          (sgnPow (X.obj p.val) q
            ((X.map ((SimplexHom.coface m ⟨i.val, by omega⟩).comp
              (SimplexHom.front p.val q m hpq))).f x)) ⊗ₜ[k]
        GComplex.sumIncl (fun j => shiftN (Y.obj j) j) q
          ((Y.map ((SimplexHom.coface m ⟨i.val, by omega⟩).comp
            (SimplexHom.back p.val q m hpq))).f y)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : e (Sum.inl i) = ⟨i.val, by omega⟩ := Fin.ext (by simp [e])
    rw [he]
  rw [hRpart, hLpart]
  set tL := ∑ i : Fin (p.val + 1), (-(Int.negOnePow i.val : ℤ) : k) •
    (GComplex.sumIncl (fun j => shiftN (X.obj j) j) p.val
      (sgnPow (X.obj p.val) q
        ((X.map ((SimplexHom.coface m ⟨i.val, by omega⟩).comp
          (SimplexHom.front p.val q m hpq))).f x)) ⊗ₜ[k]
    GComplex.sumIncl (fun j => shiftN (Y.obj j) j) q
      ((Y.map ((SimplexHom.coface m ⟨i.val, by omega⟩).comp
        (SimplexHom.back p.val q m hpq))).f y))
  set tR := ∑ r : Fin (q + 1), (-(Int.negOnePow ((p.val + r.val + 1 : ℕ) : ℤ) : ℤ) : k) •
    (GComplex.sumIncl (fun j => shiftN (X.obj j) j) p.val
      (sgnPow (X.obj p.val) q
        ((X.map ((SimplexHom.coface m ⟨p.val + r.val + 1, by omega⟩).comp
          (SimplexHom.front p.val q m hpq))).f x)) ⊗ₜ[k]
    GComplex.sumIncl (fun j => shiftN (Y.obj j) j) q
      ((Y.map ((SimplexHom.coface m ⟨p.val + r.val + 1, by omega⟩).comp
        (SimplexHom.back p.val q m hpq))).f y))
  set tC₁ := (-(Int.negOnePow ((p.val + 1 : ℕ) : ℤ) : ℤ) : k) •
    (GComplex.sumIncl (fun j => shiftN (X.obj j) j) p.val
      (sgnPow (X.obj p.val) q
        ((X.map (SimplexHom.front p.val (q + 1) (m + 1) (by omega))).f x)) ⊗ₜ[k]
    GComplex.sumIncl (fun j => shiftN (Y.obj j) j) q
      ((Y.map (SimplexHom.back (p.val + 1) q (m + 1) (by omega))).f y))
  set tC₂ := (-(Int.negOnePow (p.val : ℤ) : ℤ) : k) •
    (GComplex.sumIncl (fun j => shiftN (X.obj j) j) p.val
      (sgnPow (X.obj p.val) q
        ((X.map (SimplexHom.front p.val (q + 1) (m + 1) (by omega))).f x)) ⊗ₜ[k]
    GComplex.sumIncl (fun j => shiftN (Y.obj j) j) q
      ((Y.map (SimplexHom.back (p.val + 1) q (m + 1) (by omega))).f y))
  calc tL + tR = tL + tR + 0 := (add_zero _).symm
    _ = tL + tR + (tC₁ + tC₂) := by rw [hcancel]
    _ = (tL + tC₁) + (tC₂ + tR) := by abel

/-- Simplicial boundary part of the tensor product differential on `tot X ⊗ tot Y`. -/
def tensorTotBoundary (X Y : SimplicialGComplex k) :
    X.TotV ⊗[k] Y.TotV →ₗ[k] X.TotV ⊗[k] Y.TotV :=
  TensorProduct.map X.totBoundary (LinearMap.id : Y.TotV →ₗ[k] Y.TotV) +
    TensorProduct.map X.totInternal.sgn Y.totBoundary

private theorem tot_tensor_d_split (X Y : SimplicialGComplex k) :
    let dTot : X.TotV ⊗[k] Y.TotV →ₗ[k] X.TotV ⊗[k] Y.TotV := (X.tot.tensor Y.tot).d
    let dInt : X.TotV ⊗[k] Y.TotV →ₗ[k] X.TotV ⊗[k] Y.TotV :=
      (X.totInternal.tensor Y.totInternal).d
    dTot = dInt + tensorTotBoundary X Y := by
  intro dTot dInt
  refine TensorProduct.ext' fun (a : X.TotV) (b : Y.TotV) => ?_
  have hL : dTot (a ⊗ₜ[k] b) =
      (X.totInternal.d a + X.totBoundary a) ⊗ₜ[k] b +
        X.totInternal.sgn a ⊗ₜ[k] (Y.totInternal.d b + Y.totBoundary b) := by
    change (TensorProduct.map (X.totInternal.d + X.totBoundary)
        (LinearMap.id : Y.TotV →ₗ[k] Y.TotV) +
      TensorProduct.map X.totInternal.sgn (Y.totInternal.d + Y.totBoundary)) (a ⊗ₜ[k] b) = _
    rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.add_apply, LinearMap.add_apply, LinearMap.id_apply]
  have hI : dInt (a ⊗ₜ[k] b) =
      X.totInternal.d a ⊗ₜ[k] b + X.totInternal.sgn a ⊗ₜ[k] Y.totInternal.d b := by
    change (TensorProduct.map X.totInternal.d (LinearMap.id : Y.TotV →ₗ[k] Y.TotV) +
      TensorProduct.map X.totInternal.sgn Y.totInternal.d) (a ⊗ₜ[k] b) = _
    rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
  have hB : tensorTotBoundary X Y (a ⊗ₜ[k] b) =
      X.totBoundary a ⊗ₜ[k] b + X.totInternal.sgn a ⊗ₜ[k] Y.totBoundary b := by
    unfold tensorTotBoundary
    rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
  rw [LinearMap.add_apply, hL, hI, hB, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

private theorem awHom_comm_boundary (X Y : SimplicialGComplex k) (n : ℕ)
    (x : (X.obj n).V) (y : (Y.obj n).V) :
    (awInternal X Y).f ((diagProd X Y).totBoundary
        (GComplex.sumIncl (fun m => shiftN ((diagProd X Y).obj m) m) n (x ⊗ₜ[k] y))) =
      tensorTotBoundary X Y
        ((awInternal X Y).f
          (GComplex.sumIncl (fun m => shiftN ((diagProd X Y).obj m) m) n (x ⊗ₜ[k] y))) := by
  cases n with
  | zero =>
    rw [totBoundary_incl_zero, map_zero, awInternal_incl, Fin.sum_univ_one]
    unfold tensorTotBoundary
    rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
    change 0 = X.totBoundary (GComplex.sumIncl (fun i => shiftN (X.obj i) i) 0 _) ⊗ₜ[k] _ +
      _ ⊗ₜ[k] Y.totBoundary (GComplex.sumIncl (fun j => shiftN (Y.obj j) j) 0 _)
    rw [totBoundary_incl_zero, totBoundary_incl_zero, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero]
  | succ m =>
    rw [totBoundary_incl_succ, simplicialD_apply]
    have hLHS : (awInternal X Y).f (GComplex.sumIncl (fun r => shiftN ((diagProd X Y).obj r) r) m
        (∑ i : Fin (m + 2), (-(Int.negOnePow i.val : ℤ) : k) •
          ((diagProd X Y).map (SimplexHom.coface m i)).f (x ⊗ₜ[k] y))) =
        ∑ p : Fin (m + 1), ∑ i : Fin (m + 2),
          (-(Int.negOnePow i.val : ℤ) : k) •
            (GComplex.sumIncl (fun j => shiftN (X.obj j) j) p.val
              (sgnPow (X.obj p.val) (m - p.val)
                ((X.map ((SimplexHom.coface m i).comp
                  (SimplexHom.front p.val (m - p.val) m (by omega)))).f x)) ⊗ₜ[k]
            GComplex.sumIncl (fun j => shiftN (Y.obj j) j) (m - p.val)
              ((Y.map ((SimplexHom.coface m i).comp
                (SimplexHom.back p.val (m - p.val) m (by omega)))).f y)) := by
      simp only [map_sum, map_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show ((diagProd X Y).map (SimplexHom.coface m i)).f (x ⊗ₜ[k] y) =
          (X.map (SimplexHom.coface m i)).f x ⊗ₜ[k] (Y.map (SimplexHom.coface m i)).f y from
            TensorProduct.map_tmul _ _ _ _,
        awInternal_incl, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [X.map_comp, Y.map_comp]; rfl
    rw [hLHS, awInternal_incl]
    unfold tensorTotBoundary
    rw [LinearMap.add_apply, map_sum, map_sum,
      Fin.sum_univ_succ (n := m + 1), Fin.sum_univ_castSucc (n := m + 1)]
    have hL0 : TensorProduct.map X.totBoundary (LinearMap.id : Y.TotV →ₗ[k] Y.TotV)
        (GComplex.sumIncl (fun i => shiftN (X.obj i) i) (0 : Fin (m + 2)).val
          (sgnPow (X.obj (0 : Fin (m + 2)).val) (m + 1 - (0 : Fin (m + 2)).val)
            ((X.map (SimplexHom.front (0 : Fin (m + 2)).val
              (m + 1 - (0 : Fin (m + 2)).val) (m + 1) (by omega))).f x)) ⊗ₜ[k]
        GComplex.sumIncl (fun j => shiftN (Y.obj j) j) (m + 1 - (0 : Fin (m + 2)).val)
          ((Y.map (SimplexHom.back (0 : Fin (m + 2)).val
            (m + 1 - (0 : Fin (m + 2)).val) (m + 1) (by omega))).f y)) = 0 := by
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      change X.totBoundary (GComplex.sumIncl (fun i => shiftN (X.obj i) i) 0 _) ⊗ₜ[k] _ = 0
      rw [totBoundary_incl_zero, TensorProduct.zero_tmul]
    have hRlast : TensorProduct.map X.totInternal.sgn Y.totBoundary
        (GComplex.sumIncl (fun i => shiftN (X.obj i) i) (Fin.last (m + 1)).val
          (sgnPow (X.obj (Fin.last (m + 1)).val) (m + 1 - (Fin.last (m + 1)).val)
            ((X.map (SimplexHom.front (Fin.last (m + 1)).val
              (m + 1 - (Fin.last (m + 1)).val) (m + 1) (by omega))).f x)) ⊗ₜ[k]
        GComplex.sumIncl (fun j => shiftN (Y.obj j) j) (m + 1 - (Fin.last (m + 1)).val)
          ((Y.map (SimplexHom.back (Fin.last (m + 1)).val
            (m + 1 - (Fin.last (m + 1)).val) (m + 1) (by omega))).f y)) = 0 := by
      rw [awTerm_congr X Y (p' := m + 1) (q' := 0) (Fin.val_last (m + 1)) (by simp)
        (by omega) (by omega), TensorProduct.map_tmul, totBoundary_incl_zero,
        TensorProduct.tmul_zero]
    rw [hL0, hRlast, zero_add, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => awHom_comm_succ_term X Y m p x y

/-- The Alexander–Whitney chain map `tot (diagProd X Y) → tot X ⊗ tot Y`. -/
def awHom (X Y : SimplicialGComplex k) :
    GComplex.Hom (diagProd X Y).tot (X.tot.tensor Y.tot) where
  f := (awInternal X Y).f
  comm := by
    refine tot_ext (diagProd X Y) fun n z => ?_
    let L : ((diagProd X Y).obj n).V →ₗ[k] X.TotV ⊗[k] Y.TotV :=
      (awInternal X Y).f ∘ₗ (diagProd X Y).tot.d ∘ₗ totIncl (diagProd X Y) n
    let R : ((diagProd X Y).obj n).V →ₗ[k] X.TotV ⊗[k] Y.TotV :=
      (X.tot.tensor Y.tot).d ∘ₗ (awInternal X Y).f ∘ₗ totIncl (diagProd X Y) n
    suffices h : L = R from LinearMap.congr_fun h z
    refine TensorProduct.ext' fun x y => ?_
    let w : (diagProd X Y).TotV :=
      GComplex.sumIncl (fun m => shiftN ((diagProd X Y).obj m) m) n (x ⊗ₜ[k] y)
    let dInt : X.TotV ⊗[k] Y.TotV →ₗ[k] X.TotV ⊗[k] Y.TotV :=
      (X.totInternal.tensor Y.totInternal).d
    have hint : (awInternal X Y).f ((diagProd X Y).totInternal.d w) =
        dInt ((awInternal X Y).f w) :=
      (awInternal X Y).comm_apply w
    have hsplit : ((X.tot.tensor Y.tot).d : X.TotV ⊗[k] Y.TotV →ₗ[k] X.TotV ⊗[k] Y.TotV)
          ((awInternal X Y).f w) =
        dInt ((awInternal X Y).f w) + tensorTotBoundary X Y ((awInternal X Y).f w) :=
      LinearMap.congr_fun (tot_tensor_d_split X Y) ((awInternal X Y).f w)
    have hbdry := awHom_comm_boundary X Y n x y
    change (awInternal X Y).f ((diagProd X Y).totInternal.d w + (diagProd X Y).totBoundary w) =
      ((X.tot.tensor Y.tot).d : X.TotV ⊗[k] Y.TotV →ₗ[k] X.TotV ⊗[k] Y.TotV)
        ((awInternal X Y).f w)
    rw [map_add, hint, hsplit, hbdry]
  deg_le h q := (awInternal X Y).deg_le h q

/-- `ezHom ∘ awHom` evaluates the universal `univEZAW` at each simplicial degree. -/
theorem ezHom_comp_awHom_incl (X Y : SimplicialGComplex k) (n : ℕ)
    (z : ((diagProd X Y).obj n).V) :
    (ezHom X Y).f ((awHom X Y).f (totIncl (diagProd X Y) n z)) =
      totIncl (diagProd X Y) n ((evalPair X Y (Univ.univEZAW n)).f z) := by
  let L : ((diagProd X Y).obj n).V →ₗ[k] (diagProd X Y).tot.V :=
    (ezHom X Y).f ∘ₗ (awHom X Y).f ∘ₗ totIncl (diagProd X Y) n
  let R : ((diagProd X Y).obj n).V →ₗ[k] (diagProd X Y).tot.V :=
    totIncl (diagProd X Y) n ∘ₗ (evalPair X Y (Univ.univEZAW n)).f
  suffices h : L = R from LinearMap.congr_fun h z
  refine TensorProduct.ext' fun x y => ?_
  change (ezInternal X Y).f ((awInternal X Y).f
      (GComplex.sumIncl (fun m => shiftN ((diagProd X Y).obj m) m) n (x ⊗ₜ[k] y))) =
    GComplex.sumIncl (fun m => shiftN ((diagProd X Y).obj m) m) n
      ((evalPair X Y (Univ.univEZAW n)).f (x ⊗ₜ[k] y))
  rw [awInternal_incl, map_sum, Univ.univEZAW, evalPair_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ezInternal_incl_at X Y p.val (n - p.val) n (by omega), evalPair_awCompose]
  congr 1
  rw [LinearMap.comp_apply]
  rw [show ((X.map (SimplexHom.front p.val (n - p.val) n (by omega))).tensorMap
      (Y.map (SimplexHom.back p.val (n - p.val) n (by omega)))).f (x ⊗ₜ[k] y) =
      (X.map (SimplexHom.front p.val (n - p.val) n (by omega))).f x ⊗ₜ[k]
        (Y.map (SimplexHom.back p.val (n - p.val) n (by omega))).f y from
      TensorProduct.map_tmul _ _ _ _]
  have hsgn : sgnPow (X.obj p.val) (n - p.val) (sgnPow (X.obj p.val) (n - p.val)
        ((X.map (SimplexHom.front p.val (n - p.val) n (by omega))).f x)) =
      (X.map (SimplexHom.front p.val (n - p.val) n (by omega))).f x :=
    LinearMap.congr_fun (sgnPow_comp_sgnPow (X.obj p.val) (n - p.val)) _
  rw [hsgn]

/-- The universal Eilenberg–MacLane contracting homotopy of bidegree `(-1, 0)` on
`tot (diagProd X Y)`. -/
def ezHomotopy (X Y : SimplicialGComplex k) :
    (diagProd X Y).tot.V →ₗ[k] (diagProd X Y).tot.V :=
  totLift (diagProd X Y) fun n =>
    -(totIncl (diagProd X Y) (n + 1) ∘ₗ (evalPair X Y (Univ.univHomotopy n)).f)

theorem ezHomotopy_incl (X Y : SimplicialGComplex k) (n : ℕ) (z : ((diagProd X Y).obj n).V) :
    ezHomotopy X Y (totIncl (diagProd X Y) n z) =
      -totIncl (diagProd X Y) (n + 1) ((evalPair X Y (Univ.univHomotopy n)).f z) :=
  totLift_incl (diagProd X Y) _ n z

theorem ezHomotopy_deg (X Y : SimplicialGComplex k) {h q : ℤ} {z : (diagProd X Y).tot.V}
    (hz : z ∈ (diagProd X Y).tot.deg h q) :
    ezHomotopy X Y z ∈ (diagProd X Y).tot.deg (h - 1) q := by
  refine tot_deg_le (diagProd X Y)
    (S := ((diagProd X Y).tot.deg (h - 1) q).comap (ezHomotopy X Y)) (fun n y hy => ?_) hz
  change ezHomotopy X Y (totIncl (diagProd X Y) n y) ∈ (diagProd X Y).tot.deg (h - 1) q
  rw [ezHomotopy_incl]
  refine neg_mem (totIncl_mem (diagProd X Y) (n + 1) ?_)
  have hdeg : h - 1 + ((n + 1 : ℕ) : ℤ) = h + n := by push_cast; ring
  rw [hdeg]
  exact (evalPair X Y (Univ.univHomotopy n)).deg_le (h + n) q hy

/-- Strict contracting homotopy identity `d h + h d = id - ez ∘ aw` on `tot (diagProd X Y)`. -/
theorem ezHomotopy_contract (X Y : SimplicialGComplex k) (z : (diagProd X Y).tot.V) :
    (diagProd X Y).tot.d (ezHomotopy X Y z) + ezHomotopy X Y ((diagProd X Y).tot.d z) =
      z - (ezHom X Y).f ((awHom X Y).f z) := by
  let L : (diagProd X Y).tot.V →ₗ[k] (diagProd X Y).tot.V :=
    (diagProd X Y).tot.d ∘ₗ ezHomotopy X Y + ezHomotopy X Y ∘ₗ (diagProd X Y).tot.d
  let R : (diagProd X Y).tot.V →ₗ[k] (diagProd X Y).tot.V :=
    LinearMap.id - (ezHom X Y).f ∘ₗ (awHom X Y).f
  suffices h : L = R from LinearMap.congr_fun h z
  refine tot_ext (diagProd X Y) fun n y => ?_
  change (diagProd X Y).tot.d (ezHomotopy X Y (totIncl (diagProd X Y) n y)) +
      ezHomotopy X Y ((diagProd X Y).tot.d (totIncl (diagProd X Y) n y)) =
    totIncl (diagProd X Y) n y - (ezHom X Y).f ((awHom X Y).f (totIncl (diagProd X Y) n y))
  rw [ezHomotopy_incl, map_neg, tot_d_incl_succ, ezHom_comp_awHom_incl]
  have hint :
      -(totIncl (diagProd X Y) (n + 1)
          (((Int.negOnePow (n + 1 : ℕ) : ℤ) : k) •
            ((diagProd X Y).obj (n + 1)).d ((evalPair X Y (Univ.univHomotopy n)).f y))) +
      -(totIncl (diagProd X Y) (n + 1)
          ((evalPair X Y (Univ.univHomotopy n)).f
            (((Int.negOnePow n : ℤ) : k) • ((diagProd X Y).obj n).d y))) = 0 := by
    rw [← neg_add, ← map_add, neg_eq_zero]
    convert map_zero (totIncl (diagProd X Y) (n + 1))
    rw [map_smul, (evalPair X Y (Univ.univHomotopy n)).comm_apply, Nat.cast_add, Nat.cast_one,
      Int.negOnePow_succ, Units.val_neg, Int.cast_neg, neg_smul, neg_add_cancel]
  cases n with
  | zero =>
    rw [tot_d_incl_zero, ezHomotopy_incl]
    have h0' : (((Int.negOnePow (0 : ℕ) : ℤ) : k) • ((diagProd X Y).obj 0).d y) =
        ((diagProd X Y).obj 0).d y := by simp
    rw [h0'] at hint
    have hbdry : -totIncl (diagProd X Y) 0
          (((diagProd X Y).simplicialD 0).f ((evalPair X Y (Univ.univHomotopy 0)).f y)) =
        totIncl (diagProd X Y) 0 y -
          totIncl (diagProd X Y) 0 ((evalPair X Y (Univ.univEZAW 0)).f y) := by
      have h0 := LinearMap.congr_fun (evalPair_postBoundary X Y (Univ.univHomotopy 0)) y
      rw [Univ.univHomotopy_contract_zero, evalPair_sub, evalPair_single,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.comp_apply] at h0
      have hid : ((1 : ℤ) : k) •
          ((X.map (SimplexHom.id 0)).tensorMap (Y.map (SimplexHom.id 0))).f y = y := by
        rw [Int.cast_one, one_smul]
        exact LinearMap.congr_fun (congrArg GComplex.Hom.f ((diagProd X Y).map_id 0)) y
      rw [hid] at h0
      rw [← map_neg (totIncl (diagProd X Y) 0), ← h0, map_sub]
    rw [neg_add]
    calc _ = (-(totIncl (diagProd X Y) 1 (((Int.negOnePow (1 : ℕ) : ℤ) : k) •
                ((diagProd X Y).obj 1).d ((evalPair X Y (Univ.univHomotopy 0)).f y))) +
              -(totIncl (diagProd X Y) 1
                ((evalPair X Y (Univ.univHomotopy 0)).f (((diagProd X Y).obj 0).d y)))) +
            (-totIncl (diagProd X Y) 0 (((diagProd X Y).simplicialD 0).f
              ((evalPair X Y (Univ.univHomotopy 0)).f y))) := by abel
      _ = _ := by rw [hint, zero_add, hbdry]
  | succ m =>
    rw [tot_d_incl_succ, map_add, ezHomotopy_incl, ezHomotopy_incl, neg_add]
    have hbdry : -totIncl (diagProd X Y) (m + 1)
          (((diagProd X Y).simplicialD (m + 1)).f
            ((evalPair X Y (Univ.univHomotopy (m + 1))).f y)) +
        -totIncl (diagProd X Y) (m + 1)
          ((evalPair X Y (Univ.univHomotopy m)).f (((diagProd X Y).simplicialD m).f y)) =
        totIncl (diagProd X Y) (m + 1) y -
          totIncl (diagProd X Y) (m + 1) ((evalPair X Y (Univ.univEZAW (m + 1))).f y) := by
      have hpost := LinearMap.congr_fun (evalPair_postBoundary X Y (Univ.univHomotopy (m + 1))) y
      have hpre := LinearMap.congr_fun (evalPair_preBoundary X Y (Univ.univHomotopy m)) y
      have hsum : (evalPair X Y (Univ.postBoundary (Univ.univHomotopy (m + 1)))).f y +
          (evalPair X Y (Univ.preBoundary (Univ.univHomotopy m))).f y =
          y - (evalPair X Y (Univ.univEZAW (m + 1))).f y := by
        rw [← LinearMap.add_apply, ← evalPair_add, Univ.univHomotopy_contract, evalPair_sub,
          evalPair_single, LinearMap.sub_apply, LinearMap.smul_apply]
        have hid : ((1 : ℤ) : k) • ((X.map (SimplexHom.id (m + 1))).tensorMap
            (Y.map (SimplexHom.id (m + 1)))).f y = y := by
          rw [Int.cast_one, one_smul]
          exact LinearMap.congr_fun (congrArg GComplex.Hom.f ((diagProd X Y).map_id (m + 1))) y
        rw [hid]
      rw [hpost, hpre] at hsum
      simp only [LinearMap.neg_apply, LinearMap.comp_apply] at hsum
      rw [← map_neg (totIncl (diagProd X Y) (m + 1)),
        ← map_neg (totIncl (diagProd X Y) (m + 1)), ← map_add, hsum, map_sub]
    calc _ = (-(totIncl (diagProd X Y) (m + 2)
                (((Int.negOnePow (m + 2 : ℕ) : ℤ) : k) •
                  ((diagProd X Y).obj (m + 2)).d
                    ((evalPair X Y (Univ.univHomotopy (m + 1))).f y))) +
              -(totIncl (diagProd X Y) (m + 2)
                ((evalPair X Y (Univ.univHomotopy (m + 1))).f
                  (((Int.negOnePow (m + 1 : ℕ) : ℤ) : k) •
                    ((diagProd X Y).obj (m + 1)).d y)))) +
            (-totIncl (diagProd X Y) (m + 1) (((diagProd X Y).simplicialD (m + 1)).f
                ((evalPair X Y (Univ.univHomotopy (m + 1))).f y)) +
              -totIncl (diagProd X Y) (m + 1) ((evalPair X Y (Univ.univHomotopy m)).f
                (((diagProd X Y).simplicialD m).f y))) := by abel
      _ = _ := by rw [hint, zero_add, hbdry]

/-! ### Degeneracy submodules and preservation by `awHom`, `ezHomotopy`, and `awHom ∘ ezHom - id` -/

/-- Degenerate `n`-simplices of `X`: the sum of images of all degeneracies `s_j`. -/
def degenSubmodule (X : SimplicialGComplex k) : (n : ℕ) → Submodule k (X.obj n).V
  | 0 => ⊥
  | n + 1 => ⨆ j : Fin (n + 1), LinearMap.range (X.map (SimplexHom.codegen n j)).f

/-- Total degenerate submodule of `tot X`. -/
def totDegenSubmodule (X : SimplicialGComplex k) : Submodule k X.tot.V :=
  ⨆ n : ℕ, (degenSubmodule X n).map (totIncl X n)

/-- Degenerate submodule of `tot X ⊗ tot Y`: degenerates in either factor. -/
def tensorDegenSubmodule (X Y : SimplicialGComplex k) :
    Submodule k (X.tot.tensor Y.tot).V :=
  LinearMap.range (TensorProduct.map (totDegenSubmodule X).subtype
      (LinearMap.id : Y.tot.V →ₗ[k] Y.tot.V)) ⊔
  LinearMap.range (TensorProduct.map (LinearMap.id : X.tot.V →ₗ[k] X.tot.V)
      (totDegenSubmodule Y).subtype)

theorem map_mem_degenSubmodule (X : SimplicialGComplex k) {m n : ℕ}
    (α : SimplexHom m n) (hα : SimplexHom.IsDegenerate α) (x : (X.obj n).V) :
    (X.map α).f x ∈ degenSubmodule X m := by
  cases m with
  | zero => exact absurd hα (by rintro ⟨j, _⟩; exact Fin.elim0 j)
  | succ m' =>
    obtain ⟨j, hj⟩ := hα
    have hfac := SimplexHom.factor_codegen α j hj
    rw [← hfac, X.map_comp]
    refine Submodule.mem_iSup_of_mem j ?_
    exact ⟨(X.map (α.comp (SimplexHom.coface m' j.castSucc))).f x, rfl⟩

theorem diagProd_map_mem_degenSubmodule (X Y : SimplicialGComplex k) {m n : ℕ}
    (p : SimplexHom m n × SimplexHom m n) (hp : SimplexHom.IsDegeneratePair p)
    (z : ((diagProd X Y).obj n).V) :
    ((X.map p.1).tensorMap (Y.map p.2)).f z ∈ degenSubmodule (diagProd X Y) m := by
  cases m with
  | zero => exact absurd hp (by rintro ⟨j, _⟩; exact Fin.elim0 j)
  | succ m' =>
    obtain ⟨j, hj1, hj2⟩ := hp
    have h1 := SimplexHom.factor_codegen p.1 j hj1
    have h2 := SimplexHom.factor_codegen p.2 j hj2
    have hcomp : ((X.map p.1).tensorMap (Y.map p.2)).f z =
        ((diagProd X Y).map (SimplexHom.codegen m' j)).f
          (((X.map (p.1.comp (SimplexHom.coface m' j.castSucc))).tensorMap
            (Y.map (p.2.comp (SimplexHom.coface m' j.castSucc)))).f z) := by
      conv_lhs => rw [← h1, ← h2]
      rw [X.map_comp, Y.map_comp]
      exact LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) z
    rw [hcomp]
    exact Submodule.mem_iSup_of_mem j ⟨_, rfl⟩

theorem sgnPow_mem_degenSubmodule (X : SimplicialGComplex k) (n s : ℕ) {x : (X.obj n).V}
    (hx : x ∈ degenSubmodule X n) : sgnPow (X.obj n) s x ∈ degenSubmodule X n := by
  cases n with
  | zero =>
    rw [degenSubmodule, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  | succ n' =>
    have hle : degenSubmodule X (n' + 1) ≤
        (degenSubmodule X (n' + 1)).comap (sgnPow (X.obj (n' + 1)) s) := by
      refine iSup_le fun j => ?_
      rintro _ ⟨y, rfl⟩
      change sgnPow (X.obj (n' + 1)) s ((X.map (SimplexHom.codegen n' j)).f y) ∈
        degenSubmodule X (n' + 1)
      have hcomm : sgnPow (X.obj (n' + 1)) s ((X.map (SimplexHom.codegen n' j)).f y) =
          (X.map (SimplexHom.codegen n' j)).f (sgnPow (X.obj n') s y) :=
        LinearMap.congr_fun (sgnPow_comp_hom (X.map (SimplexHom.codegen n' j)) s) y
      rw [hcomm]
      exact Submodule.mem_iSup_of_mem j ⟨sgnPow (X.obj n') s y, rfl⟩
    exact hle hx

theorem tmul_mem_tensorDegen_left (X Y : SimplicialGComplex k) {x : X.tot.V}
    (hx : x ∈ totDegenSubmodule X) (y : Y.tot.V) :
    x ⊗ₜ[k] y ∈ tensorDegenSubmodule X Y :=
  Submodule.mem_sup_left ⟨⟨x, hx⟩ ⊗ₜ[k] y, rfl⟩

theorem tmul_mem_tensorDegen_right (X Y : SimplicialGComplex k) (x : X.tot.V) {y : Y.tot.V}
    (hy : y ∈ totDegenSubmodule Y) :
    x ⊗ₜ[k] y ∈ tensorDegenSubmodule X Y :=
  Submodule.mem_sup_right ⟨x ⊗ₜ[k] ⟨y, hy⟩, rfl⟩

/-- `ezHomotopy` preserves the total degenerate submodule. -/
theorem ezHomotopy_maps_degen (X Y : SimplicialGComplex k) :
    totDegenSubmodule (diagProd X Y) ≤
      (totDegenSubmodule (diagProd X Y)).comap (ezHomotopy X Y) := by
  refine iSup_le fun n => ?_
  cases n with
  | zero => simp [degenSubmodule]
  | succ m =>
    rw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun j => ?_
    rintro _ ⟨z, rfl⟩
    change ezHomotopy X Y (totIncl (diagProd X Y) (m + 1)
        (((diagProd X Y).map (SimplexHom.codegen m j)).f z)) ∈ totDegenSubmodule (diagProd X Y)
    rw [ezHomotopy_incl]
    refine neg_mem (Submodule.mem_iSup_of_mem (m + 2) (Submodule.mem_map_of_mem ?_))
    have hpre := LinearMap.congr_fun
      (evalPair_preComp X Y (SimplexHom.codegen m j) (Univ.univHomotopy (m + 1))) z
    rw [LinearMap.comp_apply] at hpre
    rw [← hpre, evalPair_f, Finsupp.sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [LinearMap.smul_apply]
    exact Submodule.smul_mem _ _
      (diagProd_map_mem_degenSubmodule X Y p (Univ.univHomotopy_degen m j p hp) z)

/-- `awHom` sends degenerate chains of `diagProd X Y` into `tensorDegenSubmodule X Y`. -/
theorem awHom_maps_degen (X Y : SimplicialGComplex k) :
    totDegenSubmodule (diagProd X Y) ≤
      (tensorDegenSubmodule X Y).comap (awHom X Y).f := by
  refine iSup_le fun n => ?_
  cases n with
  | zero => simp [degenSubmodule]
  | succ m =>
    rw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun j => ?_
    rintro _ ⟨z, rfl⟩
    change (awHom X Y).f (totIncl (diagProd X Y) (m + 1)
        (((diagProd X Y).map (SimplexHom.codegen m j)).f z)) ∈ tensorDegenSubmodule X Y
    refine TensorProduct.inductionOn z (fun x y => ?_) (fun a b ha hb => by
      rw [map_add, map_add, map_add]
      exact add_mem ha hb)
    rw [show ((diagProd X Y).map (SimplexHom.codegen m j)).f (x ⊗ₜ[k] y) =
        (X.map (SimplexHom.codegen m j)).f x ⊗ₜ[k] (Y.map (SimplexHom.codegen m j)).f y from
      TensorProduct.map_tmul _ _ _ _]
    change (awInternal X Y).f (GComplex.sumIncl (fun r => shiftN ((diagProd X Y).obj r) r) (m + 1)
        ((X.map (SimplexHom.codegen m j)).f x ⊗ₜ[k] (Y.map (SimplexHom.codegen m j)).f y)) ∈
      tensorDegenSubmodule X Y
    rw [awInternal_incl]
    refine Submodule.sum_mem _ fun p _ => ?_
    by_cases hjp : j.val < p.val
    · refine tmul_mem_tensorDegen_left X Y ?_ _
      refine Submodule.mem_iSup_of_mem p.val (Submodule.mem_map_of_mem ?_)
      refine sgnPow_mem_degenSubmodule X p.val (m + 1 - p.val) ?_
      change ((X.map (SimplexHom.front p.val (m + 1 - p.val) (m + 1) (by omega))).comp
          (X.map (SimplexHom.codegen m j))).f x ∈ degenSubmodule X p.val
      rw [← X.map_comp]
      refine map_mem_degenSubmodule X _ ?_ x
      refine ⟨⟨j.val, by omega⟩, ?_⟩
      apply Fin.ext
      rw [SimplexHom.comp_apply, SimplexHom.comp_apply, SimplexHom.codegen_val,
        SimplexHom.codegen_val]
      split_ifs <;> simp_all
    · refine tmul_mem_tensorDegen_right X Y _ ?_
      refine Submodule.mem_iSup_of_mem (m + 1 - p.val) (Submodule.mem_map_of_mem ?_)
      change ((Y.map (SimplexHom.back p.val (m + 1 - p.val) (m + 1) (by omega))).comp
          (Y.map (SimplexHom.codegen m j))).f y ∈ degenSubmodule Y (m + 1 - p.val)
      rw [← Y.map_comp]
      refine map_mem_degenSubmodule Y _ ?_ y
      refine ⟨⟨j.val - p.val, by omega⟩, ?_⟩
      apply Fin.ext
      rw [SimplexHom.comp_apply, SimplexHom.comp_apply, SimplexHom.codegen_val,
        SimplexHom.codegen_val]
      split_ifs <;> simp_all <;> omega

private def awPostMap (X Y : SimplicialGComplex k) (p q : ℕ) :
    ((X.obj p).tensor (Y.obj q)).V →ₗ[k] (X.tot.tensor Y.tot).V :=
  TensorProduct.map (totIncl X p ∘ₗ sgnPow (X.obj p) q) (totIncl Y q)

private theorem awPostMap_tmul (X Y : SimplicialGComplex k) (p q : ℕ)
    (x : (X.obj p).V) (y : (Y.obj q).V) :
    awPostMap X Y p q (x ⊗ₜ[k] y) =
      totIncl X p (sgnPow (X.obj p) q x) ⊗ₜ[k] totIncl Y q y :=
  TensorProduct.map_tmul _ _ _ _

private def awPostEval (X Y : SimplicialGComplex k) {r s : ℕ} (p q : ℕ)
    (u : UnivBipair p q r s) :
    ((X.obj r).tensor (Y.obj s)).V →ₗ[k] (X.tot.tensor Y.tot).V :=
  awPostMap X Y p q ∘ₗ (evalBipair X Y u).f

private theorem awPostEval_sub (X Y : SimplicialGComplex k) {r s : ℕ} (p q : ℕ)
    (u v : UnivBipair p q r s) (z : ((X.obj r).tensor (Y.obj s)).V) :
    awPostEval X Y p q u z - awPostEval X Y p q v z =
      awPostEval X Y p q (u - v) z := by
  simp only [awPostEval, LinearMap.comp_apply]
  rw [evalBipair_sub, LinearMap.sub_apply, map_sub]

private theorem awPostEval_single_diag (X Y : SimplicialGComplex k) {r s p q : ℕ}
    (hp : p = r) (hq : q = s) (x : (X.obj r).V) (y : (Y.obj s).V) :
    awPostEval X Y p q (Finsupp.single (SimplexHom.cast hp, SimplexHom.cast hq) 1)
        (sgnPow (X.obj r) s x ⊗ₜ[k] y) =
      totIncl X r x ⊗ₜ[k] totIncl Y s y := by
  subst hp; subst hq
  simp only [awPostEval, LinearMap.comp_apply]
  rw [SimplexHom.cast_refl, SimplexHom.cast_refl, evalBipair_single, LinearMap.smul_apply,
    Int.cast_one, one_smul, X.map_id, Y.map_id,
    show ((GComplex.Hom.id (X.obj p)).tensorMap (GComplex.Hom.id (Y.obj q))).f
        (sgnPow (X.obj p) q x ⊗ₜ[k] y) = sgnPow (X.obj p) q x ⊗ₜ[k] y from
      TensorProduct.map_tmul _ _ _ _,
    awPostMap_tmul,
    show sgnPow (X.obj p) q (sgnPow (X.obj p) q x) = x from
      LinearMap.congr_fun (sgnPow_comp_sgnPow (X.obj p) q) x]

private theorem awPostEval_mem_degen (X Y : SimplicialGComplex k) {r s p q : ℕ}
    (u : UnivBipair p q r s)
    (hu : ∀ pair ∈ u.support, SimplexHom.IsDegenerate pair.1 ∨ SimplexHom.IsDegenerate pair.2)
    (x : (X.obj r).V) (y : (Y.obj s).V) :
    awPostEval X Y p q u (x ⊗ₜ[k] y) ∈ tensorDegenSubmodule X Y := by
  simp only [awPostEval, LinearMap.comp_apply]
  rw [evalBipair_f, Finsupp.sum, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun pair hpair => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [show ((X.map pair.1).tensorMap (Y.map pair.2)).f (x ⊗ₜ[k] y) =
      (X.map pair.1).f x ⊗ₜ[k] (Y.map pair.2).f y from TensorProduct.map_tmul _ _ _ _,
    awPostMap_tmul]
  rcases hu pair hpair with h1 | h2
  · exact tmul_mem_tensorDegen_left X Y
      (Submodule.mem_iSup_of_mem p (Submodule.mem_map_of_mem
        (sgnPow_mem_degenSubmodule X p q (map_mem_degenSubmodule X pair.1 h1 _)))) _
  · exact tmul_mem_tensorDegen_right X Y _
      (Submodule.mem_iSup_of_mem q (Submodule.mem_map_of_mem
        (map_mem_degenSubmodule Y pair.2 h2 _)))

private theorem awHom_totIncl (X Y : SimplicialGComplex k) (n : ℕ)
    (w : ((diagProd X Y).obj n).V) :
    (awHom X Y).f (totIncl (diagProd X Y) n w) =
      ∑ p : Fin (n + 1),
        awPostMap X Y p.val (n - p.val)
          (((X.map (SimplexHom.front p.val (n - p.val) n (by omega))).tensorMap
            (Y.map (SimplexHom.back p.val (n - p.val) n (by omega)))).f w) := by
  refine TensorProduct.inductionOn w (fun a b => ?_) (fun w₁ w₂ h₁ h₂ => by
    simp only [map_add, Finset.sum_add_distrib, h₁, h₂])
  rw [show (awHom X Y).f (totIncl (diagProd X Y) n (a ⊗ₜ[k] b)) =
      (awInternal X Y).f
        (GComplex.sumIncl (fun m => shiftN ((diagProd X Y).obj m) m) n (a ⊗ₜ[k] b)) from rfl,
    awInternal_incl]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show ((X.map (SimplexHom.front p.val (n - p.val) n (by omega))).tensorMap
      (Y.map (SimplexHom.back p.val (n - p.val) n (by omega)))).f (a ⊗ₜ[k] b) =
      (X.map (SimplexHom.front p.val (n - p.val) n (by omega))).f a ⊗ₜ[k]
        (Y.map (SimplexHom.back p.val (n - p.val) n (by omega))).f b from
    TensorProduct.map_tmul _ _ _ _, awPostMap_tmul]
  rfl

private theorem awHom_evalBipair (X Y : SimplicialGComplex k) {n r s : ℕ}
    (u : UnivBipair n n r s) (z : ((X.obj r).tensor (Y.obj s)).V) :
    (awHom X Y).f (totIncl (diagProd X Y) n ((evalBipair X Y u).f z)) =
      ∑ p : Fin (n + 1),
        awPostEval X Y p.val (n - p.val) (Univ.awPost p.val (n - p.val) n (by omega) u) z := by
  rw [awHom_totIncl]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [awPostEval, LinearMap.comp_apply, evalBipair_awPost]

private theorem awHom_comp_ezHom_incl_mem_degen (X Y : SimplicialGComplex k) (r s : ℕ)
    (x : (X.obj r).V) (y : (Y.obj s).V) :
    let u₀ : (X.tot.tensor Y.tot).V := totIncl X r x ⊗ₜ[k] totIncl Y s y
    (awHom X Y).f ((ezHom X Y).f u₀) - u₀ ∈ tensorDegenSubmodule X Y := by
  intro u₀
  let n := r + s
  have hrs : r + s = n := rfl
  have hez : (ezHom X Y).f u₀ =
      totIncl (diagProd X Y) n
        ((evalBipair X Y (Univ.univEZAt n r s hrs)).f (sgnPow (X.obj r) s x ⊗ₜ[k] y)) :=
    ezInternal_incl_at X Y r s n hrs x y
  rw [hez, awHom_evalBipair]
  let rFin : Fin (n + 1) := ⟨r, by omega⟩
  have hidSum : u₀ =
      ∑ p : Fin (n + 1),
        if hp : p.val = r then
          awPostEval X Y p.val (n - p.val)
            (Finsupp.single (SimplexHom.cast hp, SimplexHom.cast (by omega : n - p.val = s)) 1)
            (sgnPow (X.obj r) s x ⊗ₜ[k] y)
        else 0 := by
    rw [Finset.sum_eq_single rFin]
    · simp only [rFin, ↓reduceDIte]
      exact (awPostEval_single_diag X Y rfl (by omega) x y).symm
    · intro p _ hne
      have hval : p.val ≠ r := fun h => hne (Fin.ext h)
      simp [hval]
    · intro h; exact absurd (Finset.mem_univ rFin) h
  rw [hidSum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : p.val = r
  · simp only [hp, ↓reduceDIte]
    rw [awPostEval_sub]
    refine awPostEval_mem_degen X Y _ (fun pair hpair => ?_) _ _
    have hmem := Univ.univAW_comp_univEZAt p.val (n - p.val) n r s (by omega) hrs pair
    simp only [hp, ↓reduceDIte] at hmem
    exact hmem hpair
  · simp only [hp, ↓reduceDIte, sub_zero]
    refine awPostEval_mem_degen X Y _ (fun pair hpair => ?_) _ _
    have hmem := Univ.univAW_comp_univEZAt p.val (n - p.val) n r s (by omega) hrs pair
    simp only [hp, ↓reduceDIte, sub_zero] at hmem
    exact hmem hpair

/-- `awHom ∘ ezHom - id` lands in `tensorDegenSubmodule X Y`. -/
theorem awHom_comp_ezHom_sub_id_mem_degen (X Y : SimplicialGComplex k)
    (z : (X.tot.tensor Y.tot).V) :
    (awHom X Y).f ((ezHom X Y).f z) - z ∈ tensorDegenSubmodule X Y := by
  let D : (X.tot.tensor Y.tot).V →ₗ[k] (X.tot.tensor Y.tot).V :=
    (awHom X Y).f ∘ₗ (ezHom X Y).f - LinearMap.id
  suffices h : ∀ (u : X.tot.V) (v : Y.tot.V), D (u ⊗ₜ[k] v) ∈ tensorDegenSubmodule X Y by
    exact TensorProduct.inductionOn z h (fun a b ha hb => by
      change D (a + b) ∈ tensorDegenSubmodule X Y
      rw [map_add]; exact add_mem ha hb)
  intro u v
  have hv : ∀ r (x : (X.obj r).V),
      D (totIncl X r x ⊗ₜ[k] v) ∈ tensorDegenSubmodule X Y := by
    intro r x
    let f : Y.tot.V →ₗ[k] (X.tot.tensor Y.tot).V :=
      D ∘ₗ TensorProduct.mk k X.tot.V Y.tot.V (totIncl X r x)
    suffices hf : v ∈ (tensorDegenSubmodule X Y).comap f from hf
    exact sum_mem_of_incl (fun j => shiftN (Y.obj j) j)
      (fun s y => awHom_comp_ezHom_incl_mem_degen X Y r s x y) v
  let g : X.tot.V →ₗ[k] (X.tot.tensor Y.tot).V :=
    D ∘ₗ (TensorProduct.mk k X.tot.V Y.tot.V).flip v
  exact sum_mem_of_incl (fun i => shiftN (X.obj i) i)
    (S := (tensorDegenSubmodule X Y).comap g) (fun r x => hv r x) u

end SimplicialGComplex

end TotalAndEZ

end ExoticS4.Strict.Simplicial
