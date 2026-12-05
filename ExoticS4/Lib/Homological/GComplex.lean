/-
Bigraded complexes over a commutative ring, in the conventions of
"Exotic four-spheres detected by Khovanov homology" (paper X, l.211-217) and
"Gluing, sweep operators and skein width in dimension four" (paper F, l.205-217).
-/
module

public import Mathlib

/-!
# Bigraded complexes

A `GComplex k` is a `k`-module `V` with a bigrading `deg h q` (`h` homological, written
cohomologically; `q` quantum), a differential of bidegree `(1, 0)` and the parity operator
`sgn = (-1)^h` that governs Koszul signs ("Signs always use the original `h`", F l.212-213).
The diagonal grading is `δ = h + q` (X l.215).

We use one total module with a family of submodules rather than a family of types, so that
tensor products, direct sums and bar constructions are plain `TensorProduct`s and `DirectSum`s.

Skeleton status: all data are real definitions. `Prop` fields of the constructions
(`shift`, `tensor`, `sum`, `cone`) are proof obligations, tracked in `PLAN.md` as node `H.1`.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct DirectSum

/-- A bigraded complex of `k`-modules: bidegree `(h, q)`, differential of bidegree `(1, 0)`,
parity operator `sgn = (-1)^h`. (X l.211-217; F l.205-213.) -/
structure GComplex (k : Type) [CommRing k] where
  /-- The total module. -/
  V : Type
  [acg : AddCommGroup V]
  [mod : Module k V]
  /-- The homogeneous part of bidegree `(h, q)`. -/
  deg : ℤ → ℤ → Submodule k V
  /-- The differential, of bidegree `(1, 0)`. -/
  d : V →ₗ[k] V
  /-- The parity operator `(-1)^h`. -/
  sgn : V →ₗ[k] V
  isInternal : DirectSum.IsInternal (fun p : ℤ × ℤ => deg p.1 p.2)
  d_sq : d ∘ₗ d = 0
  d_deg : ∀ h q x, x ∈ deg h q → d x ∈ deg (h + 1) q
  sgn_deg : ∀ h q x, x ∈ deg h q → sgn x = (Int.negOnePow h : ℤ) • x

attribute [instance] GComplex.acg GComplex.mod

namespace GComplex

variable {k : Type} [CommRing k]

/-- Cocycles. -/
def cocycles (A : GComplex k) : Submodule k A.V := LinearMap.ker A.d

/-- Coboundaries. -/
def coboundaries (A : GComplex k) : Submodule k A.V := LinearMap.range A.d

/-- Total cohomology, as a `k`-module. -/
abbrev H (A : GComplex k) : Type :=
  A.cocycles ⧸ (A.coboundaries.comap A.cocycles.subtype)

/-- The cohomology class of a cocycle. -/
def cls (A : GComplex k) (x : A.V) (hx : A.d x = 0) : A.H :=
  Submodule.Quotient.mk ⟨x, hx⟩

/-- The part `H^{h,q}` of cohomology. -/
def Hdeg (A : GComplex k) (h q : ℤ) : Submodule k A.H :=
  ((A.deg h q).comap A.cocycles.subtype).map (Submodule.mkQ _)

/-- The diagonal part `H_δ^n = ⨁_{h+q=n} H^{h,q}` (X l.215-216). -/
def Hδ (A : GComplex k) (n : ℤ) : Submodule k A.H := ⨆ h : ℤ, A.Hdeg h (n - h)

/-- `H_δ^{<n}(A) = 0`: the cohomology is supported in `δ ≥ n`. -/
def CohGE (A : GComplex k) (n : ℤ) : Prop := ∀ m : ℤ, m < n → A.Hδ m = ⊥

/-- `H^{h,*}(A) = 0` for `h > n`: the cohomology is supported in homological degrees `≤ n`. -/
def CohHLE (A : GComplex k) (n : ℤ) : Prop := ∀ h q : ℤ, n < h → A.Hdeg h q = ⊥

/-- A chain map of bidegree `(0, 0)`. -/
structure Hom (A B : GComplex k) where
  /-- The underlying linear map. -/
  f : A.V →ₗ[k] B.V
  comm : f ∘ₗ A.d = B.d ∘ₗ f
  deg_le : ∀ h q, A.deg h q ≤ (B.deg h q).comap f

namespace Hom

variable {A B C : GComplex k}

/-- The identity chain map. -/
def id (A : GComplex k) : Hom A A where
  f := LinearMap.id
  comm := rfl
  deg_le _ _ := le_rfl

/-- Composition of chain maps. -/
def comp (g : Hom B C) (f : Hom A B) : Hom A C where
  f := g.f ∘ₗ f.f
  comm := by
    rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc]
  deg_le h q x hx := g.deg_le h q (f.deg_le h q hx)

/-- The induced map on total cohomology. -/
def mapH (φ : Hom A B) : A.H →ₗ[k] B.H :=
  Submodule.mapQ _ _
    (φ.f.restrict (p := A.cocycles) (q := B.cocycles) (fun x hx => by
      have h := LinearMap.congr_fun φ.comm x
      simp only [LinearMap.comp_apply] at h
      simp only [cocycles, LinearMap.mem_ker] at hx ⊢
      rw [← h, hx, map_zero]))
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨φ.f y, ?_⟩
      have h := LinearMap.congr_fun φ.comm y
      simp only [LinearMap.comp_apply] at h
      simp only [Submodule.coe_subtype] at hy
      simp [← h, hy])

/-- A quasi-isomorphism: a bijection on total cohomology. Since `mapH` respects bidegrees
this is a bijection on each `H^{h,q}`. -/
def QuasiIso (φ : Hom A B) : Prop := Function.Bijective φ.mapH

end Hom

/-- Two complexes are quasi-isomorphic through a zigzag of length at most two. -/
def QuasiIsomorphic (A B : GComplex k) : Prop :=
  ∃ (Z : GComplex k) (f : Hom Z A) (g : Hom Z B), f.QuasiIso ∧ g.QuasiIso

/-! ### Internal gradings: a criterion and the homogeneous projections -/

/-- A criterion for a family of submodules to be an internal direct sum: the family spans, and
there is a jointly faithful family of linear maps `π j`, each of which kills every member of
the family other than `N (g j)`. -/
theorem isInternal_of_proj {V : Type} [AddCommGroup V] [Module k V] {ι J : Type}
    [DecidableEq ι] (N : ι → Submodule k V) (W : J → Type) [∀ j, AddCommGroup (W j)]
    [∀ j, Module k (W j)] (g : J → ι) (π : ∀ j, V →ₗ[k] W j) (htop : ⨆ i, N i = ⊤)
    (hker : ∀ i j, g j ≠ i → N i ≤ LinearMap.ker (π j))
    (hfaith : ∀ x, (∀ j, π j x = 0) → x = 0) : DirectSum.IsInternal N := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, htop⟩
  rw [Submodule.disjoint_def]
  intro x hx hx'
  apply hfaith
  intro j
  by_cases h : g j = i
  · have hle : (⨆ i', ⨆ (_ : i' ≠ i), N i') ≤ LinearMap.ker (π j) :=
      iSup₂_le fun i' hi' => hker i' j (by rw [h]; exact hi'.symm)
    exact hle hx'
  · exact hker i j h hx

/-- The homogeneous parts span. -/
theorem iSup_deg (A : GComplex k) : ⨆ p : ℤ × ℤ, A.deg p.1 p.2 = ⊤ :=
  A.isInternal.submodule_iSup_eq_top

/-- The decomposition of the total module into its homogeneous parts. -/
noncomputable def decomp (A : GComplex k) : (⨁ p : ℤ × ℤ, A.deg p.1 p.2) ≃ₗ[k] A.V :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _) A.isInternal

theorem decomp_symm_of_mem (A : GComplex k) (p : ℤ × ℤ) {x : A.V} (hx : x ∈ A.deg p.1 p.2) :
    A.decomp.symm x = DirectSum.lof k (ℤ × ℤ) (fun p => A.deg p.1 p.2) p ⟨x, hx⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  exact (DirectSum.coeLinearMap_of _ p ⟨x, hx⟩).symm

/-- The projection to the homogeneous part of bidegree `p`, as an endomorphism. -/
noncomputable def proj (A : GComplex k) (p : ℤ × ℤ) : A.V →ₗ[k] A.V :=
  (A.deg p.1 p.2).subtype ∘ₗ DirectSum.component k (ℤ × ℤ) (fun p => A.deg p.1 p.2) p ∘ₗ
    A.decomp.symm.toLinearMap

theorem proj_mem (A : GComplex k) (p : ℤ × ℤ) (x : A.V) : A.proj p x ∈ A.deg p.1 p.2 :=
  Subtype.property _

theorem proj_of_mem (A : GComplex k) (p : ℤ × ℤ) {x : A.V} (hx : x ∈ A.deg p.1 p.2) :
    A.proj p x = x := by
  simp [proj, A.decomp_symm_of_mem p hx]

theorem proj_of_mem_ne (A : GComplex k) {p r : ℤ × ℤ} (hne : r ≠ p) {x : A.V}
    (hx : x ∈ A.deg r.1 r.2) : A.proj p x = 0 := by
  simp [proj, A.decomp_symm_of_mem r hx, DirectSum.component.of, hne]

theorem eq_zero_of_proj (A : GComplex k) (x : A.V) (h : ∀ p, A.proj p x = 0) : x = 0 := by
  have h0 : A.decomp.symm x = 0 := by
    refine DFinsupp.ext fun p => ?_
    have := h p
    simp only [proj, LinearMap.comp_apply, Submodule.subtype_apply,
      ZeroMemClass.coe_eq_zero, LinearEquiv.coe_toLinearMap] at this
    exact this
  simpa using congrArg A.decomp h0

/-- Linear maps that agree on homogeneous elements are equal. -/
theorem hom_ext (A : GComplex k) {W : Type} [AddCommGroup W] [Module k W] {f g : A.V →ₗ[k] W}
    (h : ∀ h q x, x ∈ A.deg h q → f x = g x) : f = g := by
  have hle : (⊤ : Submodule k A.V) ≤ LinearMap.eqLocus f g := by
    rw [← A.iSup_deg]
    exact iSup_le fun p x hx => h p.1 p.2 x hx
  exact LinearMap.ext fun x => hle Submodule.mem_top

/-- A submodule containing all homogeneous parts is everything. -/
theorem mem_of_deg_le (A : GComplex k) (S : Submodule k A.V) (h : ∀ h q, A.deg h q ≤ S)
    (x : A.V) : x ∈ S := by
  have hle : (⊤ : Submodule k A.V) ≤ S := by
    rw [← A.iSup_deg]
    exact iSup_le fun p => h p.1 p.2
  exact hle Submodule.mem_top

@[simp] theorem d_d (A : GComplex k) (x : A.V) : A.d (A.d x) = 0 :=
  LinearMap.congr_fun A.d_sq x

theorem negOnePow_smul_smul {V : Type} [AddCommGroup V] (h : ℤ) (x : V) :
    ((Int.negOnePow h : ℤˣ) : ℤ) • ((Int.negOnePow h : ℤˣ) : ℤ) • x = x := by
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

theorem sgn_comp_sgn (A : GComplex k) : A.sgn ∘ₗ A.sgn = LinearMap.id := by
  refine A.hom_ext fun h q x hx => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [A.sgn_deg h q x hx, map_zsmul, A.sgn_deg h q x hx, negOnePow_smul_smul]

@[simp] theorem sgn_sgn (A : GComplex k) (x : A.V) : A.sgn (A.sgn x) = x :=
  LinearMap.congr_fun A.sgn_comp_sgn x

theorem sgn_comp_d (A : GComplex k) : A.sgn ∘ₗ A.d = -(A.d ∘ₗ A.sgn) := by
  refine A.hom_ext fun h q x hx => ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply]
  rw [A.sgn_deg h q x hx, A.sgn_deg (h + 1) q _ (A.d_deg h q x hx), map_zsmul,
    Int.negOnePow_succ, Units.val_neg, neg_smul]

/-- The parity operator anticommutes with the differential. -/
theorem sgn_d (A : GComplex k) (x : A.V) : A.sgn (A.d x) = -A.d (A.sgn x) :=
  LinearMap.congr_fun A.sgn_comp_d x

theorem d_sgn (A : GComplex k) (x : A.V) : A.d (A.sgn x) = -A.sgn (A.d x) := by
  rw [A.sgn_d, neg_neg]

theorem Hom.comm_apply {A B : GComplex k} (φ : Hom A B) (x : A.V) :
    φ.f (A.d x) = B.d (φ.f x) :=
  LinearMap.congr_fun φ.comm x

theorem Hom.comp_sgn {A B : GComplex k} (φ : Hom A B) : φ.f ∘ₗ A.sgn = B.sgn ∘ₗ φ.f := by
  refine A.hom_ext fun h q x hx => ?_
  simp only [LinearMap.comp_apply]
  rw [A.sgn_deg h q x hx, map_zsmul, B.sgn_deg h q _ (φ.deg_le h q hx)]

/-- Chain maps commute with the parity operators. -/
theorem Hom.sgn_apply {A B : GComplex k} (φ : Hom A B) (x : A.V) :
    φ.f (A.sgn x) = B.sgn (φ.f x) :=
  LinearMap.congr_fun φ.comp_sgn x

/-- Reindexing the homogeneous parts along a bijection of bidegrees. -/
theorem isInternal_reindex (A : GComplex k) (e : ℤ × ℤ ≃ ℤ × ℤ) :
    DirectSum.IsInternal (fun p : ℤ × ℤ => A.deg (e p).1 (e p).2) := by
  have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 A.isInternal
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  exact ⟨h.1.comp e.injective, by rw [← h.2]; exact e.iSup_comp (g := fun p => A.deg p.1 p.2)⟩

theorem sgn_mem (A : GComplex k) {h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q) :
    A.sgn x ∈ A.deg h q := by
  rw [A.sgn_deg h q x hx]
  exact zsmul_mem hx _

/-- The parity operator as a scalar of `k` on a homogeneous element. -/
theorem sgn_eq_smul (A : GComplex k) {h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q) :
    A.sgn x = (((Int.negOnePow h : ℤˣ) : ℤ) : k) • x := by
  rw [A.sgn_deg h q x hx, Int.cast_smul_eq_zsmul]

theorem negOnePow_pred_val (h : ℤ) :
    ((Int.negOnePow (h - 1) : ℤˣ) : ℤ) = -((Int.negOnePow h : ℤˣ) : ℤ) := by
  have : Int.negOnePow h = -Int.negOnePow (h - 1) := by
    rw [← Int.negOnePow_succ]; congr 1; ring
  rw [this, Units.val_neg, neg_neg]

/-- The shift `A[1]`, with `A[1]^{h,q} = A^{h+1,q}`, differential `-d` and parity `-sgn`. -/
def shift (A : GComplex k) : GComplex k where
  V := A.V
  deg h q := A.deg (h + 1) q
  d := -A.d
  sgn := -A.sgn
  isInternal := A.isInternal_reindex
    ⟨fun p => (p.1 + 1, p.2), fun p => (p.1 - 1, p.2), fun p => by simp, fun p => by simp⟩
  d_sq := by ext x; simp
  d_deg := fun h q x hx => neg_mem (A.d_deg _ _ x hx)
  sgn_deg := fun h q x hx => by
    rw [LinearMap.neg_apply, A.sgn_deg _ _ x hx, Int.negOnePow_succ, Units.val_neg, neg_smul,
      neg_neg]

/-- The inverse shift `A[-1]`. -/
def unshift (A : GComplex k) : GComplex k where
  V := A.V
  deg h q := A.deg (h - 1) q
  d := -A.d
  sgn := -A.sgn
  isInternal := A.isInternal_reindex
    ⟨fun p => (p.1 - 1, p.2), fun p => (p.1 + 1, p.2), fun p => by simp, fun p => by simp⟩
  d_sq := by ext x; simp
  d_deg := fun h q x hx => by
    have := A.d_deg _ _ x hx
    rw [show h - 1 + 1 = h + 1 - 1 by ring] at this
    exact neg_mem this
  sgn_deg := fun h q x hx => by
    rw [LinearMap.neg_apply, A.sgn_deg _ _ x hx, negOnePow_pred_val, neg_smul, neg_neg]

/-- The quantum shift `A{j}`, with `A{j}^{h,q} = A^{h,q-j}` (F l.243). -/
def qshift (A : GComplex k) (j : ℤ) : GComplex k where
  V := A.V
  deg h q := A.deg h (q - j)
  d := A.d
  sgn := A.sgn
  isInternal := A.isInternal_reindex
    ⟨fun p => (p.1, p.2 - j), fun p => (p.1, p.2 + j), fun p => by simp, fun p => by simp⟩
  d_sq := A.d_sq
  d_deg := fun h q x hx => A.d_deg h (q - j) x hx
  sgn_deg := fun h q x hx => A.sgn_deg h (q - j) x hx

/-! ### Tensor products -/

/-- The homogeneous part of bidegree `(h, q)` of a tensor product. -/
def tensorDeg (A B : GComplex k) (h q : ℤ) : Submodule k (A.V ⊗[k] B.V) :=
  ⨆ (a : ℤ) (b : ℤ),
    Submodule.map₂ (TensorProduct.mk k A.V B.V) (A.deg a b) (B.deg (h - a) (q - b))

theorem tmul_mem_tensorDeg (A B : GComplex k) {a b c e h q : ℤ} {x : A.V} {y : B.V}
    (hx : x ∈ A.deg a b) (hy : y ∈ B.deg c e) (hh : a + c = h) (hq : b + e = q) :
    x ⊗ₜ[k] y ∈ tensorDeg A B h q := by
  obtain rfl : c = h - a := by omega
  obtain rfl : e = q - b := by omega
  exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem b
    (Submodule.apply_mem_map₂ (TensorProduct.mk k A.V B.V) hx hy))

/-- To show that a tensor degree lies in a submodule it suffices to check pure tensors of
homogeneous elements. -/
theorem tensorDeg_le (A B : GComplex k) {h q : ℤ} {S : Submodule k (A.V ⊗[k] B.V)}
    (hS : ∀ a b (x : A.V) (y : B.V), x ∈ A.deg a b → y ∈ B.deg (h - a) (q - b) →
      x ⊗ₜ[k] y ∈ S) : tensorDeg A B h q ≤ S :=
  iSup₂_le fun a b => Submodule.map₂_le.2 fun x hx y hy => hS a b x y hx hy

theorem iSup_tensorDeg (A B : GComplex k) : ⨆ p : ℤ × ℤ, tensorDeg A B p.1 p.2 = ⊤ := by
  rw [eq_top_iff, ← TensorProduct.map₂_mk_top_top_eq_top, ← A.iSup_deg, ← B.iSup_deg,
    Submodule.map₂_iSup_left]
  refine iSup_le fun p => ?_
  rw [Submodule.map₂_iSup_right]
  refine iSup_le fun r => Submodule.map₂_le.2 fun x hx y hy => ?_
  exact Submodule.mem_iSup_of_mem (p.1 + r.1, p.2 + r.2)
    (tmul_mem_tensorDeg A B hx hy rfl rfl)

/-- The component of a tensor in `A^p ⊗ B^r`. -/
noncomputable def tensorComponent (A B : GComplex k) (j : (ℤ × ℤ) × (ℤ × ℤ)) :
    A.V ⊗[k] B.V →ₗ[k] (A.deg j.1.1 j.1.2) ⊗[k] (B.deg j.2.1 j.2.2) :=
  DirectSum.component k ((ℤ × ℤ) × (ℤ × ℤ))
      (fun j => (A.deg j.1.1 j.1.2) ⊗[k] (B.deg j.2.1 j.2.2)) j ∘ₗ
    (TensorProduct.directSum k k (fun p : ℤ × ℤ => A.deg p.1 p.2)
      (fun p : ℤ × ℤ => B.deg p.1 p.2)).toLinearMap ∘ₗ
    (TensorProduct.congr A.decomp.symm B.decomp.symm).toLinearMap

theorem tensorComponent_tmul_of_ne (A B : GComplex k) (j : (ℤ × ℤ) × (ℤ × ℤ)) {p r : ℤ × ℤ}
    {x : A.V} {y : B.V} (hx : x ∈ A.deg p.1 p.2) (hy : y ∈ B.deg r.1 r.2) (hne : (p, r) ≠ j) :
    tensorComponent A B j (x ⊗ₜ[k] y) = 0 := by
  simp only [tensorComponent, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.congr_tmul, A.decomp_symm_of_mem p hx, B.decomp_symm_of_mem r hy,
    TensorProduct.directSum_lof_tmul_lof]
  simp [DirectSum.component.of, hne]

theorem tensor_isInternal (A B : GComplex k) :
    DirectSum.IsInternal (fun p : ℤ × ℤ => tensorDeg A B p.1 p.2) := by
  refine isInternal_of_proj (fun p : ℤ × ℤ => tensorDeg A B p.1 p.2)
    (fun j : (ℤ × ℤ) × (ℤ × ℤ) => (A.deg j.1.1 j.1.2) ⊗[k] (B.deg j.2.1 j.2.2))
    (fun j => (j.1.1 + j.2.1, j.1.2 + j.2.2)) (tensorComponent A B) (iSup_tensorDeg A B) ?_ ?_
  · intro i j hne
    refine tensorDeg_le A B fun a b x y hx hy => ?_
    refine tensorComponent_tmul_of_ne A B j (p := (a, b)) (r := (i.1 - a, i.2 - b)) hx hy ?_
    rintro rfl
    exact hne (by ext <;> simp)
  · intro x hx
    have h0 : (TensorProduct.directSum k k (fun p : ℤ × ℤ => A.deg p.1 p.2)
        (fun p : ℤ × ℤ => B.deg p.1 p.2))
          (TensorProduct.congr A.decomp.symm B.decomp.symm x) = 0 :=
      DirectSum.ext_component k fun j => (hx j).trans (map_zero _).symm
    exact (LinearEquiv.map_eq_zero_iff _).1 ((LinearEquiv.map_eq_zero_iff _).1 h0)

theorem tensor_d_sq (A B : GComplex k) :
    (TensorProduct.map A.d LinearMap.id + TensorProduct.map A.sgn B.d) ∘ₗ
      (TensorProduct.map A.d (LinearMap.id : B.V →ₗ[k] B.V) + TensorProduct.map A.sgn B.d) =
        0 := by
  refine TensorProduct.ext' fun x y => ?_
  simp [A.sgn_d, TensorProduct.neg_tmul]

/-- The tensor product over `k`, with differential `d ⊗ 1 + sgn ⊗ d` (Koszul sign rule in the
homological degree). -/
def tensor (A B : GComplex k) : GComplex k where
  V := A.V ⊗[k] B.V
  deg h q := ⨆ (a : ℤ) (b : ℤ),
    Submodule.map₂ (TensorProduct.mk k A.V B.V) (A.deg a b) (B.deg (h - a) (q - b))
  d := TensorProduct.map A.d LinearMap.id + TensorProduct.map A.sgn B.d
  sgn := TensorProduct.map A.sgn B.sgn
  isInternal := tensor_isInternal A B
  d_sq := tensor_d_sq A B
  d_deg := fun h q x hx => by
    refine (tensorDeg_le A B (h := h) (q := q)
      (S := (tensorDeg A B (h + 1) q).comap
        (TensorProduct.map A.d LinearMap.id + TensorProduct.map A.sgn B.d)) ?_) hx
    intro a b x y hx hy
    simp only [Submodule.mem_comap, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply]
    exact add_mem
      (tmul_mem_tensorDeg A B (A.d_deg a b x hx) hy (by ring) (by ring))
      (tmul_mem_tensorDeg A B (A.sgn_mem hx) (B.d_deg _ _ y hy) (by ring) (by ring))
  sgn_deg := fun h q x hx => by
    refine (tensorDeg_le A B (h := h) (q := q)
      (S := LinearMap.eqLocus (TensorProduct.map A.sgn B.sgn)
        ((((Int.negOnePow h : ℤˣ) : ℤ) : k) • LinearMap.id)) ?_) hx |>.trans ?_
    · intro a b x y hx hy
      simp only [LinearMap.mem_eqLocus, TensorProduct.map_tmul, LinearMap.smul_apply,
        LinearMap.id_apply]
      rw [A.sgn_eq_smul hx, B.sgn_eq_smul hy, TensorProduct.smul_tmul_smul, ← Int.cast_mul,
        ← Units.val_mul, ← Int.negOnePow_add]
      congr 5
      ring
    · exact Int.cast_smul_eq_zsmul k _ x

@[simp] theorem tensor_deg (A B : GComplex k) (h q : ℤ) :
    (A.tensor B).deg h q = tensorDeg A B h q := rfl

theorem tensor_d_tmul (A B : GComplex k) (x : A.V) (y : B.V) :
    (A.tensor B).d (x ⊗ₜ[k] y) = (A.d x ⊗ₜ[k] y + A.sgn x ⊗ₜ[k] B.d y : A.V ⊗[k] B.V) := rfl

theorem tensor_sgn_tmul (A B : GComplex k) (x : A.V) (y : B.V) :
    (A.tensor B).sgn (x ⊗ₜ[k] y) = (A.sgn x ⊗ₜ[k] B.sgn y : A.V ⊗[k] B.V) := rfl

/-! ### Direct sums -/

section Sum

variable {ι : Type} [DecidableEq ι] (A : ι → GComplex k)

/-- The homogeneous part of bidegree `(h, q)` of a direct sum. -/
noncomputable def sumDeg (h q : ℤ) : Submodule k (⨁ i, (A i).V) :=
  ⨆ i, ((A i).deg h q).map (DirectSum.lof k ι (fun i => (A i).V) i)

theorem lof_mem_sumDeg {h q : ℤ} (i : ι) {x : (A i).V} (hx : x ∈ (A i).deg h q) :
    DirectSum.lof k ι (fun i => (A i).V) i x ∈ sumDeg A h q :=
  Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hx)

theorem sumDeg_le {h q : ℤ} {S : Submodule k (⨁ i, (A i).V)}
    (hS : ∀ i (x : (A i).V), x ∈ (A i).deg h q →
      DirectSum.lof k ι (fun i => (A i).V) i x ∈ S) : sumDeg A h q ≤ S :=
  iSup_le fun i => Submodule.map_le_iff_le_comap.2 fun x hx => hS i x hx

theorem iSup_sumDeg : ⨆ p : ℤ × ℤ, sumDeg A p.1 p.2 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of i y =>
    exact (A i).mem_of_deg_le ((⨆ p : ℤ × ℤ, sumDeg A p.1 p.2).comap
      (DirectSum.lof k ι (fun i => (A i).V) i))
      (fun h q z hz => Submodule.mem_iSup_of_mem (h, q) (lof_mem_sumDeg A i hz)) y
  | add x y hx hy => exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)

theorem sum_isInternal : DirectSum.IsInternal (fun p : ℤ × ℤ => sumDeg A p.1 p.2) := by
  refine isInternal_of_proj (fun p : ℤ × ℤ => sumDeg A p.1 p.2)
    (fun j : ι × (ℤ × ℤ) => (A j.1).V) (fun j => j.2)
    (fun j => (A j.1).proj j.2 ∘ₗ DirectSum.component k ι (fun i => (A i).V) j.1)
    (iSup_sumDeg A) ?_ ?_
  · rintro r ⟨i, p⟩ hne
    refine sumDeg_le A fun j x hx => ?_
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    rcases eq_or_ne j i with rfl | hji
    · rw [DirectSum.component.lof_self]
      exact (A j).proj_of_mem_ne (p := p) (r := r) (fun h => hne h.symm) hx
    · simp [DirectSum.component.of, hji]
  · intro x hx
    refine DirectSum.ext_component k fun i => ?_
    rw [map_zero]
    exact (A i).eq_zero_of_proj _ fun p => hx (i, p)

end Sum

open Classical in
/-- The direct sum of a family of complexes. -/
noncomputable def sum (ι : Type) (A : ι → GComplex k) : GComplex k where
  V := ⨁ i, (A i).V
  deg h q := ⨆ i, ((A i).deg h q).map (DirectSum.lof k ι (fun i => (A i).V) i)
  d := DirectSum.lmap (fun i => (A i).d)
  sgn := DirectSum.lmap (fun i => (A i).sgn)
  isInternal := sum_isInternal A
  d_sq := by
    refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => ?_
    simp [DirectSum.lmap_lof]
  d_deg := fun h q x hx => by
    refine (sumDeg_le A (h := h) (q := q)
      (S := (sumDeg A (h + 1) q).comap (DirectSum.lmap (fun i => (A i).d))) ?_) hx
    intro i y hy
    rw [Submodule.mem_comap, DirectSum.lmap_lof]
    exact lof_mem_sumDeg A i ((A i).d_deg h q y hy)
  sgn_deg := fun h q x hx => by
    refine (sumDeg_le A (h := h) (q := q)
      (S := LinearMap.eqLocus (DirectSum.lmap (fun i => (A i).sgn))
        ((((Int.negOnePow h : ℤˣ) : ℤ) : k) • LinearMap.id)) ?_) hx |>.trans ?_
    · intro i y hy
      simp only [LinearMap.mem_eqLocus, LinearMap.smul_apply, LinearMap.id_apply]
      rw [DirectSum.lmap_lof, (A i).sgn_eq_smul hy, map_smul]
    · exact Int.cast_smul_eq_zsmul k _ x

open Classical in
@[simp] theorem sum_deg (ι : Type) (A : ι → GComplex k) (h q : ℤ) :
    (sum ι A).deg h q = sumDeg A h q := rfl

open Classical in
/-- The inclusion of a summand into a direct sum of complexes. -/
noncomputable def sumIncl {ι : Type} (A : ι → GComplex k) (i : ι) : (A i).V →ₗ[k] (sum ι A).V :=
  DirectSum.lof k ι (fun i => (A i).V) i

theorem sum_ext {ι : Type} {A : ι → GComplex k} {P : Type} [AddCommGroup P] [Module k P]
    {f g : (sum ι A).V →ₗ[k] P} (h : ∀ i x, f (sumIncl A i x) = g (sumIncl A i x)) : f = g := by
  classical
  exact DirectSum.linearMap_ext k (M := fun i => (A i).V) fun i => LinearMap.ext fun x => h i x

theorem sum_d_incl {ι : Type} (A : ι → GComplex k) (i : ι) (x : (A i).V) :
    (sum ι A).d (sumIncl A i x) = sumIncl A i ((A i).d x) := by
  classical
  exact DirectSum.lmap_lof (fun i => (A i).d) i x

theorem sum_sgn_incl {ι : Type} (A : ι → GComplex k) (i : ι) (x : (A i).V) :
    (sum ι A).sgn (sumIncl A i x) = sumIncl A i ((A i).sgn x) := by
  classical
  exact DirectSum.lmap_lof (fun i => (A i).sgn) i x

theorem sumIncl_mem {ι : Type} (A : ι → GComplex k) (i : ι) {h q : ℤ} {x : (A i).V}
    (hx : x ∈ (A i).deg h q) : sumIncl A i x ∈ (sum ι A).deg h q := by
  classical
  exact lof_mem_sumDeg A i hx

/-- To show that a degree of a direct sum lies in a submodule it suffices to check the
homogeneous elements of the summands. -/
theorem sum_deg_le {ι : Type} {A : ι → GComplex k} {h q : ℤ} {S : Submodule k (sum ι A).V}
    (hS : ∀ i (x : (A i).V), x ∈ (A i).deg h q → sumIncl A i x ∈ S) :
    (sum ι A).deg h q ≤ S := by
  classical
  exact sumDeg_le A hS

/-! ### Cones -/

theorem cone_isInternal (A B : GComplex k) :
    DirectSum.IsInternal
      (fun p : ℤ × ℤ => (A.deg (p.1 + 1) p.2).prod (B.deg p.1 p.2)) := by
  refine isInternal_of_proj _ (fun _ : ℤ × ℤ => A.V × B.V) id
    (fun p => LinearMap.prodMap (A.proj (p.1 + 1, p.2)) (B.proj p)) ?_ ?_ ?_
  · rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    have ha : (a, (0 : B.V)) ∈ ⨆ p : ℤ × ℤ, (A.deg (p.1 + 1) p.2).prod (B.deg p.1 p.2) := by
      refine A.mem_of_deg_le ((⨆ p : ℤ × ℤ, (A.deg (p.1 + 1) p.2).prod (B.deg p.1 p.2)).comap
        (LinearMap.inl k A.V B.V)) (fun h q z hz => ?_) a
      refine Submodule.mem_iSup_of_mem (h - 1, q) ?_
      exact ⟨by simpa using hz, zero_mem _⟩
    have hb : ((0 : A.V), b) ∈ ⨆ p : ℤ × ℤ, (A.deg (p.1 + 1) p.2).prod (B.deg p.1 p.2) := by
      refine B.mem_of_deg_le ((⨆ p : ℤ × ℤ, (A.deg (p.1 + 1) p.2).prod (B.deg p.1 p.2)).comap
        (LinearMap.inr k A.V B.V)) (fun h q z hz => ?_) b
      exact Submodule.mem_iSup_of_mem (h, q) ⟨zero_mem _, hz⟩
    simpa using add_mem ha hb
  · rintro i p hne ⟨a, b⟩ ⟨ha, hb⟩
    have h1 : A.proj (p.1 + 1, p.2) a = 0 :=
      A.proj_of_mem_ne (r := (i.1 + 1, i.2)) (fun h => hne (by
        simp only [id]; ext
        · have := congrArg Prod.fst h; simp only at this; omega
        · exact (congrArg Prod.snd h).symm)) ha
    have h2 : B.proj p b = 0 := B.proj_of_mem_ne (r := i) (fun h => hne h.symm) hb
    simp [h1, h2]
  · rintro ⟨a, b⟩ hx
    have ha : a = 0 := A.eq_zero_of_proj a fun p => by
      have := congrArg Prod.fst (hx (p.1 - 1, p.2))
      simpa using this
    have hb : b = 0 := B.eq_zero_of_proj b fun p => by
      have := congrArg Prod.snd (hx p)
      simpa using this
    simp [ha, hb]

/-- The cone (cofibre) of a chain map `φ : A → B`: `A[1] ⊕ B` with differential
`(a, b) ↦ (-d a, φ a + d b)`.

This definition is reducible, so that `(cone φ).V` is seen as `A.V × B.V` by instance search,
`rw` and `simp`. -/
@[reducible] def cone {A B : GComplex k} (φ : Hom A B) : GComplex k where
  V := A.V × B.V
  deg h q := (A.deg (h + 1) q).prod (B.deg h q)
  d := LinearMap.coprod (LinearMap.prod (-A.d) φ.f) (LinearMap.inr k A.V B.V ∘ₗ B.d)
  sgn := LinearMap.prodMap (-A.sgn) B.sgn
  isInternal := cone_isInternal A B
  d_sq := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, b⟩ := x
    simp [φ.comm_apply]
  d_deg := fun h q x hx => by
    obtain ⟨a, b⟩ := x
    obtain ⟨ha, hb⟩ := hx
    have e : (LinearMap.coprod (LinearMap.prod (-A.d) φ.f) (LinearMap.inr k A.V B.V ∘ₗ B.d))
        (a, b) = (-A.d a, φ.f a + B.d b) := by simp
    rw [e]
    exact ⟨neg_mem (A.d_deg _ _ a ha), add_mem (φ.deg_le _ _ ha) (B.d_deg _ _ b hb)⟩
  sgn_deg := fun h q x hx => by
    obtain ⟨a, b⟩ := x
    obtain ⟨ha, hb⟩ := hx
    simp only [LinearMap.prodMap_apply, LinearMap.neg_apply, Prod.smul_mk]
    rw [A.sgn_deg _ _ a ha, B.sgn_deg _ _ b hb, Int.negOnePow_succ, Units.val_neg, neg_smul,
      neg_neg]

theorem cone_d_apply {A B : GComplex k} (φ : Hom A B) (a : A.V) (b : B.V) :
    (cone φ).d ((a, b) : A.V × B.V) = ((-A.d a, φ.f a + B.d b) : A.V × B.V) := by
  change (LinearMap.coprod (LinearMap.prod (-A.d) φ.f) (LinearMap.inr k A.V B.V ∘ₗ B.d)) (a, b) = _
  simp

theorem cone_sgn_apply {A B : GComplex k} (φ : Hom A B) (a : A.V) (b : B.V) :
    (cone φ).sgn ((a, b) : A.V × B.V) = ((-A.sgn a, B.sgn b) : A.V × B.V) := rfl

theorem mem_cone_deg {A B : GComplex k} (φ : Hom A B) {h q : ℤ} {a : A.V} {b : B.V} :
    ((a, b) : A.V × B.V) ∈ (cone φ).deg h q ↔ a ∈ A.deg (h + 1) q ∧ b ∈ B.deg h q :=
  Iff.rfl

/-- The inclusion `B → cone φ`. -/
def coneIncl {A B : GComplex k} (φ : Hom A B) : Hom B (cone φ) where
  f := LinearMap.inr k A.V B.V
  comm := by
    refine LinearMap.ext fun b => ?_
    exact (by simp : LinearMap.inr k A.V B.V (B.d b) =
      (LinearMap.coprod (LinearMap.prod (-A.d) φ.f) (LinearMap.inr k A.V B.V ∘ₗ B.d)) (0, b))
  deg_le := fun h q b hb => ⟨zero_mem _, hb⟩

/-! ### Complexes concentrated in bidegree `(0, 0)` -/

theorem concentrated_isInternal (W : Type) [AddCommGroup W] [Module k W] :
    DirectSum.IsInternal
      (fun p : ℤ × ℤ => (if p.1 = 0 ∧ p.2 = 0 then ⊤ else ⊥ : Submodule k W)) := by
  refine isInternal_of_proj _ (fun _ : Unit => W) (fun _ => (0, 0)) (fun _ => LinearMap.id)
    ?_ ?_ ?_
  · rw [eq_top_iff]
    refine le_trans ?_ (le_iSup _ ((0, 0) : ℤ × ℤ))
    simp
  · intro i _ hne
    have : ¬ (i.1 = 0 ∧ i.2 = 0) := fun h => hne (by ext <;> simp [h.1, h.2])
    simp [this]
  · intro x hx
    exact hx ()

theorem concentrated_sgn_deg (W : Type) [AddCommGroup W] [Module k W] (h q : ℤ) (x : W)
    (hx : x ∈ (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k W)) :
    (LinearMap.id : W →ₗ[k] W) x = ((Int.negOnePow h : ℤˣ) : ℤ) • x := by
  by_cases hq : h = 0 ∧ q = 0
  · simp [hq.1]
  · simp only [hq, ite_false, Submodule.mem_bot] at hx
    simp [hx]

/-- The ground ring as a complex concentrated in bidegree `(0, 0)`. -/
def unit (k : Type) [CommRing k] : GComplex k where
  V := k
  deg h q := if h = 0 ∧ q = 0 then ⊤ else ⊥
  d := 0
  sgn := LinearMap.id
  isInternal := concentrated_isInternal k
  d_sq := by simp
  d_deg := by intro h q x _; simp
  sgn_deg := concentrated_sgn_deg k

/-- A `k`-module placed in bidegree `(0, 0)` with zero differential. -/
def ofModule (W : Type) [AddCommGroup W] [Module k W] : GComplex k where
  V := W
  deg h q := if h = 0 ∧ q = 0 then ⊤ else ⊥
  d := 0
  sgn := LinearMap.id
  isInternal := concentrated_isInternal W
  d_sq := by simp
  d_deg := by intro h q x _; simp
  sgn_deg := concentrated_sgn_deg W

theorem mem_ofModule_deg_zero (W : Type) [AddCommGroup W] [Module k W] (x : W) :
    x ∈ (ofModule (k := k) W).deg 0 0 := by
  change x ∈ (if (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 then ⊤ else ⊥ : Submodule k W)
  simp

theorem eq_zero_of_mem_ofModule_deg (W : Type) [AddCommGroup W] [Module k W] {h q : ℤ}
    (hne : ¬(h = 0 ∧ q = 0)) {x : W} (hx : x ∈ (ofModule (k := k) W).deg h q) : x = 0 := by
  change x ∈ (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k W) at hx
  simpa [hne] using hx

end GComplex

end ExoticS4
