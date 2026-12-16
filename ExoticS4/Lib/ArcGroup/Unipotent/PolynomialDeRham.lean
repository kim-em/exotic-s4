module

public import ExoticS4.Lib.ArcGroup.Unipotent.DeRhamContraction
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.DFinsupp
public import TauCeti.LinearAlgebra.Submodule.Independent

/-!
# Polynomial de Rham acyclicity for the unipotent comparison

The radial vector field counts polynomial coordinates and coordinate differentials.
Cartan's formula contracts each positive radial weight. These are algebraic forms
on affine space, not rational group cochains; the equivariant resolution and its
identification with CE cochains are separate obligations in X Lemma 7.9
(lines 4830–4913).
-/

@[expose] public section

noncomputable section

open scoped DirectSum
open CliffordAlgebra TauCeti.KaehlerDeRham
open TauCeti.ExteriorAlgebra (algebraMap_mem_restrictScalarsIntegerGrading_zero restrictScalarsIntegerGrading restrictScalarsIntegerGrading_of_neg)

namespace ExoticS4.ArcGroup.Unipotent

variable (k σ : Type*) [Field k]

local notation "P" => MvPolynomial σ k
local notation "A" => ExteriorAlgebra P Ω[P⁄k]

/-- The radial vector field, defined without finiteness of the coordinate set. -/
def radialDerivation : Derivation k P P := MvPolynomial.mkDerivation k MvPolynomial.X

/-- Radial Lie derivative on all polynomial forms. -/
def radialLieDeriv : Module.End k A :=
  (radialDerivation k σ).deRhamLieDeriv (fun r ↦ by simp)

/-- The zero piece consists of constants; every positive piece is a radial eigenspace. -/
def radialPiece : ℕ → Submodule k A
  | 0 => LinearMap.range (Algebra.linearMap k A)
  | n + 1 => (radialLieDeriv k σ).eigenspace ((n + 1 : ℕ) : k)

/-- Each radial piece has its stated eigenvalue, including the constant piece. -/
theorem radialPiece_le_eigenspace (n : ℕ) :
    radialPiece k σ n ≤ (radialLieDeriv k σ).eigenspace (n : k) := by
  cases n with
  | zero =>
    rintro _ ⟨c, rfl⟩
    simp [radialLieDeriv,
      IsScalarTower.algebraMap_apply k P A]
  | succ n => exact le_rfl

/-- The exterior derivative commutes with radial degree. -/
theorem radialLieDeriv_extDeriv (x : A) :
    radialLieDeriv k σ (extDeriv k P x) = extDeriv k P (radialLieDeriv k σ x) :=
  ((radialDerivation k σ).extDeriv_deRhamLieDeriv _ x).symm

/-- Positive and constant radial pieces are preserved by the differential. -/
theorem extDeriv_mem_radialPiece {n : ℕ} {x : A} (hx : x ∈ radialPiece k σ n) :
    extDeriv k P x ∈ radialPiece k σ n := by
  cases n with
  | zero =>
    obtain ⟨c, rfl⟩ := hx
    simp
  | succ n =>
    rw [radialPiece, Module.End.mem_eigenspace_iff] at hx ⊢
    simp [radialLieDeriv_extDeriv, hx]

private theorem radial_mul_eigen {m n : ℕ} {x y : A}
    (hx : x ∈ (radialLieDeriv k σ).eigenspace (m : k))
    (hy : y ∈ (radialLieDeriv k σ).eigenspace (n : k)) :
    x * y ∈ (radialLieDeriv k σ).eigenspace ((m + n : ℕ) : k) := by
  simp only [Module.End.mem_eigenspace_iff] at hx hy ⊢
  rw [show radialLieDeriv k σ (x * y) =
    radialLieDeriv k σ x * y + x * radialLieDeriv k σ y from
      Derivation.deRhamLieDeriv_mul _ _ x y, hx, hy]
  simp only [smul_mul_assoc, mul_smul_comm, Nat.cast_add, add_smul]

/-- Radial degrees add under exterior multiplication. -/
theorem mul_mem_radialPiece {m n : ℕ} {x y : A}
    (hx : x ∈ radialPiece k σ m) (hy : y ∈ radialPiece k σ n) :
    x * y ∈ radialPiece k σ (m + n) := by
  cases m with
  | zero =>
    cases n with
    | zero =>
      obtain ⟨c, rfl⟩ := hx
      obtain ⟨d, rfl⟩ := hy
      exact ⟨c * d, map_mul (algebraMap k A) c d⟩
    | succ n =>
      rw [Nat.zero_add]
      simpa only [Nat.zero_add, radialPiece] using
        radial_mul_eigen k σ (m := 0) (n := n + 1)
          (radialPiece_le_eigenspace k σ 0 hx)
          (radialPiece_le_eigenspace k σ (n + 1) hy)
  | succ m =>
    simpa only [Nat.succ_add, radialPiece] using
      radial_mul_eigen k σ (m := m + 1) (n := n)
        (radialPiece_le_eigenspace k σ (m + 1) hx)
        (radialPiece_le_eigenspace k σ n hy)

private theorem radialSpan_mul_le :
    (⨆ n, radialPiece k σ n) * (⨆ n, radialPiece k σ n) ≤ ⨆ n, radialPiece k σ n := by
  simp only [Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  exact fun n m ↦ Submodule.mul_le.mpr fun x hx y hy ↦
    Submodule.mem_iSup_of_mem (m + n) (mul_mem_radialPiece k σ hx hy)

private def radialSubalgebra : Subalgebra k A where
  carrier := (⨆ n, radialPiece k σ n : Submodule k A)
  zero_mem' := (⨆ n, radialPiece k σ n : Submodule k A).zero_mem
  add_mem' := (⨆ n, radialPiece k σ n : Submodule k A).add_mem
  one_mem' := Submodule.mem_iSup_of_mem 0 ⟨1, map_one (algebraMap k A)⟩
  mul_mem' hx hy := Submodule.mul_le.mp (radialSpan_mul_le k σ) _ hx _ hy
  algebraMap_mem' c := Submodule.mem_iSup_of_mem 0 ⟨c, rfl⟩

private theorem extDeriv_mem_radialSpan {x : A} (hx : x ∈ radialSubalgebra k σ) :
    extDeriv k P x ∈ radialSubalgebra k σ := by
  change x ∈ (⨆ n, radialPiece k σ n) at hx
  refine Submodule.iSup_induction (radialPiece k σ)
    (motive := fun x ↦ extDeriv k P x ∈ radialSubalgebra k σ) hx
    (fun n x hx ↦ Submodule.mem_iSup_of_mem n (extDeriv_mem_radialPiece k σ hx))
    (by simp) (fun x y hx hy ↦ by simpa only [map_add] using
      (radialSubalgebra k σ).add_mem hx hy)

private theorem radial_X_mem (i : σ) :
    algebraMap P A (MvPolynomial.X i) ∈ radialSubalgebra k σ := by
  refine Submodule.mem_iSup_of_mem 1 ?_
  simp [radialPiece, radialLieDeriv, radialDerivation]

private theorem radial_polynomial_mem (p : P) :
    algebraMap P A p ∈ radialSubalgebra k σ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa only [IsScalarTower.algebraMap_apply k P A, MvPolynomial.algebraMap_eq] using
      (radialSubalgebra k σ).algebraMap_mem c
  | add p q hp hq =>
    simpa only [map_add] using (radialSubalgebra k σ).add_mem hp hq
  | mul_X p i hp =>
    simpa only [map_mul] using (radialSubalgebra k σ).mul_mem hp (radial_X_mem k σ i)

/-- Every polynomial form is a finite sum of radial eigenforms and a constant. -/
theorem iSup_radialPiece_eq_top : (⨆ n, radialPiece k σ n) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  change x ∈ radialSubalgebra k σ
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap p => exact radial_polynomial_mem k σ p
  | ι_D p =>
    simpa only [extDeriv_algebraMap] using
      extDeriv_mem_radialSpan k σ (radial_polynomial_mem k σ p)
  | mul x y hx hy => exact (radialSubalgebra k σ).mul_mem hx hy
  | add x y hx hy => exact (radialSubalgebra k σ).add_mem hx hy

variable [CharZero k]

/-- Cartan contraction gives a primitive for every closed form of positive radial weight. -/
theorem radial_primitive {n : ℕ} (hn : n ≠ 0) {x : A}
    (hx : x ∈ radialPiece k σ n) (hclosed : extDeriv k P x = 0) :
    extDeriv k P ((n : k)⁻¹ • deRhamContraction (radialDerivation k σ) x) = x := by
  have h := deRham_cartan (radialDerivation k σ) x
  simp only [hclosed, map_zero, add_zero] at h
  rw [_root_.map_smul, h]
  change (n : k)⁻¹ • radialLieDeriv k σ x = x
  rw [Module.End.mem_eigenspace_iff.mp (radialPiece_le_eigenspace k σ n hx)]
  simp [smul_smul, hn]

/-- All closed polynomial forms are sums of a constant and an exact form. -/
theorem polynomial_ker_le_constants_sup_range :
    LinearMap.ker (extDeriv k P) ≤
      LinearMap.range (Algebra.linearMap k A) ⊔ LinearMap.range (extDeriv k P) := by
  have hk := (extDeriv k P).ker_eq_iSup_inf_of_map_le
    (iSup_radialPiece_eq_top k σ)
    ((radialLieDeriv k σ).eigenspaces_iSupIndep.comp (Nat.cast_injective (R := k)))
    (fun n ↦ Submodule.map_le_iff_le_comap.mpr fun x hx ↦
      radialPiece_le_eigenspace k σ n (extDeriv_mem_radialPiece k σ hx))
  rw [hk, iSup_le_iff]
  intro n
  cases n with
  | zero => exact inf_le_right.trans le_sup_left
  | succ n =>
    rintro x ⟨hxker, hxn⟩
    exact Submodule.mem_sup_right ⟨((n + 1 : ℕ) : k)⁻¹ • deRhamContraction (radialDerivation k σ) x,
      radial_primitive k σ (Nat.succ_ne_zero n) hxn hxker⟩

/-- The radial pieces are linearly independent in characteristic zero. -/
theorem radialPiece_iSupIndep : iSupIndep (radialPiece k σ) :=
  ((radialLieDeriv k σ).eigenspaces_iSupIndep.comp (Nat.cast_injective (R := k))).mono
    (radialPiece_le_eigenspace k σ)

/-- The polynomial de Rham algebra decomposes internally into its radial pieces. -/
theorem radialPiece_isInternal : DirectSum.IsInternal (radialPiece k σ) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (radialPiece_iSupIndep k σ) (iSup_radialPiece_eq_top k σ)

/-- Linear equivalence decomposing a polynomial differential form into radial pieces. -/
def radialDecomposeEquiv : A ≃ₗ[k] ⨁ n : ℕ, radialPiece k σ n :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap (radialPiece k σ))
    (radialPiece_isInternal k σ)).symm

theorem radialDecomposeEquiv_of_mem {n : ℕ} {x : A} (hx : x ∈ radialPiece k σ n) :
    radialDecomposeEquiv k σ x =
      DirectSum.lof k ℕ (fun m ↦ ↥(radialPiece k σ m)) n ⟨x, hx⟩ := by
  apply (radialDecomposeEquiv k σ).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (DirectSum.coeLinearMap_of (radialPiece k σ) n ⟨x, hx⟩).symm

omit [CharZero k] in
/-- Radial contraction preserves each positive radial piece. -/
theorem deRhamContraction_mem_radialPiece_succ (n : ℕ) {x : A}
    (hx : x ∈ radialPiece k σ (n + 1)) :
    deRhamContraction (radialDerivation k σ) x ∈ radialPiece k σ (n + 1) := by
  rw [radialPiece, Module.End.mem_eigenspace_iff] at hx ⊢
  have h0 : ∀ y : A, deRhamContraction (0 : Derivation k P P) y = 0 := by
    intro y
    induction y using TauCeti.KaehlerDeRham.inductionOn with
    | algebraMap s => simp
    | ι_D s => simp
    | mul y₁ y₂ ih₁ ih₂ => simp [deRhamContraction_mul, ih₁, ih₂]
    | add y₁ y₂ ih₁ ih₂ => simp [ih₁, ih₂]
  have hc := deRhamLieDeriv_deRhamContraction (radialDerivation k σ) (radialDerivation k σ) x
  rw [lie_self, h0, sub_eq_zero] at hc
  rw [radialLieDeriv, hc, ← radialLieDeriv, hx, _root_.map_smul]

/-- Piece-by-piece definition of the radial contracting homotopy. -/
def radialHomotopyPiece : ∀ n : ℕ, radialPiece k σ n →ₗ[k] A
  | 0 => 0
  | n + 1 =>
    (((n + 1 : ℕ) : k)⁻¹ • deRhamContraction (radialDerivation k σ)).comp
      (radialPiece k σ (n + 1)).subtype

/-- Explicit `k`-linear Poincaré contracting homotopy on the polynomial de Rham algebra,
vanishing on constants and scaling radial contraction by `n⁻¹` on radial weight `n > 0`. -/
def radialHomotopy : A →ₗ[k] A :=
  (DirectSum.toModule k ℕ A (radialHomotopyPiece k σ)).comp
    (radialDecomposeEquiv k σ).toLinearMap

theorem radialHomotopy_of_mem_zero {x : A} (hx : x ∈ radialPiece k σ 0) :
    radialHomotopy k σ x = 0 := by
  rw [radialHomotopy, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    radialDecomposeEquiv_of_mem k σ hx, DirectSum.toModule_lof, radialHomotopyPiece,
    LinearMap.zero_apply]

theorem radialHomotopy_of_mem_succ {n : ℕ} {x : A} (hx : x ∈ radialPiece k σ (n + 1)) :
    radialHomotopy k σ x = ((n + 1 : ℕ) : k)⁻¹ • deRhamContraction (radialDerivation k σ) x := by
  rw [radialHomotopy, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    radialDecomposeEquiv_of_mem k σ hx, DirectSum.toModule_lof, radialHomotopyPiece]
  rfl

/-- Projection onto the constant radial piece `radialPiece k σ 0`. -/
def radialConstantProj : A →ₗ[k] A :=
  (radialPiece k σ 0).subtype.comp
    (((DirectSum.component k ℕ (fun n ↦ ↥(radialPiece k σ n)) 0 :
        (⨁ n : ℕ, radialPiece k σ n) →ₗ[k] radialPiece k σ 0)).comp
      (radialDecomposeEquiv k σ).toLinearMap)

theorem radialConstantProj_of_mem_zero {x : A} (hx : x ∈ radialPiece k σ 0) :
    radialConstantProj k σ x = x := by
  rw [radialConstantProj, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, radialDecomposeEquiv_of_mem k σ hx,
    DirectSum.component.of]
  simp

theorem radialConstantProj_of_mem_succ {n : ℕ} {x : A} (hx : x ∈ radialPiece k σ (n + 1)) :
    radialConstantProj k σ x = 0 := by
  rw [radialConstantProj, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, radialDecomposeEquiv_of_mem k σ hx,
    DirectSum.component.of]
  simp

theorem radialConstantProj_mem_zero (x : A) :
    radialConstantProj k σ x ∈ radialPiece k σ 0 :=
  ((DirectSum.component k ℕ (fun n ↦ ↥(radialPiece k σ n)) 0 :
      (⨁ n : ℕ, radialPiece k σ n) →ₗ[k] radialPiece k σ 0)
    (radialDecomposeEquiv k σ x)).property

omit [CharZero k] in
/-- Form-degree projection preserves every radial piece. -/
private theorem formComponent_mem_radialPiece (p : ℤ) (n : ℕ) {x : A}
    (hx : x ∈ radialPiece k σ n) :
    (DirectSum.decompose (restrictScalarsIntegerGrading k P Ω[P⁄k]) x p : A) ∈ radialPiece k σ n := by
  cases n with
  | zero =>
    obtain ⟨c, rfl⟩ := hx
    rw [Algebra.linearMap_apply]
    have hc0 : algebraMap k A c ∈ restrictScalarsIntegerGrading k P Ω[P⁄k] 0 := by
      rw [IsScalarTower.algebraMap_apply k P A]
      exact algebraMap_mem_restrictScalarsIntegerGrading_zero _
    by_cases hp : p = 0
    · subst hp
      rw [DirectSum.decompose_of_mem_same (restrictScalarsIntegerGrading k P Ω[P⁄k]) hc0]
      exact ⟨c, rfl⟩
    · rw [DirectSum.decompose_of_mem_ne (restrictScalarsIntegerGrading k P Ω[P⁄k]) hc0 (Ne.symm hp)]
      exact (radialPiece k σ 0).zero_mem
  | succ n =>
    rw [radialPiece, Module.End.mem_eigenspace_iff] at hx ⊢
    have hcomm : ∀ y : A,
        (DirectSum.decompose (restrictScalarsIntegerGrading k P Ω[P⁄k]) (radialLieDeriv k σ y) p : A) =
          radialLieDeriv k σ (DirectSum.decompose (restrictScalarsIntegerGrading k P Ω[P⁄k]) y p : A) := by
      intro y
      induction y using DirectSum.Decomposition.inductionOn (restrictScalarsIntegerGrading k P Ω[P⁄k]) with
      | zero => simp
      | @homogeneous q z =>
        have hzL : radialLieDeriv k σ z.val ∈ restrictScalarsIntegerGrading k P Ω[P⁄k] q :=
          (radialDerivation k σ).deRhamLieDeriv_mem_grading (fun r ↦ by simp) z.property
        by_cases hpz : q = p
        · subst hpz
          rw [DirectSum.decompose_of_mem_same (restrictScalarsIntegerGrading k P Ω[P⁄k]) hzL,
            DirectSum.decompose_of_mem_same (restrictScalarsIntegerGrading k P Ω[P⁄k]) z.property]
        · rw [DirectSum.decompose_of_mem_ne (restrictScalarsIntegerGrading k P Ω[P⁄k]) hzL hpz,
            DirectSum.decompose_of_mem_ne (restrictScalarsIntegerGrading k P Ω[P⁄k]) z.property hpz, map_zero]
      | add y₁ y₂ ih₁ ih₂ => simp [ih₁, ih₂]
    rw [← hcomm, hx]
    change (DirectSum.decomposeLinearEquiv (restrictScalarsIntegerGrading k P Ω[P⁄k])
      (((n + 1 : ℕ) : k) • x) p : A) = _
    rw [_root_.map_smul, DFinsupp.smul_apply, SetLike.val_smul]
    rfl

/-- `radialHomotopy` lowers integer form degree by one. -/
theorem radialHomotopy_mem_grading {p : ℤ} {x : A} (hx : x ∈ restrictScalarsIntegerGrading k P Ω[P⁄k] p) :
    radialHomotopy k σ x ∈ restrictScalarsIntegerGrading k P Ω[P⁄k] (p - 1) := by
  let projP : A →ₗ[k] A :=
    (restrictScalarsIntegerGrading k P Ω[P⁄k] p).subtype.comp
      (((DirectSum.component k ℤ (fun q ↦ ↥(restrictScalarsIntegerGrading k P Ω[P⁄k] q)) p :
          (⨁ q : ℤ, restrictScalarsIntegerGrading k P Ω[P⁄k] q) →ₗ[k] restrictScalarsIntegerGrading k P Ω[P⁄k] p)).comp
        (DirectSum.decomposeLinearEquiv (restrictScalarsIntegerGrading k P Ω[P⁄k])).toLinearMap)
  have hproj_eq : projP x = x := by
    change ↑(DirectSum.decompose (restrictScalarsIntegerGrading k P Ω[P⁄k]) x p) = x
    exact DirectSum.decompose_of_mem_same (restrictScalarsIntegerGrading k P Ω[P⁄k]) hx
  rw [← hproj_eq]
  have htop : x ∈ ⨆ n, radialPiece k σ n := by
    rw [iSup_radialPiece_eq_top k σ]
    trivial
  refine Submodule.iSup_induction (radialPiece k σ)
    (motive := fun y ↦ radialHomotopy k σ (projP y) ∈ restrictScalarsIntegerGrading k P Ω[P⁄k] (p - 1)) htop
    (fun n y hy ↦ ?_) (by simp)
    (fun y₁ y₂ hy₁ hy₂ ↦ by simpa only [map_add] using add_mem hy₁ hy₂)
  have hyP : projP y ∈ radialPiece k σ n := by
    change ↑(DirectSum.decompose (restrictScalarsIntegerGrading k P Ω[P⁄k]) y p) ∈ radialPiece k σ n
    exact formComponent_mem_radialPiece k σ p n hy
  have hyG : projP y ∈ restrictScalarsIntegerGrading k P Ω[P⁄k] p :=
    ((DirectSum.component k ℤ (fun q ↦ ↥(restrictScalarsIntegerGrading k P Ω[P⁄k] q)) p :
        (⨁ q : ℤ, restrictScalarsIntegerGrading k P Ω[P⁄k] q) →ₗ[k] restrictScalarsIntegerGrading k P Ω[P⁄k] p)
      (DirectSum.decomposeLinearEquiv (restrictScalarsIntegerGrading k P Ω[P⁄k]) y)).property
  cases n with
  | zero =>
    rw [radialHomotopy_of_mem_zero k σ hyP]
    exact (restrictScalarsIntegerGrading k P Ω[P⁄k] (p - 1)).zero_mem
  | succ n =>
    rw [radialHomotopy_of_mem_succ k σ hyP]
    exact Submodule.smul_mem _ _ (deRhamContraction_mem_grading _ hyG)

/-- `radialHomotopy` annihilates degree-zero forms. -/
theorem radialHomotopy_eq_zero_of_mem_grading_zero {x : A} (hx : x ∈ restrictScalarsIntegerGrading k P Ω[P⁄k] 0) :
    radialHomotopy k σ x = 0 := by
  have h := radialHomotopy_mem_grading k σ hx
  rw [zero_sub, restrictScalarsIntegerGrading_of_neg (by omega), Submodule.mem_bot] at h
  exact h

/-- Global homotopy identity on all polynomial differential forms. -/
theorem extDeriv_radialHomotopy_add_radialHomotopy_extDeriv (x : A) :
    extDeriv k P (radialHomotopy k σ x) + radialHomotopy k σ (extDeriv k P x) =
      x - radialConstantProj k σ x := by
  have htop : x ∈ ⨆ n, radialPiece k σ n := by
    rw [iSup_radialPiece_eq_top k σ]
    trivial
  refine Submodule.iSup_induction (radialPiece k σ)
    (motive := fun z ↦ extDeriv k P (radialHomotopy k σ z) +
      radialHomotopy k σ (extDeriv k P z) = z - radialConstantProj k σ z) htop
    (fun n z hz ↦ ?_) (by simp) (fun x y ihx ihy ↦ ?_)
  · cases n with
    | zero =>
      obtain ⟨c, rfl⟩ := hz
      rw [radialHomotopy_of_mem_zero k σ ⟨c, rfl⟩, radialConstantProj_of_mem_zero k σ ⟨c, rfl⟩,
        map_zero, sub_self, Algebra.linearMap_apply, extDeriv_algebraMap_base, map_zero, add_zero]
    | succ n =>
      have hdz : extDeriv k P z ∈ radialPiece k σ (n + 1) :=
        extDeriv_mem_radialPiece k σ hz
      rw [radialHomotopy_of_mem_succ k σ hz, radialHomotopy_of_mem_succ k σ hdz,
        radialConstantProj_of_mem_succ k σ hz, sub_zero, _root_.map_smul, ← smul_add,
        deRham_cartan]
      change ((n + 1 : ℕ) : k)⁻¹ • radialLieDeriv k σ z = z
      rw [Module.End.mem_eigenspace_iff.mp (radialPiece_le_eigenspace k σ (n + 1) hz),
        smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul]
  · rw [map_add, map_add, map_add, map_add, map_add, add_add_add_comm, ihx, ihy]
    abel

/-- Every polynomial form of positive degree is homotopic to zero via `radialHomotopy`. -/
theorem extDeriv_radialHomotopy_add_radialHomotopy_extDeriv_of_pos (m : ℕ) {x : A}
    (hx : x ∈ restrictScalarsIntegerGrading k P Ω[P⁄k] (m + 1 : ℕ)) :
    extDeriv k P (radialHomotopy k σ x) + radialHomotopy k σ (extDeriv k P x) = x := by
  have hid := extDeriv_radialHomotopy_add_radialHomotopy_extDeriv k σ x
  have h1 : extDeriv k P (radialHomotopy k σ x) ∈ restrictScalarsIntegerGrading k P Ω[P⁄k] (m + 1 : ℕ) := by
    have hm := radialHomotopy_mem_grading k σ hx
    rw [Nat.cast_add_one, add_sub_cancel_right] at hm
    simpa only [Nat.cast_add_one] using extDeriv_mem_grading hm
  have h2 : radialHomotopy k σ (extDeriv k P x) ∈ restrictScalarsIntegerGrading k P Ω[P⁄k] (m + 1 : ℕ) := by
    have hd := extDeriv_mem_grading hx
    have hm := radialHomotopy_mem_grading k σ hd
    simpa only [add_sub_cancel_right] using hm
  have hdiff : radialConstantProj k σ x ∈ restrictScalarsIntegerGrading k P Ω[P⁄k] (m + 1 : ℕ) := by
    have hsub : x - (extDeriv k P (radialHomotopy k σ x) +
        radialHomotopy k σ (extDeriv k P x)) = radialConstantProj k σ x := by
      rw [hid, sub_sub_cancel]
    rw [← hsub]
    exact sub_mem hx (add_mem h1 h2)
  obtain ⟨c, hc⟩ := radialConstantProj_mem_zero k σ x
  have hc0 : radialConstantProj k σ x ∈ restrictScalarsIntegerGrading k P Ω[P⁄k] 0 := by
    rw [← hc, Algebra.linearMap_apply, IsScalarTower.algebraMap_apply k P A]
    exact algebraMap_mem_restrictScalarsIntegerGrading_zero _
  have hzero : radialConstantProj k σ x = 0 := by
    have h0 := DirectSum.decompose_of_mem_ne (restrictScalarsIntegerGrading k P Ω[P⁄k]) hc0
      (by positivity : (0 : ℤ) ≠ (m + 1 : ℕ))
    have hself := DirectSum.decompose_of_mem_same (restrictScalarsIntegerGrading k P Ω[P⁄k]) hdiff
    exact hself.symm.trans h0
  rw [hid, hzero, sub_zero]

/-- On degree-zero polynomials, `radialConstantProj` extracts the constant coefficient. -/
theorem radialConstantProj_algebraMap (p : P) :
    radialConstantProj k σ (algebraMap P A p) =
      algebraMap k A (MvPolynomial.constantCoeff p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.constantCoeff_C, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k P A]
    exact radialConstantProj_of_mem_zero k σ ⟨c, rfl⟩
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i _ =>
    rw [map_mul (algebraMap P A), map_mul MvPolynomial.constantCoeff,
      MvPolynomial.constantCoeff_X, mul_zero, map_zero]
    have hp : algebraMap P A p ∈ ⨆ n, radialPiece k σ n := radial_polynomial_mem k σ p
    refine Submodule.iSup_induction (radialPiece k σ)
      (motive := fun z ↦ radialConstantProj k σ (z * algebraMap P A (MvPolynomial.X i)) = 0) hp
      (fun n z hz ↦ ?_) (by simp) (fun x y hx hy ↦ by simp [add_mul, hx, hy])
    have hX : algebraMap P A (MvPolynomial.X i) ∈ radialPiece k σ 1 := by
      simp [radialPiece, radialLieDeriv, radialDerivation]
    exact radialConstantProj_of_mem_succ k σ (mul_mem_radialPiece k σ hz hX)

/-- Degree-zero homotopy formula: `H(d p) = p - p(0)`. -/
theorem radialHomotopy_extDeriv_algebraMap (p : P) :
    radialHomotopy k σ (extDeriv k P (algebraMap P A p)) =
      algebraMap P A p - algebraMap k A (MvPolynomial.constantCoeff p) := by
  have hid := extDeriv_radialHomotopy_add_radialHomotopy_extDeriv k σ (algebraMap P A p)
  rw [radialHomotopy_eq_zero_of_mem_grading_zero k σ (algebraMap_mem_restrictScalarsIntegerGrading_zero p),
    map_zero, zero_add, radialConstantProj_algebraMap] at hid
  exact hid

end ExoticS4.ArcGroup.Unipotent
