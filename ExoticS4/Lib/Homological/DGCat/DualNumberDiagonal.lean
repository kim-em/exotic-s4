module

public import TauCeti.Algebra.DualNumber.TensorProduct
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# The normalized resolution of the dual-number diagonal (F l.3027–3029)

In the coordinates `k[ε][η]` on the two incident copies of the dual numbers,
the differential alternates multiplication by `ε - η` and `ε + η`.
These are the two outer faces of the normalized bimodule bar. The inner
faces vanish by square-zero multiplication.
-/

public section

set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.GroundBarBalancing

open TensorProduct DualNumber TrivSqZeroExt
open scoped DualNumber

variable {k : Type} [Field k]

local notation "A" => DualNumber k
local notation "B" => DualNumber (DualNumber k)

/-- Multiplication onto the shared diagonal copy (F l.3027–3029). -/
@[expose] def diagonalMultiplication : B →ₐ[k] A :=
  DualNumber.lift ⟨(AlgHom.id k A, (ε : A)), eps_mul_eps, fun _ => Commute.all _ _⟩

private def leftEps : B := inl (ε : A)

private def rightEps : B := ε

private def minus : B →ₗ[B] B := LinearMap.mulLeft B (leftEps - rightEps)

private def plus : B →ₗ[B] B := LinearMap.mulLeft B (leftEps + rightEps)

private theorem diag_apply (x : B) : diagonalMultiplication x = x.fst + x.snd * (ε : A) := rfl

private theorem minus_apply (x : B) :
    minus x = ⟨ε * x.fst, ε * x.snd - x.fst⟩ := by
  apply TrivSqZeroExt.ext <;> simp [minus, leftEps, rightEps, sub_mul, smul_eq_mul]

private theorem plus_apply (x : B) :
    plus x = ⟨ε * x.fst, ε * x.snd + x.fst⟩ := by
  apply TrivSqZeroExt.ext <;> simp [plus, leftEps, rightEps, add_mul, smul_eq_mul]

private theorem exact_plus_minus : Function.Exact (plus (k := k)) minus := by
  intro x
  constructor
  · intro hx
    have h : (ε : A) * x.snd = x.fst :=
      sub_eq_zero.mp (by simpa [minus_apply] using congrArg snd hx)
    refine ⟨inl x.snd, ?_⟩
    rw [plus_apply]
    exact TrivSqZeroExt.ext (by simpa using h) (by simp)
  · rintro ⟨y, rfl⟩
    erw [plus_apply, minus_apply]
    apply TrivSqZeroExt.ext <;> simp [mul_add, ← mul_assoc, eps_mul_eps]

private theorem exact_minus_plus : Function.Exact (minus (k := k)) plus := by
  intro x
  constructor
  · intro hx
    have h : (ε : A) * -x.snd = x.fst := by
      simpa [plus_apply, mul_neg, neg_eq_iff_add_eq_zero] using congrArg snd hx
    refine ⟨inl (-x.snd), ?_⟩
    rw [minus_apply]
    exact TrivSqZeroExt.ext (by simpa using h) (by simp)
  · rintro ⟨y, rfl⟩
    erw [minus_apply, plus_apply]
    apply TrivSqZeroExt.ext <;> simp [mul_sub, ← mul_assoc, eps_mul_eps]

private theorem exact_minus_diag : Function.Exact (minus (k := k)) diagonalMultiplication := by
  intro x
  constructor
  · intro hx
    have h : (ε : A) * -x.snd = x.fst := by
      rw [diag_apply, add_eq_zero_iff_eq_neg] at hx
      simpa [mul_comm, mul_neg] using hx.symm
    refine ⟨inl (-x.snd), ?_⟩
    rw [minus_apply]
    exact TrivSqZeroExt.ext (by simpa using h) (by simp)
  · rintro ⟨y, rfl⟩
    erw [diag_apply, minus_apply]
    change (ε : A) * y.fst + (ε * y.snd - y.fst) * ε = 0
    rw [sub_mul, mul_comm (ε : A) y.snd, mul_assoc, eps_mul_eps, mul_zero,
      zero_sub, mul_comm y.fst (ε : A), add_neg_cancel]

open CategoryTheory

private def diagDiff (n : ℕ) : ModuleCat.of B B ⟶ ModuleCat.of B B :=
  ModuleCat.ofHom (if Even n then minus else plus)

private theorem diagDiff_exact (n : ℕ) :
    Function.Exact (diagDiff (k := k) (n + 1)) (diagDiff n) := by
  by_cases h : Even n
  · simpa [diagDiff, Nat.even_add_one, h] using exact_plus_minus (k := k)
  · simpa [diagDiff, Nat.even_add_one, h] using exact_minus_plus (k := k)

private theorem diagDiff_sq (n : ℕ) : diagDiff (k := k) (n + 1) ≫ diagDiff n = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun y => (diagDiff_exact n (diagDiff (n + 1) y)).mpr ⟨y, rfl⟩)

/-- The normalized free chain complex of the dual-number diagonal
(F l.3027–3029). -/
def diagonalComplex (k : Type) [Field k] :
    ChainComplex (ModuleCat (DualNumber (DualNumber k))) ℕ :=
  ChainComplex.of (fun _ => ModuleCat.of _ (DualNumber (DualNumber k))) diagDiff diagDiff_sq

private theorem diagonalComplex_d (n : ℕ) :
    (diagonalComplex k).d (n + 1) n = diagDiff (k := k) n :=
  ChainComplex.of_d (fun _ : ℕ => ModuleCat.of B B) (diagDiff (k := k)) n

/-- The diagonal module: the two incident copies both act through multiplication
onto the shared copy of the dual numbers (F l.3027–3029). -/
def diagonalModule (k : Type) [Field k] : ModuleCat (DualNumber (DualNumber k)) :=
  @ModuleCat.of _ _ (DualNumber k) _
    (Module.compHom (DualNumber k) (diagonalMultiplication (k := k)).toRingHom)

private def diagonalAug : ModuleCat.of B B ⟶ diagonalModule k := by
  letI : Module B A := Module.compHom A (diagonalMultiplication (k := k)).toRingHom
  exact ModuleCat.ofHom (show B →ₗ[B] A from
    { toFun := diagonalMultiplication
      map_add' := map_add diagonalMultiplication
      map_smul' := map_mul diagonalMultiplication })

private theorem diagonalAug_epi : Epi (diagonalAug (k := k)) :=
  (ModuleCat.epi_iff_surjective _).mpr fun a => ⟨inl a, by
    change diagonalMultiplication (inl a : B) = a
    simp [diag_apply]⟩

private theorem diagonalComplex_exact_succ (n : ℕ) : (diagonalComplex k).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', diagonalComplex_d]
  exact diagDiff_exact (k := k) n

/-- The alternating normalized bar is a projective resolution of the
diagonal, over the tensor product of the two incident rings in dual-number
coordinates (F l.3027–3029). -/
noncomputable def diagonalResolution (k : Type) [Field k] :
    ProjectiveResolution (diagonalModule k) where
  complex := diagonalComplex k
  projective n := by
    change Projective (ModuleCat.of (DualNumber (DualNumber k)) (DualNumber (DualNumber k)))
    infer_instance
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨diagonalAug, by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change diagonalMultiplication ((diagonalComplex k).d 1 0 x) = 0
    erw [diagonalComplex_d (k := k) 0]
    exact (exact_minus_diag (diagDiff (k := k) 0 x)).mpr ⟨x, rfl⟩⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine (ShortComplex.exact_and_epi_g_iff_of_iso
          (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_)).mpr
          ⟨?_, diagonalAug_epi⟩
        · simp [diagonalComplex]
        · simp
        · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
          exact exact_minus_diag
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact diagonalComplex_exact_succ n
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩

/-- The coordinates used by the diagonal resolution send the two incident
copies to the two generators of the iterated dual numbers (F l.3027–3029). -/
noncomputable def incidentCoordinates (k : Type) [Field k] :
    DualNumber k ⊗[k] DualNumber k ≃ₐ[k] DualNumber (DualNumber k) :=
  TauCeti.dualNumberAlgebraTensorAlgEquiv k k (DualNumber k)

/-- The diagonal augmentation multiplies the two incident factors
(F l.3027–3029). -/
theorem diagonal_incidentCoordinates (a b : A) :
    diagonalMultiplication (incidentCoordinates k (a ⊗ₜ[k] b)) = a * b := by
  simp only [diag_apply, incidentCoordinates, TauCeti.dualNumberAlgebraTensorAlgEquiv_tmul_fst,
    TauCeti.dualNumberAlgebraTensorAlgEquiv_tmul_snd]
  rw [mul_assoc, ← mul_add]
  change a * (inl b.fst + (inl b.snd : A) * ε) = a * b
  rw [inl_mul_eq_smul, ← inr_eq_smul_eps, inl_fst_add_inr_snd_eq]

/-- Residue character of the two caps on the two incident factors (F l.3027–3029). -/
@[expose] def diagonalResidue : B →ₐ[k] k := (fstHom k k k).comp diagonalMultiplication

private theorem diagonalResidue_apply (x : B) : diagonalResidue x = x.fst.fst := by
  change (diagonalMultiplication x).fst = x.fst.fst
  simp [diag_apply]

/-- The pair of residue caps as a module over the two incident copies
(F l.3027–3029). -/
@[expose] def diagonalCaps (k : Type) [Field k] : ModuleCat (DualNumber (DualNumber k)) :=
  @ModuleCat.of _ _ k _ (Module.compHom k (diagonalResidue (k := k)).toRingHom)

open MonoidalCategory

private theorem tensor_diagDiff_zero (n : ℕ) :
    (tensorLeft (diagonalCaps k)).map (diagDiff n) = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro r x
  let : Module B k := Module.compHom k (diagonalResidue (k := k)).toRingHom
  change (r : k) ⊗ₜ[B] ((diagDiff n x : B)) = 0
  apply (TensorProduct.rid B k).injective
  erw [TensorProduct.rid_tmul, map_zero]
  let v : k := r
  change diagonalResidue (diagDiff n x) * v = 0
  rw [diagonalResidue_apply]
  by_cases h : Even n
  · change ((if Even n then minus else plus) x).fst.fst * v = 0
    simp [h, minus_apply]
  · change ((if Even n then minus else plus) x).fst.fst * v = 0
    simp [h, plus_apply]

/-- After tensoring the normalized diagonal resolution with the caps all
differentials vanish (F l.3027–3029). -/
theorem derivedDiagonal_d_zero (i j : ℕ) :
    (((tensorLeft (diagonalCaps k)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (diagonalComplex k)).d i j = 0 := by
  change (tensorLeft (diagonalCaps k)).map ((diagonalComplex k).d i j) = 0
  by_cases h : j + 1 = i
  · subst i
    erw [diagonalComplex_d]
    exact tensor_diagDiff_zero j
  · rw [(diagonalComplex k).shape i j h, Functor.map_zero]

/-- The degree-one derived tensor of the residue caps against the diagonal
(F l.3027–3029). -/
noncomputable abbrev DiagonalTor₁ (k : Type) [Field k] : ModuleCat (DualNumber (DualNumber k)) :=
  ((tensorLeft (diagonalCaps k)).leftDerived 1).obj (diagonalModule k)

/-- The degree-one derived diagonal tensor is the residue module. Its
generator is the copy of one in the free term with the length-one bar
letter (F l.3027–3033). -/
noncomputable def derivedDiagonalH₁ (k : Type) [Field k] :
    DiagonalTor₁ k ≅ diagonalCaps k := by
  refine (diagonalResolution k).isoLeftDerivedObj (tensorLeft (diagonalCaps k)) 1 ≪≫ ?_
  let K := ((tensorLeft (diagonalCaps k)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (diagonalComplex k)
  refine K.homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫ ?_
  let S := K.sc' 2 1 0
  let D := ShortComplex.HomologyData.ofZeros S (derivedDiagonal_d_zero 2 1)
    (derivedDiagonal_d_zero 1 0)
  exact D.left.homologyIso ≪≫ (rightUnitor (diagonalCaps k))

end ExoticS4.GroundBarBalancing
