import ExoticS4.Lib.Algebra.Gram
import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
# Recovering matrix algebra multiplication from traces

Pair traces identify the bilinear trace pairing in the given ordered bases.
Triple traces then determine the multiplication coefficients. The resulting
linear comparison is an algebra equivalence (X, lines 2086-2105 and 3500-3501).
-/

open Matrix
open Module (Basis)

namespace ExoticS4.GramMatrix

variable {K : Type*} [Field K] {n : ℕ} {ι : Type*}

local notation "Mat" => Matrix (Fin n) (Fin n) K

private def tracePair : Mat →ₗ[K] Mat →ₗ[K] K :=
  (LinearMap.mul K Mat).compr₂ (Matrix.traceLinearMap (n := Fin n) K K)

/-- Pairing with a matrix basis determines the matrix (X, lines 2086–2105). -/
theorem eq_of_trace_mul_basis (b : Basis ι K Mat) {A B : Mat}
    (h : ∀ i, (A * b i).trace = (B * b i).trace) : A = B := by
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_trace_mul_eq_zero
  have he : tracePair (A - B) = 0 := by
    apply b.ext
    intro i
    change ((A - B) * b i).trace = 0
    rw [sub_mul, trace_sub, h i, sub_self]
  intro X
  exact LinearMap.congr_fun he X

/-- The linear comparison between two ordered matrix bases
(X, lines 2086–2105). -/
noncomputable def traceBasisLinearEquiv (b c : Basis ι K Mat) : Mat ≃ₗ[K] Mat :=
  b.equiv c (Equiv.refl ι)

/-- The ordered basis comparison sends each matrix to its counterpart
(X, lines 2086–2105). -/
@[simp] theorem traceBasisLinearEquiv_apply_basis (b c : Basis ι K Mat) (i : ι) :
    traceBasisLinearEquiv b c (b i) = c i :=
  b.equiv_apply i c (Equiv.refl ι)

/-- Equality of the pair traces of the two matrix bases (X, lines 2086–2105). -/
abbrev BasisPairTracesEq (b c : Basis ι K Mat) : Prop :=
  ∀ i j, (b i * b j).trace = (c i * c j).trace

/-- Equality of the triple traces of the two matrix bases (X, lines 2086–2105). -/
abbrev BasisTripleTracesEq (b c : Basis ι K Mat) : Prop :=
  ∀ i j k, (b i * b j * b k).trace = (c i * c j * c k).trace

/-- Agreement of the basis pair traces gives agreement of the entire trace
pairing (X, lines 2086–2105). -/
theorem traceBasisLinearEquiv_trace_mul (b c : Basis ι K Mat)
    (hpair : BasisPairTracesEq b c) (A B : Mat) :
    (traceBasisLinearEquiv b c A * traceBasisLinearEquiv b c B).trace = (A * B).trace := by
  let L := (traceBasisLinearEquiv b c).toLinearMap
  have he : tracePair.compl₁₂ L L = tracePair := by
    apply LinearMap.ext_basis b b
    intro i j
    change (traceBasisLinearEquiv b c (b i) * traceBasisLinearEquiv b c (b j)).trace =
      (b i * b j).trace
    rw [traceBasisLinearEquiv_apply_basis, traceBasisLinearEquiv_apply_basis, hpair i j]
  exact LinearMap.congr_fun (LinearMap.congr_fun he A) B

private theorem traceBasisLinearEquiv_map_mul (b c : Basis ι K Mat)
    (hpair : BasisPairTracesEq b c) (htriple : BasisTripleTracesEq b c) (A B : Mat) :
    traceBasisLinearEquiv b c (A * B) =
      traceBasisLinearEquiv b c A * traceBasisLinearEquiv b c B := by
  let E := traceBasisLinearEquiv b c
  let μ := LinearMap.mul K Mat
  have he : μ.compr₂ E.toLinearMap = μ.compl₁₂ E.toLinearMap E.toLinearMap := by
    apply LinearMap.ext_basis b b
    intro i j
    change E (b i * b j) = E (b i) * E (b j)
    apply eq_of_trace_mul_basis c
    intro k
    calc
      (E (b i * b j) * c k).trace = (b i * b j * b k).trace := by
        rw [← traceBasisLinearEquiv_apply_basis b c k]
        exact traceBasisLinearEquiv_trace_mul b c hpair (b i * b j) (b k)
      _ = (c i * c j * c k).trace := htriple i j k
      _ = (E (b i) * E (b j) * c k).trace :=
        congrArg (fun X ↦ (X * c k).trace)
          (congrArg₂ (· * ·) (traceBasisLinearEquiv_apply_basis b c i).symm
            (traceBasisLinearEquiv_apply_basis b c j).symm)
  exact LinearMap.congr_fun (LinearMap.congr_fun he A) B

/-- Pair and triple traces determine an algebra equivalence between the two
ordered matrix bases (X, lines 2086–2105). -/
noncomputable def traceBasisAlgEquiv (b c : Basis ι K Mat)
    (hpair : BasisPairTracesEq b c) (htriple : BasisTripleTracesEq b c) : Mat ≃ₐ[K] Mat :=
  AlgEquiv.ofLinearEquiv (traceBasisLinearEquiv b c)
    (traceBasisLinearEquiv_map_mul b c hpair htriple)

/-- The algebra equivalence preserves the specified basis indexing
(X, lines 2086–2105). -/
@[simp] theorem traceBasisAlgEquiv_apply_basis (b c : Basis ι K Mat)
    (hpair : BasisPairTracesEq b c) (htriple : BasisTripleTracesEq b c) (i : ι) :
    traceBasisAlgEquiv b c hpair htriple (b i) = c i :=
  traceBasisLinearEquiv_apply_basis b c i

/-- The basis coordinates of each matrix agree with the coordinates of its
algebra image (X, lines 2086–2105). -/
theorem traceBasisAlgEquiv_repr (b c : Basis ι K Mat)
    (hpair : BasisPairTracesEq b c) (htriple : BasisTripleTracesEq b c) (A : Mat) :
    c.repr (traceBasisAlgEquiv b c hpair htriple A) = b.repr A := by
  have he : c.repr.toLinearMap.comp (traceBasisAlgEquiv b c hpair htriple).toLinearMap =
      b.repr.toLinearMap := by
    apply b.ext
    intro i
    change c.repr (traceBasisAlgEquiv b c hpair htriple (b i)) = b.repr (b i)
    simp only [traceBasisAlgEquiv_apply_basis, Basis.repr_self]
  exact LinearMap.congr_fun he A

/-- The multiplication coefficients in the two ordered bases agree
(X, lines 2086–2105). -/
theorem traceBasisAlgEquiv_repr_mul_basis (b c : Basis ι K Mat)
    (hpair : BasisPairTracesEq b c) (htriple : BasisTripleTracesEq b c) (i j : ι) :
    b.repr (b i * b j) = c.repr (c i * c j) := by
  have h := traceBasisAlgEquiv_repr b c hpair htriple (b i * b j)
  rwa [map_mul, traceBasisAlgEquiv_apply_basis, traceBasisAlgEquiv_apply_basis, eq_comm] at h

/-- Any extra matrix with the same paired traces has exactly the prescribed
image (X, lines 2086–2105). -/
theorem traceBasisAlgEquiv_apply_of_trace_mul (b c : Basis ι K Mat)
    (hpair : BasisPairTracesEq b c) (htriple : BasisTripleTracesEq b c) {A B : Mat}
    (h : ∀ i, (A * b i).trace = (B * c i).trace) :
    traceBasisAlgEquiv b c hpair htriple A = B := by
  apply eq_of_trace_mul_basis c
  intro i
  calc
    (traceBasisAlgEquiv b c hpair htriple A * c i).trace = (A * b i).trace := by
      change (traceBasisLinearEquiv b c A * c i).trace = _
      rw [← traceBasisLinearEquiv_apply_basis b c i]
      exact traceBasisLinearEquiv_trace_mul b c hpair A (b i)
    _ = _ := h i

end ExoticS4.GramMatrix
