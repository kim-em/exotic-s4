module

public import ExoticS4.Paper.DetectionComparison
public import ExoticS4.Lib.Lasagna.Relabel
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Extending ordinary rational filling labels

X l.273–280 and 8156–8159 extend the ball labels to the pin field. The
geometric comparison needed for this step is that the two ordinary theories
evaluate each marked ball compatibly with coefficient extension. For split
spherical readings this calls for compatible split Künneth maps (including the
nullary vacuum) and compatible maps for the same exterior movie. The descent
below starts from the resulting ball identity.
-/

@[expose] public noncomputable section

namespace ExoticS4.RationalFillingComparison

open scoped TensorProduct

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ}
  {L : LasagnaTheory k} {K : KnotBarSphere p₁ p₂}

/-- Ordinary label extension descends through the signed skein relations and
extends `k`-linearly from the tensor product (X l.273–280, 8156–8159;
F l.199–210). -/
def ofBallComparison (rational : LasagnaTheory ℚ)
    (label : ∀ ℓ, (k ⊗[ℚ] rational.algebra.H ℓ) ≃ₗ[k] L.algebra.H ℓ)
    (label_grade : ∀ ℓ h, Submodule.span k
      {x | ∃ v ∈ rational.algebra.grade ℓ h, label ℓ ((1 : k) ⊗ₜ[ℚ] v) = x} =
        L.algebra.grade ℓ h)
    (ball_eq : ∀ {ℓ} (B : BallFilling rational.algebra.H ℓ),
      label ℓ ((1 : k) ⊗ₜ[ℚ] rational.algebra.ev B) =
        L.algebra.ev (B.mapLabels fun j v => label j ((1 : k) ⊗ₜ[ℚ] v))) :
    RationalFillingComparison L K := by
  letI : Module ℚ (L.S K.X K.o) := Module.restrictScalars ℚ k _
  letI : IsScalarTower ℚ k (L.S K.X K.o) := IsScalarTower.restrictScalars ℚ k _
  let extend := fun ℓ (v : rational.algebra.H ℓ) => label ℓ ((1 : k) ⊗ₜ[ℚ] v)
  have extend_grade (ℓ : FramedLink) (h : ℤ) (v : rational.algebra.H ℓ)
      (hv : v ∈ rational.algebra.grade ℓ h) : extend ℓ v ∈ L.algebra.grade ℓ h :=
    label_grade ℓ h ▸ Submodule.subset_span ⟨v, hv, rfl⟩
  have extend_add (ℓ : FramedLink) (v w : rational.algebra.H ℓ) :
      extend ℓ (v + w) = extend ℓ v + extend ℓ w := by
    simp only [extend, TensorProduct.tmul_add, map_add]
  have extend_smul (ℓ : FramedLink) (a : ℚ) (v : rational.algebra.H ℓ) :
      extend ℓ (a • v) = (algebraMap ℚ k a) • extend ℓ v := by
    change label ℓ ((1 : k) ⊗ₜ[ℚ] (a • v)) = (algebraMap ℚ k a) • label ℓ (1 ⊗ₜ[ℚ] v)
    rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul k a ((1 : k) ⊗ₜ[ℚ] v),
      map_smul]
  have smul_sign (z : ℤ) (x : L.S K.X K.o) : (z : ℚ) • x = (z : k) • x := by
    change (algebraMap ℚ k (z : ℚ)) • x = (z : k) • x
    rw [map_intCast]
  let descend : rational.S K.X K.o →ₗ[ℚ] L.S K.X K.o :=
    Skein.lift (A := rational.algebra) (fun F => L.cls (F.mapLabels extend))
      (fun F F' ε hi => by
        rw [smul_sign]
        exact Skein.mk_eq_of_signedIsotopy (A := L.algebra) (hi.mapLabels extend extend_grade))
      (fun F i B F' ε hB hs hv => by
        have hb : L.algebra.ev (B.mapLabels extend) = (F.mapLabels extend).label i :=
          (ball_eq B).symm.trans (congrArg (extend (F.link i)) hv)
        rw [smul_sign]
        exact Skein.mk_eq_of_signedSubst (A := L.algebra) (hB.mapLabels extend)
          (hs.mapLabels extend extend_grade) hb)
      (fun F i v w => by
        simp only [Filling.mapLabels_updateLabel, extend_add, LasagnaTheory.cls]
        exact Skein.mk_updateLabel_add (A := L.algebra) _ _ _ _)
      (fun F i a v => by
        simp only [Filling.mapLabels_updateLabel, extend_smul, LasagnaTheory.cls]
        exact Skein.mk_updateLabel_smul (A := L.algebra) _ _ _ _)
  exact {
    rational := rational
    label := label
    label_grade := label_grade
    ball_eq := ball_eq
    fillings := descend.liftBaseChange k
    filling_eq := fun F => by
      rw [LinearMap.liftBaseChange_one_tmul]
      exact Skein.lift_mk _ _ _ _ _ F }

/-- Coefficient extension sends the empty filling to the empty filling
(X l.273–280, 8156–8159). -/
@[simp] theorem fillings_empty (D : RationalFillingComparison L K) :
    D.fillings ((1 : k) ⊗ₜ[ℚ] D.rational.cls
      (Filling.empty D.rational.algebra.H K.o (SurfaceData.empty K.X) (by simp))) =
      L.cls (Filling.empty L.algebra.H K.o (SurfaceData.empty K.X) (by simp)) :=
  (D.filling_eq _).trans (congrArg L.cls (by
    congr 1
    exact funext fun i => Fin.elim0 i))

/-- Coefficient extension preserves every parallel torus-pair class in the
polygon cap, including zero pairs (X l.273–280, 8156–8169). -/
@[simp] theorem fillings_torusPairs (D : RationalFillingComparison L K) (j : ℕ) :
    D.fillings ((1 : k) ⊗ₜ[ℚ] D.rational.torusPairs K.X K.o (K.cap 0) j) =
      L.torusPairs K.X K.o (K.cap 0) j :=
  (D.filling_eq (K.polygonPairs D.rational j)).trans (congrArg L.cls (by
    congr 1
    exact funext fun i => Fin.elim0 i))

end ExoticS4.RationalFillingComparison
