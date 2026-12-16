/-
Finite quotients of the arc congruence kernel for X Lemma 7.9, step B.
-/
module

public import ExoticS4.Lib.ArcGroup.Unipotent.JetKernels
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import TauCeti.RingTheory.AdicCompletion.Pow

/-!
# Arc congruence kernels and finite jets

The coordinate kernels in `JetKernels` must really be the finite quotients
of the positive-loop congruence kernel. This is the group-side input to the
fixed-weight passage in X Lemma 7.9 (lines 4892–4901). Smoothness is required
for surjectivity on points; no cohomological comparison is assumed here.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti WithConv
open scoped Polynomial PowerSeries

namespace ExoticS4.ArcGroup.Unipotent

variable (k H R : Type) [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R]

/-- Evaluation at zero of a positive jet is the constant coefficient. -/
theorem truncatedConstantCoeff_jet (N : ℕ) (f : R⟦X⟧) :
    truncatedConstantCoeff R N (PowerSeries.jet R (N + 1) f) =
      PowerSeries.constantCoeff f := by
  simp [truncatedConstantCoeff, PowerSeries.jet_apply, Polynomial.eval₂_at_zero,
    PowerSeries.coeff_trunc]

/-- Compatibility of reduction to first jets with the positive-loop projections. -/
theorem jetToFirst_jetProjection (N : ℕ) (g : WithConv (H →ₐ[k] R⟦X⟧)) :
    jetReductionPoints k H R N (HopfAlgebra.jetProjection k H R (N + 1) g) =
      HopfAlgebra.jetProjection k H R 1 g := by
  induction N with
  | zero => simp [jetReductionPoints, jetToFirst, BialgHom.mapDomain_id]
  | succ N ih =>
    simpa only [jetReductionPoints, jetToFirst, BialgHom.mapDomain_comp,
      MonoidHom.comp_apply, HopfAlgebra.mapDomain_jetTruncation_jetProjection] using ih

/-- Smooth groups lift arbitrary positive jets to arcs over every test algebra. -/
theorem jetProjection_surjective [Algebra.FormallySmooth k H] (N : ℕ) :
    Function.Surjective (HopfAlgebra.jetProjection k H R (N + 1)) := by
  intro y
  let φ : R⟦X⟧ →ₐ[k] AdjoinRoot (Polynomial.X ^ (N + 1) : R[X]) :=
    (PowerSeries.jet R (N + 1)).restrictScalars k
  have hφ : Function.Surjective φ := PowerSeries.jet_surjective
  have hker : RingHom.ker (φ : R⟦X⟧ →+* AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])) =
      Ideal.span {(PowerSeries.X : R⟦X⟧)} ^ (N + 1) := by
    rw [Ideal.span_singleton_pow]
    exact PowerSeries.ker_jet
  have : IsAdicComplete (RingHom.ker (φ : R⟦X⟧ →+* AdjoinRoot (Polynomial.X ^ (N + 1) : R[X])))
      R⟦X⟧ := by
    rw [hker]
    exact IsAdicComplete.pow (Nat.succ_ne_zero N)
  let e := Ideal.quotientKerAlgEquivOfSurjective hφ
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (e.symm.toAlgHom.comp ((HopfAlgebra.jetPointsMulEquiv k H R (N + 1)) y).ofConv)
  refine ⟨toConv g, (HopfAlgebra.jetPointsMulEquiv k H R (N + 1)).injective ?_⟩
  rw [HopfAlgebra.jetPointsMulEquiv_jetProjection]
  apply ofConv_injective
  ext x
  have h := congrArg e (AlgHom.congr_fun hg x)
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, e,
    Ideal.quotientKerAlgEquivOfSurjective_mk, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply] at h
  simpa [φ, AlgHom.mapValue_apply] using h

/-- The first projection kernel is the usual kernel of evaluation at zero. -/
theorem firstJetProjection_ker :
    (HopfAlgebra.jetProjection k H R 1).ker =
      (HopfAlgebra.positiveLoopEvalZero k H R).ker := by
  simp only [HopfAlgebra.ker_jetProjection, HopfAlgebra.ker_positiveLoopEvalZero, pow_one]

/-- The first arc congruence kernel projects to the finite scheme kernel. -/
def arcKernelJetProjection (N : ℕ) :
    (HopfAlgebra.jetProjection k H R 1).ker →*
      MonoidHom.ker (G := WithConv (HopfAlgebra.jetHopfAlgebra k H (N + 1) →ₐ[k] R))
        (jetReductionPoints k H R N) where
  toFun g := ⟨HopfAlgebra.jetProjection k H R (N + 1) g, by
    simpa only [MonoidHom.mem_ker, jetToFirst_jetProjection] using g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

/-- For smooth groups every point of the finite kernel lifts inside the arc kernel. -/
theorem arcKernelJetProjection_surjective [Algebra.FormallySmooth k H] (N : ℕ) :
    Function.Surjective (arcKernelJetProjection k H R N) := by
  intro y
  obtain ⟨g, hg⟩ := jetProjection_surjective k H R N y.val
  have hg1 : HopfAlgebra.jetProjection k H R 1 g = 1 := by
    rw [← jetToFirst_jetProjection k H R N g, hg]
    exact y.property
  exact ⟨⟨g, hg1⟩, Subtype.ext hg⟩

/-- The kernel of the restricted projection is the higher arc congruence subgroup,
viewed as a subgroup of the first congruence kernel. -/
theorem arcKernelJetProjection_ker (N : ℕ) :
    (arcKernelJetProjection k H R N).ker =
      (HopfAlgebra.congruenceSubgroup k H
        (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ (N + 1)})).comap
        (HopfAlgebra.jetProjection k H R 1).ker.subtype := by
  rw [← HopfAlgebra.ker_jetProjection]
  ext g
  change arcKernelJetProjection k H R N g = 1 ↔
    HopfAlgebra.jetProjection k H R (N + 1) g.val = 1
  exact Subtype.ext_iff

/-- The finite coordinate kernel represents `K₁/K_(N+1)` over every test algebra
for a smooth group. Its higher cohomology is not asserted to vanish. -/
def arcKernelQuotientEquiv [Algebra.FormallySmooth k H] (N : ℕ) :
    (HopfAlgebra.jetProjection k H R 1).ker ⧸ (arcKernelJetProjection k H R N).ker ≃*
      WithConv (jetKernelHopfAlgebra k H N →ₐ[k] R) :=
  (QuotientGroup.quotientKerEquivOfSurjective (arcKernelJetProjection k H R N)
    (arcKernelJetProjection_surjective k H R N)).trans (jetKernelPointsEquiv k H R N).symm

end ExoticS4.ArcGroup.Unipotent
