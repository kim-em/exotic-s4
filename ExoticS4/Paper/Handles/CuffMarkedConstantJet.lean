import ExoticS4.Paper.Handles.CuffConstantJet
import ExoticS4.Paper.Handles.ConstantCuffDensity
import ExoticS4.Paper.Handles.CuffFiberDescent

/-! # Constant jets of a marked cuff pair on the annular defect -/

noncomputable section

open Matrix TauCeti WithConv
open TauCeti.HopfAlgebra
open scoped MatrixGroups PowerSeries Polynomial TensorProduct

namespace ExoticS4

open ArcGroup Handles

/-- For the two oriented cuff words of a narrow marking, identifying the
constant reductions of the placed projective arcs with the marked matrices
proves density on the first represented jet. The positive kernels at later
orders are separate inputs (X 1456–1473, 5615–5637). -/
theorem NarrowMarking.cuffMatrixJetPair_one_dense {k : Type} [Field k] [CharZero k]
    {B : BarGroups} {i : Fin 3} {ρ : B.H i →* SpecialLinearGroup (Fin 2) k}
    (M : NarrowMarking B i ρ) (P : Fin (2 * M.genus - 2)) {u v : B.H i}
    (hu : M.cuff (M.pants P 0) = u ∨ M.cuff (M.pants P 0) = u⁻¹)
    (hv : M.cuff (M.pants P 1) = v ∨ M.cuff (M.pants P 1) = v⁻¹)
    (hw : M.cuff (M.pants P 2) = u * v ∨ M.cuff (M.pants P 2) = (u * v)⁻¹)
    (a b : PGL(Fin 2, (AlgebraicClosure k)⟦X⟧)) :
    let K := AlgebraicClosure k
    let σ := (SpecialLinearGroup.map (algebraMap k K)).comp ρ
    ProjGenLinGroup.map PowerSeries.constantCoeff a = SpecialLinearGroup.toPGL (σ u) →
    ProjGenLinGroup.map PowerSeries.constantCoeff b = SpecialLinearGroup.toPGL (σ v) →
    ∀ x : jetHopfAlgebra K (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 K) 1,
      (∀ g ∈ cuffMatrixJetPair 1 a b, g.ofConv x = 0) → x = 0 := by
  intro K σ ha hb
  exact Handles.cuffMatrixJetPair_one_dense a b (σ u) (σ v) ha hb
    (M.zariski_dense_constant_cuffs P hu hv hw)

section MarkedFiber

open Annular.DefectRealization

variable {k R W : Type} [Field k] [CharZero k] [CommRing R] [AddCommGroup W] [Module R W]
local notation "K" => AlgebraicClosure k
variable [Algebra R (AlgebraicClosure k)]

/-- In the chart-descent theorem, a marked face supplies the constant-density
input for its two transports. The remaining matrix conditions are their marked
residues and the successive positive kernels. -/
theorem NarrowMarking.hasDenseCuffFiber {B : BarGroups} {i : Fin 3}
    {ρ : B.H i →* SpecialLinearGroup (Fin 2) k} (M : NarrowMarking B i ρ)
    (P : Fin (2 * M.genus - 2)) {u v : B.H i}
    (hu : M.cuff (M.pants P 0) = u ∨ M.cuff (M.pants P 0) = u⁻¹)
    (hv : M.cuff (M.pants P 1) = v ∨ M.cuff (M.pants P 1) = v⁻¹)
    (hw : M.cuff (M.pants P 2) = u * v ∨ M.cuff (M.pants P 2) = (u * v)⁻¹)
    {C : DGCat K} {one : C.Obj} (D : Annular.DefectRealization C one) (hD : D.InvariantsVanish)
    (A T : W →ₗ[R] W) (j : K ⊗[R] W →ₗ[K] D.cuffCoefficient) (hj : Function.Injective j)
    (a b : PGL(Fin 2, K⟦X⟧))
    (ha : ProjGenLinGroup.map PowerSeries.constantCoeff a =
      SpecialLinearGroup.toPGL (SpecialLinearGroup.map (algebraMap k K) (ρ u)))
    (hb : ProjGenLinGroup.map PowerSeries.constantCoeff b =
      SpecialLinearGroup.toPGL (SpecialLinearGroup.map (algebraMap k K) (ρ v)))
    (readA : ∀ x, j (A.lTensor K x) = cuffHolonomy D.cuffCoefficient
      (cuffMatrixArcPoint (k := K) a).ofConv (j x))
    (readB : ∀ x, j (T.lTensor K x) = cuffHolonomy D.cuffCoefficient
      (cuffMatrixArcPoint (k := K) b).ofConv (j x))
    (kernel : ∀ (n : ℕ) (g : PGL(Fin 2, AdjoinRoot (Polynomial.X ^ (n + 2) : K[X]))),
      cuffMatrixReduction (k := K) (n + 1) g = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal (cuffMatrixJetPair (n + 2) a b),
        (cuffMatrixJetPoint (n + 2) g).ofConv x = 0) : HasDenseCuffFiber A T K :=
  hasDenseCuffFiber_of_matrixKernels D hD A T j hj a b readA readB
    (M.cuffMatrixJetPair_one_dense P hu hv hw a b ha hb) kernel

end MarkedFiber

end ExoticS4
