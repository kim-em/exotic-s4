module

public import ExoticS4.Paper.Handles.BoundaryLayer
public import ExoticS4.Paper.Handles.CuffKernelSplitting
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.RingTheory.LocalProperties.Fiber.Splitting

/-!
# Descent of the simultaneous cuff splitting on an affine chart

On a finite projective coefficient stage the two cuff transports have no common
fixed vector on each geometric fiber of the localized chart. Injectivity descends
from the algebraic closure to the residue field. The residue-field splitting
criterion then gives one linear left inverse over the chart ring, which remains
a splitting after any module test (X 5638–5644).
-/

@[expose] public noncomputable section

open Matrix TauCeti
open scoped MatrixGroups Polynomial PowerSeries TensorProduct

namespace ExoticS4.Handles

open Annular.DefectRealization

variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

/-- A geometric stage embeds into the degree-two annular defect and its marked
transports are the actions of two dense cuff points. -/
def HasDenseCuffFiber (A B : W →ₗ[R] W) (K : Type) [Field K] [Algebra R K] : Prop :=
  ∃ (C : DGCat K) (one : C.Obj) (D : Annular.DefectRealization C one),
    D.InvariantsVanish ∧ ∃ (a b : ArcGroup.PGL2Arc K →ₐ[K] K)
      (j : K ⊗[R] W →ₗ[K] D.cuffCoefficient), Function.Injective j ∧ CuffPairDense a b ∧
      (∀ x, j (A.lTensor K x) = cuffHolonomy D.cuffCoefficient a (j x)) ∧
      (∀ x, j (B.lTensor K x) = cuffHolonomy D.cuffCoefficient b (j x))

/-- On a marked fiber, constant density and inclusion of the successive projective
matrix kernels provide the density required by chart descent. -/
theorem hasDenseCuffFiber_of_matrixKernels {K : Type} [Field K] [IsAlgClosed K] [Algebra R K]
    {C : DGCat K} {one : C.Obj} (D : Annular.DefectRealization C one) (hD : D.InvariantsVanish)
    (A B : W →ₗ[R] W) (j : K ⊗[R] W →ₗ[K] D.cuffCoefficient) (hj : Function.Injective j)
    (a b : PGL(Fin 2, K⟦X⟧))
    (readA : ∀ x, j (A.lTensor K x) = cuffHolonomy D.cuffCoefficient
      (cuffMatrixArcPoint (k := K) a).ofConv (j x))
    (readB : ∀ x, j (B.lTensor K x) = cuffHolonomy D.cuffCoefficient
      (cuffMatrixArcPoint (k := K) b).ofConv (j x))
    (constant : ∀ x : HopfAlgebra.jetHopfAlgebra K
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 K) 1,
      (∀ g ∈ cuffMatrixJetPair 1 a b, g.ofConv x = 0) → x = 0)
    (kernel : ∀ (n : ℕ) (g : PGL(Fin 2, AdjoinRoot (Polynomial.X ^ (n + 2) : K[X]))),
      cuffMatrixReduction (k := K) (n + 1) g = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal (cuffMatrixJetPair (n + 2) a b),
        (cuffMatrixJetPoint (n + 2) g).ofConv x = 0) : HasDenseCuffFiber A B K :=
  ⟨C, one, D, hD, _, _, j, hj, cuffPairDense_of_matrixKernels a b constant kernel, readA, readB⟩

/-- In the marked defect model the two specialized transports have no common
fixed vector. -/
theorem HasDenseCuffFiber.fixed_eq_zero {A B : W →ₗ[R] W} {K : Type} [Field K] [Algebra R K]
    (F : HasDenseCuffFiber A B K) (x : K ⊗[R] W)
    (ha : A.lTensor K x = x) (hb : B.lTensor K x = x) : x = 0 := by
  obtain ⟨C, one, D, invariants, a, b, j, hj, dense, readA, readB⟩ := F
  apply hj
  rw [map_zero]
  apply invariants
  exact cuff_mem_fixed_of_dense D.cuffCoefficient dense (x := j x)
    ((readA x).symm.trans (congrArg j ha)) ((readB x).symm.trans (congrArg j hb))

private theorem cuffDifference_fiber_injective (A B : W →ₗ[R] W) (K : Type)
    [Field K] [Algebra R K]
    (h : ∀ x : K ⊗[R] W, A.lTensor K x = x → B.lTensor K x = x → x = 0) :
    Function.Injective (((A - LinearMap.id).prod (B - LinearMap.id)).lTensor K) := by
  let d := (A - LinearMap.id).prod (B - LinearMap.id)
  have commute : (TensorProduct.prodRight R R K W W).toLinearMap.comp (d.lTensor K) =
      (A.lTensor K - LinearMap.id).prod (B.lTensor K - LinearMap.id) := by
    refine TensorProduct.ext' fun c w => ?_
    simp [d, TensorProduct.tmul_sub]
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
  change d.lTensor K x = 0 at hx
  have hz : ((A.lTensor K) x - x, (B.lTensor K) x - x) = 0 := by
    have he := (LinearMap.congr_fun commute x).symm
    simpa only [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply,
      LinearMap.sub_apply, LinearMap.id_apply, hx, map_zero] using he
  exact h x (sub_eq_zero.mp (congrArg Prod.fst hz)) (sub_eq_zero.mp (congrArg Prod.snd hz))

/-- On a finite projective stage, the absence of common fixed vectors over
the algebraic closures of the maximal residue fields gives a single left
inverse of the simultaneous cuff difference over the affine chart itself. -/
theorem cuff_split_of_geometricFibers [Module.Finite R W] [Module.Projective R W]
    (A B : W →ₗ[R] W)
    (h : ∀ (I : Ideal R) [I.IsMaximal], ∀ x : AlgebraicClosure I.ResidueField ⊗[R] W,
      A.lTensor _ x = x → B.lTensor _ x = x → x = 0) :
    ∃ r : W × W →ₗ[R] W, ∀ x, r (A x - x, B x - x) = x := by
  let d := (A - LinearMap.id).prod (B - LinearMap.id)
  suffices split : ∃ r : W × W →ₗ[R] W, r.comp d = LinearMap.id by
    obtain ⟨r, hr⟩ := split
    exact ⟨r, LinearMap.congr_fun hr⟩
  apply d.exists_leftInverse_iff_forall_injective_lTensor_residueField.mpr
  intro I _
  let K := AlgebraicClosure I.ResidueField
  let i := (IsScalarTower.toAlgHom R I.ResidueField K).toLinearMap
  have hi : Function.Injective i := (algebraMap I.ResidueField K).injective
  have hiW := Module.Flat.rTensor_preserves_injective_linearMap (M := W) i hi
  have hd := cuffDifference_fiber_injective A B K (h I)
  have square : (d.lTensor K).comp (i.rTensor W) = (i.rTensor (W × W)).comp
      (d.lTensor I.ResidueField) := by
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  intro x y he
  apply hiW
  apply hd
  exact (LinearMap.congr_fun square x).trans
    ((congrArg (i.rTensor (W × W)) he).trans (LinearMap.congr_fun square y).symm)

/-- The marked defect stage splits after every module test once the geometric
cuff points are dense on each maximal fiber (X 5620–5644). -/
theorem cuff_split_tested_of_markedFibers [Module.Finite R W] [Module.Projective R W]
    (A B : W →ₗ[R] W)
    (F : ∀ (I : Ideal R) [I.IsMaximal], HasDenseCuffFiber A B (AlgebraicClosure I.ResidueField))
    (T : Type) [AddCommGroup T] [Module R T] :
    ∃ s : (T ⊗[R] W) × (T ⊗[R] W) →ₗ[R] (T ⊗[R] W), ∀ x,
      s (A.lTensor T x - x, B.lTensor T x - x) = x := by
  obtain ⟨r, hr⟩ := cuff_split_of_geometricFibers A B fun I _ => (F I).fixed_eq_zero
  exact cuff_split_after_tensor A B r hr T

end ExoticS4.Handles
