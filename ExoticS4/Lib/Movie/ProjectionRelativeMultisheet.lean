/-
Relative multisheet transversality with protected sheets (F l.587–601, S8 l.140–144).
-/
module

public import ExoticS4.Lib.Movie.ProjectionMultisheet
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Regular projected incidence with active and protected sheets

The projected differences involving active sheets can be prescribed by the
polynomial coefficient. The remaining rows are controlled by the actual
derivative of the protected subconfiguration.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open ContinuousLinearMap Filter Function Set TauCeti
open scoped ContDiff Manifold Topology NNReal

variable {X V W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem hasFDerivAt_projectedDisplacedSheet_of_cutoff_eq_zero {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {degree : ℕ}
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) {b : ℝ × V → ℝ}
    (hb : ContDiff ℝ ∞ b) (hb₀ : ∀ z, 0 ≤ b z)
    {τ : Y → ℝ} {e : Y → V} {q : Y}
    (hτ : DifferentiableAt ℝ τ q) (he : DifferentiableAt ℝ e q)
    (hzero : b (τ q, e q) = 0) (a : ProjectionPolynomial V W degree) :
    HasFDerivAt
      (fun z : Y × ProjectionPolynomial V W degree =>
        π (e z.1 + projectionPolynomialDisplacement lift b (τ z.1, e z.1) z.2))
      ((fderiv ℝ (fun x => π (e x)) q).comp (fst ℝ Y (ProjectionPolynomial V W degree)))
      (q, a) := by
  let R := ProjectionPolynomial V W degree
  let track : Y × R → ℝ × V := fun z => (τ z.1, e z.1)
  have htrack : DifferentiableAt ℝ track (q, a) :=
    (hτ.comp (q, a) differentiableAt_fst).prodMk (he.comp (q, a) differentiableAt_fst)
  have hbMin : IsLocalMin b (τ q, e q) :=
    Filter.Eventually.of_forall fun z => hzero ▸ hb₀ z
  have hDb : HasFDerivAt b (0 : (ℝ × V) →L[ℝ] ℝ) (τ q, e q) := by
    have h := (hb.differentiable (by simp) (τ q, e q)).hasFDerivAt
    exact (hbMin.hasFDerivAt_eq_zero h) ▸ h
  have hWeight : HasFDerivAt (fun z => b (track z)) (0 : (Y × R) →L[ℝ] ℝ) (q, a) := by
    simpa only [zero_comp, Function.comp_def] using hDb.comp (q, a) htrack.hasFDerivAt
  let d : Y × R → V :=
    fun z => projectionPolynomialDisplacement lift (fun _ => 1) (track z) z.2
  have hd : DifferentiableAt ℝ d (q, a) :=
    (((contDiff_projectionPolynomialDisplacement lift contDiff_const).differentiable
      (by simp) _).comp (q, a) htrack).clm_apply differentiableAt_snd
  have hDisp : HasFDerivAt
      (fun z : Y × R => projectionPolynomialDisplacement lift b (track z) z.2)
      (0 : (Y × R) →L[ℝ] V) (q, a) := by
    simpa [d, track, projectionPolynomialDisplacement, hzero, Pi.smul_def'] using
      hWeight.smul hd.hasFDerivAt
  have hBase := he.hasFDerivAt.comp (q, a) (hasFDerivAt_fst (𝕜 := ℝ))
  have hπe : HasFDerivAt (fun x => π (e x)) (π.comp (fderiv ℝ e q)) q :=
    π.hasFDerivAt.comp q he.hasFDerivAt
  rw [hπe.fderiv]
  simpa only [add_zero, ContinuousLinearMap.comp_assoc, Function.comp_def, Pi.add_apply] using
    π.hasFDerivAt.comp (q, a) (hBase.add hDisp)

section Incidence

variable {degree k : ℕ}

private def coefficientDifference (y : Fin (k + 1) → V) (weight : Fin (k + 1) → ℝ) :
    ProjectionPolynomial V W degree →L[ℝ] (Fin k → W) :=
  pi fun i => weight i.succ • projectionPolynomialEval (y i.succ) -
    weight 0 • projectionPolynomialEval (y 0)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem projectionPolynomialIncidence_eq_add_coefficientDifference
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hπ : RightInverse lift π)
    (e : Fin (k + 1) → ℝ × X → V) (b : ℝ × V → ℝ)
    (q : ℝ × (Fin (k + 1) → X)) (a : ProjectionPolynomial V W degree) :
    projectionPolynomialIncidence π lift e b (q, a) =
      multisheetDifference π e 0 q +
      coefficientDifference (fun j => e j (q.1, q.2 j)) (fun j => b (q.1, e j (q.1, q.2 j))) a := by
  ext i
  have hLift : ∀ w, π (lift w) = w := hπ
  simp only [projectionPolynomialIncidence, multisheetDifference, projectionPolynomialDisplacement,
    coefficientDifference, pi_apply, Pi.add_apply, sub_apply, smul_apply, map_add, map_smul,
    ContinuousLinearMap.comp_apply, hLift, Pi.zero_apply, add_zero]
  abel

/-- At a configuration, only the equations among zero-cutoff sheets have to be
regular before the perturbation. If such a non-anchor sheet participates, the
anchor is chosen among the zero-cutoff sheets. When all non-anchor sheets are
active, the coefficient already controls every difference.

The zero cutoff also has zero first derivative there, so the criterion uses
the actual protected equations even at a boundary of the support
(F l.587–601, S8 l.140–144). -/
theorem surjective_fderiv_projectionPolynomialIncidence_of_protected
    (hk : k ≤ degree) (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hπ : RightInverse lift π)
    {e : Fin (k + 1) → ℝ × X → V} (he : ∀ j, ContDiff ℝ ∞ (e j))
    {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b) (hb₀ : ∀ z, 0 ≤ b z)
    (q : ℝ × (Fin (k + 1) → X)) (a : ProjectionPolynomial V W degree)
    (hdistinct : Injective (fun j => e j (q.1, q.2 j)))
    (hanchor : ∀ i : Fin k, b (q.1, e i.succ (q.1, q.2 i.succ)) = 0 →
      b (q.1, e 0 (q.1, q.2 0)) = 0)
    (hprotected : ∀ w : Fin k → W, ∃ v : ℝ × (Fin (k + 1) → X),
      ∀ i : Fin k, b (q.1, e i.succ (q.1, q.2 i.succ)) = 0 →
        fderiv ℝ (multisheetDifference π e 0) q v i = w i) :
    Surjective (fderiv ℝ (projectionPolynomialIncidence π lift e b) (q, a)) := by
  let Y := ℝ × (Fin (k + 1) → X)
  let R := ProjectionPolynomial V W degree
  let y (j : Fin (k + 1)) (x : Y) := e j (x.1, x.2 j)
  let weight (j : Fin (k + 1)) := b (q.1, y j q)
  let base : Y → Fin k → W := multisheetDifference π e 0
  let F : Y × R → Fin k → W := projectionPolynomialIncidence π lift e b
  let D := fderiv ℝ F (q, a)
  let D₀ := fderiv ℝ base q
  have hy (j) : ContDiff ℝ ∞ (y j) :=
    let read : (Fin (k + 1) → X) →L[ℝ] X := proj j
    (he j).comp (contDiff_fst.prodMk (read.contDiff.comp contDiff_snd))
  have hbase : ContDiff ℝ ∞ base := contDiff_pi.mpr fun i => by
    simpa [base, multisheetDifference, y, Function.comp_def] using
      (π.contDiff.comp (hy i.succ)).sub (π.contDiff.comp (hy 0))
  have hF := (contDiff_projectionPolynomialIncidence π lift he hb).differentiable
    (by simp) (q, a)
  have hRow (i : Fin k) (hi : weight i.succ = 0) (v : Y × R) :
      D v i = D₀ v.1 i := by
    have hSheet (j : Fin (k + 1)) (hj : weight j = 0) :=
      hasFDerivAt_projectedDisplacedSheet_of_cutoff_eq_zero π lift hb hb₀
        differentiableAt_fst ((hy j).differentiable (by simp) q) hj a
    have hPair := (hSheet i.succ hi).sub (hSheet 0 (hanchor i hi))
    have hPair₀ : HasFDerivAt (fun x => base x i)
        (fderiv ℝ (fun x => π (y i.succ x)) q - fderiv ℝ (fun x => π (y 0 x)) q) q := by
      simpa [base, multisheetDifference, y, Function.comp_def, Pi.sub_def] using
        (((π.contDiff.comp (hy i.succ)).differentiable (by simp) q).hasFDerivAt).sub
          (((π.contDiff.comp (hy 0)).differentiable (by simp) q).hasFDerivAt)
    let read : (Fin k → W) →L[ℝ] W := proj i
    have hLeft := read.hasFDerivAt.comp (q, a) hF.hasFDerivAt
    have hRight := read.hasFDerivAt.comp q ((hbase.differentiable (by simp) q).hasFDerivAt)
    have hl := congrArg (fun L : Y × R →L[ℝ] W => L v) (hLeft.unique hPair)
    have hr := congrArg (fun L : Y →L[ℝ] W => L v.1) (hRight.unique hPair₀)
    exact hl.trans hr.symm
  let A : R →L[ℝ] (Fin k → W) := coefficientDifference (fun j => y j q) weight
  have hCoeff (c : R) : D (0, c) = A c := by
    have hAffine : (fun x : R => F (q, x)) = fun x => base q + A x :=
      funext (projectionPolynomialIncidence_eq_add_coefficientDifference π lift hπ e b q)
    have hSlice := fderiv_slice_right hF
    rw [hAffine, (A.hasFDerivAt.const_add (base q)).fderiv] at hSlice
    exact congrArg (fun L : R →L[ℝ] (Fin k → W) => L c) hSlice.symm
  intro w
  obtain ⟨v, hv⟩ := hprotected w
  let deficit := w - D (v, 0)
  let values : Fin (k + 1) → W := Fin.cases 0 (fun i => (weight i.succ)⁻¹ • deficit i)
  obtain ⟨c, hc⟩ := surjective_projectionPolynomialValues hk hdistinct values
  have hc' (j : Fin (k + 1)) : projectionPolynomialEval (y j q) c = values j := congrFun hc j
  have hValue (i : Fin k) : A c i = weight i.succ • (weight i.succ)⁻¹ • deficit i := by
    simp [A, coefficientDifference, values, hc']
  have hFill : A c = deficit := funext fun i => by
    by_cases hi : weight i.succ = 0
    · rw [hValue, hi, zero_smul]
      change 0 = w i - D (v, 0) i
      rw [hRow i hi, hv i hi, sub_self]
    · exact (hValue i).trans (smul_inv_smul₀ hi _)
  have hSum : D (v, c) = D (v, 0) + D (0, c) := by
    rw [← map_add]
    simp
  refine ⟨(v, c), ?_⟩
  change D (v, c) = w
  rw [hSum, hCoeff, hFill]
  simp [deficit]

end Incidence

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- One coefficient makes the actual distinct-sheet projection equation regular
jointly across a countable atlas of active, mixed and entirely protected
configurations. The protected rank tests are required only at zeros of the
protected differences (F l.587–601, S8 l.140–144). -/
theorem dense_forall_regular_projectionPolynomialIncidence_of_protected
    {ι : Type*} [Countable ι] {degree : ℕ} (k : ι → ℕ) (hk : ∀ i, k i ≤ degree)
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hπ : RightInverse lift π)
    (e : ∀ i, Fin (k i + 1) → ℝ × X → V) (he : ∀ i j, ContDiff ℝ ∞ (e i j))
    {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b) (hb₀ : ∀ z, 0 ≤ b z)
    (Q : ∀ i, Set (ℝ × (Fin (k i + 1) → X)))
    (hdistinct : ∀ i q, q ∈ Q i → Injective (fun j => e i j (q.1, q.2 j)))
    (hanchor : ∀ i q, q ∈ Q i → ∀ j : Fin (k i),
      b (q.1, e i j.succ (q.1, q.2 j.succ)) = 0 → b (q.1, e i 0 (q.1, q.2 0)) = 0)
    (hprotected : ∀ i q, q ∈ Q i →
      (∀ j : Fin (k i), b (q.1, e i j.succ (q.1, q.2 j.succ)) = 0 →
        multisheetDifference π (e i) 0 q j = 0) →
      ∀ w : Fin (k i) → W, ∃ v : ℝ × (Fin (k i + 1) → X),
        ∀ j : Fin (k i), b (q.1, e i j.succ (q.1, q.2 j.succ)) = 0 →
          fderiv ℝ (multisheetDifference π (e i) 0) q v j = w j) :
    Dense {a : ProjectionPolynomial V W degree |
      ∀ i, IsRegularParameterOn (projectionPolynomialIncidence π lift (e i) b)
        (Q i ×ˢ univ) 0 a} := by
  borelize (ProjectionPolynomial V W degree)
  apply MeasureTheory.Measure.dense_of_ae (μ := MeasureTheory.Measure.addHaar)
  refine MeasureTheory.ae_all_iff.2 fun i => ae_isRegularParameterOn
    MeasureTheory.Measure.addHaar (n := ∞)
    (fun _ _ _ => (contDiff_projectionPolynomialIncidence π lift (he i) hb).contDiffAt)
    (fun z hz hzero => ?_) (by simp)
  have hprotectedZero (j : Fin (k i)) (hj : b (z.1.1, e i j.succ (z.1.1, z.1.2 j.succ)) = 0) :
      multisheetDifference π (e i) 0 z.1 j = 0 := by
    rw [projectionPolynomialIncidence_eq_add_coefficientDifference π lift hπ] at hzero
    simpa [coefficientDifference, hj, hanchor i z.1 hz.1 j hj] using congrFun hzero j
  exact surjective_fderiv_projectionPolynomialIncidence_of_protected (hk i) π lift hπ
    (he i) hb hb₀ z.1 z.2 (hdistinct i z.1 hz.1) (hanchor i z.1 hz.1)
    (hprotected i z.1 hz.1 hprotectedZero)

/-- A common cutoff and a regular protected subconfiguration suffice for a
single arbitrarily small relative ambient perturbation on the entire atlas.
The Lipschitz and `C^5` bounds hold simultaneously (F l.587–601). -/
theorem exists_supportedProjectionMultisheetPerturbation_of_protected
    {ι : Type*} [Countable ι] {degree : ℕ} (k : ι → ℕ) (hk : ∀ i, k i ≤ degree)
    (π : V →L[ℝ] W) (hπ : Surjective π)
    (e : ∀ i, Fin (k i + 1) → ℝ × X → V) (he : ∀ i j, ContDiff ℝ ∞ (e i j))
    {U : Set V} {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b) (hb₀ : ∀ z, 0 ≤ b z)
    (hbC : HasCompactSupport b) (hbS : tsupport b ⊆ Ioo 0 1 ×ˢ U)
    (Q : ∀ i, Set (ℝ × (Fin (k i + 1) → X)))
    (hdistinct : ∀ i q, q ∈ Q i → Injective (fun j => e i j (q.1, q.2 j)))
    (hanchor : ∀ i q, q ∈ Q i → ∀ j : Fin (k i),
      b (q.1, e i j.succ (q.1, q.2 j.succ)) = 0 → b (q.1, e i 0 (q.1, q.2 0)) = 0)
    (hprotected : ∀ i q, q ∈ Q i →
      (∀ j : Fin (k i), b (q.1, e i j.succ (q.1, q.2 j.succ)) = 0 →
        multisheetDifference π (e i) 0 q j = 0) →
      ∀ w : Fin (k i) → W, ∃ v : ℝ × (Fin (k i + 1) → X),
        ∀ j : Fin (k i), b (q.1, e i j.succ (q.1, q.2 j.succ)) = 0 →
          fderiv ℝ (multisheetDifference π (e i) 0) q v j = w j)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ u : ℝ × V → V, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      tsupport u ⊆ Ioo 0 1 ×ˢ U ∧
      (∃ L < min ε 1, LipschitzWith L u) ∧
      (∀ n ≤ 5, ∀ z, ‖iteratedFDeriv ℝ n u z‖ < ε) ∧
      (∀ s, ∃ φ : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, ⇑φ = fun v => v + u (s, v)) ∧
      ∀ i q, q ∈ Q i → multisheetDifference π (e i) u q = 0 →
        Surjective (fderiv ℝ (multisheetDifference π (e i) u) q) := by
  let lift := projectionLift π hπ
  have hdense := dense_forall_regular_projectionPolynomialIncidence_of_protected k hk π lift
    (projectionLift_rightInverse π hπ) e he hb hb₀ Q hdistinct hanchor hprotected
  obtain ⟨a, ha, hu, huC, huS, ⟨L, hL, huL⟩, hu5⟩ :=
    exists_small_projectionPolynomialDisplacement_of_dense lift hb hbC hdense hε
  let u := fun z => projectionPolynomialDisplacement lift b z a
  let zeroSheet : ℝ × X → V := fun _ => 0
  let P : SupportedDoubleSheetPerturbation π zeroSheet zeroSheet ∅ U :=
    ⟨u, hu, huC, huS.trans hbS, L, huL, hL.trans_le (min_le_right _ 1), fun _ h => h.elim⟩
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  refine ⟨u, hu, huC, huS.trans hbS, ⟨L, hL, huL⟩, hu5,
    fun s => ⟨P.diffeomorph s, funext (P.diffeomorph_apply s)⟩, fun i q hq hz => ?_⟩
  have hSlice := fderiv_slice_left
    ((contDiff_projectionPolynomialIncidence π lift (he i) hb).differentiable (by simp) (q, a))
  have hEq : (fun x => projectionPolynomialIncidence π lift (e i) b (x, a)) =
      multisheetDifference π (e i) u := rfl
  simpa only [← hSlice, hEq] using
    (isRegularParameterOn_iff.mp (ha i)) q ⟨hq, mem_univ a⟩ hz

section ProductCollars

open scoped Topology

local notation "π₀" => ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ

private theorem projection_apply (x : FlagAmbientSpace) : π₀ x = x.1 := rfl

private theorem fderiv_multisheetDifference_fixed_time {k : ℕ}
    {e : Fin (k + 1) → ℝ × FlagSourcePlane → FlagAmbientSpace}
    (he : ∀ j, ContDiff ℝ ∞ (e j)) (q : ℝ × (Fin (k + 1) → FlagSourcePlane))
    (v : Fin (k + 1) → FlagSourcePlane) (i : Fin k) :
    fderiv ℝ (multisheetDifference π₀ e 0) q (0, v) i =
      fderiv ℝ (fun x => (e i.succ (q.1, x)).1) (q.2 i.succ) (v i.succ) -
        fderiv ℝ (fun x => (e 0 (q.1, x)).1) (q.2 0) (v 0) := by
  let P (j : Fin (k + 1)) (x : FlagSourcePlane) := (e j (q.1, x)).1
  have hP (j : Fin (k + 1)) : DifferentiableAt ℝ (P j) (q.2 j) :=
    ((contDiff_fst.comp (he j)).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) _
  have hRow (j : Fin (k + 1)) :
      ContDiff ℝ ∞ (fun x : ℝ × (Fin (k + 1) → FlagSourcePlane) =>
        (e j (x.1, x.2 j)).1) :=
    (contDiff_fst.comp (he j)).comp (contDiff_fst.prodMk
      ((proj j : (Fin (k + 1) → FlagSourcePlane) →L[ℝ] FlagSourcePlane).contDiff.comp contDiff_snd))
  have hF : ContDiff ℝ ∞ (multisheetDifference π₀ e 0) := contDiff_pi.mpr fun j => by
    simpa only [multisheetDifference, Pi.zero_apply, add_zero, projection_apply] using
      (hRow j.succ).sub (hRow 0)
  have hs := fderiv_slice_right (hF.differentiable (by simp) q)
  have hPartial (j : Fin (k + 1)) :
      HasFDerivAt (fun x : Fin (k + 1) → FlagSourcePlane => P j (x j))
        ((fderiv ℝ (P j) (q.2 j)).comp (proj j)) q.2 := by
    let read : (Fin (k + 1) → FlagSourcePlane) →L[ℝ] FlagSourcePlane := proj j
    simpa only [Function.comp_def, read, proj_apply] using
      (hP j).hasFDerivAt.comp q.2 (read.hasFDerivAt (x := q.2))
  have hD : HasFDerivAt (fun x => multisheetDifference π₀ e 0 (q.1, x))
      (pi fun j => (fderiv ℝ (P j.succ) (q.2 j.succ)).comp (proj j.succ) -
        (fderiv ℝ (P 0) (q.2 0)).comp (proj 0)) q.2 :=
    hasFDerivAt_pi.mpr fun j => by
      simpa only [multisheetDifference, Pi.zero_apply, add_zero, projection_apply, Pi.sub_def, P]
        using (hPartial j.succ).sub (hPartial 0)
  have h := congrArg (fun L : (Fin (k + 1) → FlagSourcePlane) →L[ℝ]
    (Fin k → FlagProjectionSpace) => L v i) (hs.symm.trans hD.fderiv)
  exact h

/-- Height on a T8 product germ has the product-coordinate differential.
This holds for every protected strand, independently of its projected
crossings (F l.589–598). -/
theorem fderiv_height_of_product_germ {f : FlagSourcePlane → FlagProjectionSpace}
    {x : FlagSourcePlane} {c : ℝ → FlagSourcePlane}
    (h : f =ᶠ[𝓝 x] fun y => ((c y.1).1, (c y.1).2, y.2)) :
    fderiv ℝ (fun y => (f y).2.2) x = snd ℝ ℝ ℝ :=
  let heq : (fun y => (f y).2.2) =ᶠ[𝓝 x] Prod.snd :=
    h.mono fun _ hy => congrArg (fun z : FlagProjectionSpace => z.2.2) hy
  heq.fderiv_eq.trans (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fderiv

private theorem fderiv_product_projection {f : FlagSourcePlane → FlagProjectionSpace}
    {x a : FlagSourcePlane} {c : ℝ → FlagSourcePlane}
    (h : f =ᶠ[𝓝 x] fun y => ((c y.1).1, (c y.1).2, y.2))
    (h₁ : HasDerivAt (fun t => (c t).1) a.1 x.1)
    (h₂ : HasDerivAt (fun t => (c t).2) a.2 x.1)
    (v : FlagSourcePlane) :
    fderiv ℝ f x v = (v.1 * a.1, v.1 * a.2, v.2) := by
  let dh₁ := h₁.comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  let dh₂ := h₂.comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  let dh := dh₁.prodMk (dh₂.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := x)))
  rw [(dh.congr_of_eventuallyEq h).fderiv]
  change (a.1 * v.1, a.2 * v.1, v.2) = _
  simp only [mul_comm]

/-- The protected rank test of #453 follows from regular planar crossings in
height-product source coordinates (F l.587–601, T8). At a common projected
point there is at most one protected non-anchor strand. Its planar tangent
and the anchor tangent span the still plane. The height direction in the
product gives the third independent variation, all at fixed outer time. -/
theorem protectedRows_surjective_of_productCrossings {k : ℕ}
    {e : Fin (k + 1) → ℝ × FlagSourcePlane → FlagAmbientSpace}
    (he : ∀ j, ContDiff ℝ ∞ (e j))
    (q : ℝ × (Fin (k + 1) → FlagSourcePlane)) {isProtected : Fin k → Prop}
    (hUnique : ∀ i j, isProtected i → isProtected j → i = j)
    (hCrossing : ∀ i, isProtected i →
      ∃ (c₀ c₁ : ℝ → FlagSourcePlane) (a₀ a₁ : FlagSourcePlane),
        ((fun x => (e 0 (q.1, x)).1) =ᶠ[𝓝 (q.2 0)]
          fun y => ((c₀ y.1).1, (c₀ y.1).2, y.2)) ∧
        ((fun x => (e i.succ (q.1, x)).1) =ᶠ[𝓝 (q.2 i.succ)]
          fun y => ((c₁ y.1).1, (c₁ y.1).2, y.2)) ∧
        HasDerivAt (fun t => (c₀ t).1) a₀.1 (q.2 0).1 ∧
        HasDerivAt (fun t => (c₀ t).2) a₀.2 (q.2 0).1 ∧
        HasDerivAt (fun t => (c₁ t).1) a₁.1 (q.2 i.succ).1 ∧
        HasDerivAt (fun t => (c₁ t).2) a₁.2 (q.2 i.succ).1 ∧
        a₀.1 * a₁.2 - a₀.2 * a₁.1 ≠ 0)
    (w : Fin k → FlagProjectionSpace) :
    ∃ v : ℝ × (Fin (k + 1) → FlagSourcePlane),
      ∀ i, isProtected i → fderiv ℝ (multisheetDifference π₀ e 0) q v i = w i := by
  classical
  by_cases h : ∃ i, isProtected i
  · obtain ⟨i, hi⟩ := h
    obtain ⟨c₀, c₁, a₀, a₁, hg₀, hg₁, h₁₀, h₂₀, h₁₁, h₂₁, hdet⟩ := hCrossing i hi
    let det := a₀.1 * a₁.2 - a₀.2 * a₁.1
    let u := (a₁.1 * (w i).2.1 - a₁.2 * (w i).1) / det
    let v := (a₀.1 * (w i).2.1 - a₀.2 * (w i).1) / det
    let V : Fin (k + 1) → FlagSourcePlane :=
      fun j => if j = 0 then (u, 0) else if j = i.succ then (v, (w i).2.2) else 0
    refine ⟨(0, V), fun j hj => ?_⟩
    have hjEq := hUnique j i hj hi
    subst j
    rw [fderiv_multisheetDifference_fixed_time he]
    rw [fderiv_product_projection hg₀ h₁₀ h₂₀, fderiv_product_projection hg₁ h₁₁ h₂₁]
    simp only [V, Fin.succ_ne_zero, ite_false, ite_true, Prod.mk_sub_mk, sub_zero]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    all_goals dsimp [u, v, det]; field_simp [hdet]; ring
  · exact ⟨0, fun i hi => (h ⟨i, hi⟩).elim⟩

/-- Two height-product ribbons, displaced only in the omitted-depth direction.
In the full ambient coordinates their normal equations are spatial.
Their planar strands coincide in the chosen reading flag (F l.589–598, T8). -/
def parallelProductRibbon (j : Fin 2) (z : ℝ × FlagSourcePlane) : FlagAmbientSpace :=
  ((z.2.1, 0, z.2.2), (j.val : ℝ))

/-- A fixed product collar can contain a zero of the projection differences
with deficient rank. The two ribbon sources are separated at this zero by
their different depths (F l.589–598, T8). -/
theorem parallelProductRibbon_nonregular :
    Injective (fun j => parallelProductRibbon j 0) ∧
    multisheetDifference (k := 1) π₀ parallelProductRibbon 0 0 = 0 ∧
    ¬ Surjective (fderiv ℝ (multisheetDifference (k := 1) π₀ parallelProductRibbon 0) 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun _ _ h => Fin.ext (Nat.cast_injective (R := ℝ) (congrArg Prod.snd h))
  · ext i <;> simp [multisheetDifference, parallelProductRibbon]
  · let F := multisheetDifference (k := 1) π₀ parallelProductRibbon 0
    let read : (Fin 1 → FlagProjectionSpace) →L[ℝ] ℝ :=
      ((fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))).comp (proj 0)
    have hF : DifferentiableAt ℝ F 0 := differentiableAt_pi.mpr fun i => by
      have h (j : Fin 2) : DifferentiableAt ℝ
          (fun z : ℝ × (Fin 2 → FlagSourcePlane) => ((z.2 j).1, (0 : ℝ), (z.2 j).2))
          0 := by fun_prop
      simpa only [F, multisheetDifference, parallelProductRibbon, Pi.zero_apply, add_zero,
        projection_apply, Pi.sub_def] using (h i.succ).sub (h 0)
    have hzero : (fun z => read (F z)) = fun _ => 0 := by
      funext z
      simp [F, read, multisheetDifference, parallelProductRibbon]
    have hd := (read.hasFDerivAt.comp 0 hF.hasFDerivAt).fderiv
    rw [Function.comp_def, hzero, fderiv_fun_const, Pi.zero_apply] at hd
    intro hs
    obtain ⟨v, hv⟩ := hs (fun _ => (0, 1, 0))
    have h := congrArg (fun L : (ℝ × (Fin 2 → FlagSourcePlane)) →L[ℝ] ℝ => L v) hd
    have hv' : fderiv ℝ F 0 v = fun _ => (0, 1, 0) := hv
    change 0 = (fderiv ℝ F 0 v 0).2.1 at h
    rw [hv'] at h
    exact zero_ne_one h

end ProductCollars

end ExoticS4.Movie
