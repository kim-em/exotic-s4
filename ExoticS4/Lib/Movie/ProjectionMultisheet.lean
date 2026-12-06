/-
One common supported perturbation for distinct multisheet configurations
(F l.599–601; Astra GM.3 step 2a).
-/
module

public import ExoticS4.Lib.Movie.ProjectionAtlasAdapters
public import ExoticS4.Lib.Movie.FlagGeneric
public import TauCeti.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Distinct multisheet incidence on a common active projection core

A bounded-degree polynomial interpolates independent values at every tuple of
distinct ambient points of the prescribed size. The polynomial parameter
space is fixed for all tuples, even when their points approach a diagonal.
One common cutoff then permits Sard in that single parameter space.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Function Filter Set TauCeti
open scoped ContDiff Topology NNReal Manifold

variable {X V W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A multilinear coefficient represents a polynomial of bounded degree by
repeating the homogeneous affine coordinate `(1,y)`. -/
abbrev ProjectionPolynomial (V W : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (degree : ℕ) :=
  (ℝ × V) [×degree]→L[ℝ] W

/-- Linear evaluation of a polynomial coefficient at an ambient point. -/
def projectionPolynomialEval {degree : ℕ} (y : V) :
    ProjectionPolynomial V W degree →L[ℝ] W :=
  ContinuousMultilinearMap.apply ℝ (fun _ : Fin degree => ℝ × V) W (fun _ => (1, y))

/-- One fixed polynomial parameter space realizes independent values at
every distinct tuple of size at most `degree + 1`. -/
theorem surjective_projectionPolynomialValues {degree k : ℕ} (hk : k ≤ degree)
    {y : Fin (k + 1) → V} (hy : Injective y) :
    Surjective (fun a : ProjectionPolynomial V W degree =>
      fun i => projectionPolynomialEval (y i) a) := by
  classical
  choose ℓ hℓ using fun (i : Fin (k + 1)) (j : Fin k) =>
    surjective_secantEvaluation (W := ℝ)
      (sub_ne_zero.mpr (hy.ne (Fin.succAbove_ne i j).symm)) 1
  let factor (i : Fin (k + 1)) (j : Fin degree) : ℝ × V →L[ℝ] ℝ :=
    if hj : j.val < k then
      (-(ℓ i ⟨j.val, hj⟩ (y (i.succAbove ⟨j.val, hj⟩)))) •
        ContinuousLinearMap.fst ℝ ℝ V + (ℓ i ⟨j.val, hj⟩).comp (ContinuousLinearMap.snd ℝ ℝ V)
    else ContinuousLinearMap.fst ℝ ℝ V
  have hone (i : Fin (k + 1)) (j : Fin degree) : factor i j (1, y i) = 1 := by
    by_cases hj : j.val < k
    · simpa [factor, hj, map_sub, sub_eq_add_neg, add_comm] using hℓ i ⟨j.val, hj⟩
    · simp [factor, hj]
  have hzero {i l : Fin (k + 1)} (hil : l ≠ i) :
      ∃ j : Fin degree, factor i j (1, y l) = 0 := by
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hil
    exact ⟨Fin.castLE hk j, by simp [factor, show j.val < k from j.isLt, hj]⟩
  let Q (i : Fin (k + 1)) : ProjectionPolynomial V ℝ degree :=
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin degree) ℝ).compContinuousLinearMap (factor i)
  have hQ (i l : Fin (k + 1)) : Q i (fun _ => (1, y l)) = if l = i then 1 else 0 := by
    simp only [Q, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply]
    split_ifs with h
    · subst l
      exact Finset.prod_eq_one fun j _ => hone i j
    · obtain ⟨j, hj⟩ := hzero h
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  intro w
  refine ⟨∑ i, (Q i).smulRight (w i), funext fun l => ?_⟩
  simp [projectionPolynomialEval, hQ]

/-- The difference coefficients relative to sheet zero are independent for
distinct ambient source tracks. -/
def projectionPolynomialDifferenceEval {degree k : ℕ} (y : Fin (k + 1) → V) :
    ProjectionPolynomial V W degree →L[ℝ] (Fin k → W) :=
  ContinuousLinearMap.pi fun i =>
    projectionPolynomialEval (y i.succ) - projectionPolynomialEval (y 0)

/-- The coefficient differential of the distinct-multisheet equation is onto
once the degree can interpolate that many tracks. -/
theorem surjective_projectionPolynomialDifferenceEval {degree k : ℕ} (hk : k ≤ degree)
    {y : Fin (k + 1) → V} (hy : Injective y) :
    Surjective (projectionPolynomialDifferenceEval (W := W) (degree := degree) y) := by
  intro w
  obtain ⟨a, ha⟩ := surjective_projectionPolynomialValues hk hy (Fin.cases 0 w)
  exact ⟨a, funext fun i => by
    simp [projectionPolynomialDifferenceEval, congrFun ha i.succ, congrFun ha 0]⟩

/-- The common compactly supported polynomial displacement. -/
def projectionPolynomialDisplacement {degree : ℕ}
    (lift : W →L[ℝ] V) (b : ℝ × V → ℝ) (z : ℝ × V) :
    ProjectionPolynomial V W degree →L[ℝ] V :=
  b z • (lift.comp (projectionPolynomialEval z.2))

/-- Joint coefficient regularity is obtained by viewing evaluation as a
smooth operator-valued map in the space-time variable. -/
theorem contDiff_projectionPolynomialDisplacement {degree : ℕ} (lift : W →L[ℝ] V)
    {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (projectionPolynomialDisplacement (degree := degree) lift b) := by
  let R := ProjectionPolynomial V W degree
  let eval := (ContinuousLinearMap.id ℝ R).flipMultilinear
  have harg : ContDiff ℝ ∞ (fun z : ℝ × V => fun _ : Fin degree => ((1 : ℝ), z.2)) :=
    contDiff_pi.mpr fun _ => contDiff_const.prodMk contDiff_snd
  have heval : ContDiff ℝ ∞ (fun z : ℝ × V =>
      projectionPolynomialEval (degree := degree) (W := W) z.2) :=
    (show (fun z : ℝ × V => projectionPolynomialEval (degree := degree) (W := W) z.2) =
      fun z => eval (fun _ => (1, z.2)) from rfl).symm ▸ eval.contDiff.comp harg
  exact hb.smul (contDiff_const.clm_comp heval)

/-- The polynomial operator is supported in the same region as the cutoff. -/
theorem tsupport_projectionPolynomialDisplacement {degree : ℕ} (lift : W →L[ℝ] V)
    (b : ℝ × V → ℝ) :
    tsupport (projectionPolynomialDisplacement (degree := degree) lift b) ⊆ tsupport b :=
  tsupport_smul_subset_left b _

/-- The projected differences of an actual displaced family in common-time
source coordinates. Each sheet can use a different source chart. -/
def multisheetDifference {k : ℕ} (π : V →L[ℝ] W) (e : Fin (k + 1) → ℝ × X → V)
    (u : ℝ × V → V) (q : ℝ × (Fin (k + 1) → X)) : Fin k → W :=
  let p := fun j => e j (q.1, q.2 j)
  let sheet := fun j => π (p j + u (q.1, p j))
  fun i => sheet i.succ - sheet 0

/-- The actual incidence equation after adding the common polynomial
displacement to the embedded sheets. -/
def projectionPolynomialIncidence {degree k : ℕ}
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (e : Fin (k + 1) → ℝ × X → V)
    (b : ℝ × V → ℝ) (q : (ℝ × (Fin (k + 1) → X)) × ProjectionPolynomial V W degree) :
    Fin k → W :=
  multisheetDifference π e (fun z => projectionPolynomialDisplacement lift b z q.2) q.1

/-- The incidence equation is jointly smooth in the source configuration
and polynomial coefficient. -/
theorem contDiff_projectionPolynomialIncidence {degree k : ℕ}
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) {e : Fin (k + 1) → ℝ × X → V}
    (he : ∀ j, ContDiff ℝ ∞ (e j)) {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (projectionPolynomialIncidence (degree := degree) π lift e b) := by
  let R := ProjectionPolynomial V W degree
  let src (j : Fin (k + 1)) (q : (ℝ × (Fin (k + 1) → X)) × R) :=
    e j (q.1.1, q.1.2 j)
  have hsrc (j : Fin (k + 1)) : ContDiff ℝ ∞ (src j) :=
    let read : (Fin (k + 1) → X) →L[ℝ] X := ContinuousLinearMap.proj j
    (he j).comp (contDiff_fst.fst.prodMk (read.contDiff.comp contDiff_fst.snd))
  let sheet (j : Fin (k + 1)) (q : (ℝ × (Fin (k + 1) → X)) × R) :=
    π (src j q + projectionPolynomialDisplacement lift b (q.1.1, src j q) q.2)
  have hsheet (j : Fin (k + 1)) : ContDiff ℝ ∞ (sheet j) :=
    π.contDiff.comp ((hsrc j).add
      (((contDiff_projectionPolynomialDisplacement lift hb).comp
        (contDiff_fst.fst.prodMk (hsrc j))).clm_apply contDiff_snd))
  exact contDiff_pi.mpr fun i => (hsheet i.succ).sub (hsheet 0)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- On the plateau, the affine coefficient dependence is evaluation on the
actual ambient sheet values. -/
theorem projectionPolynomialIncidence_plateau {degree k : ℕ}
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hπ : Function.RightInverse lift π)
    (e : Fin (k + 1) → ℝ × X → V) (b : ℝ × V → ℝ)
    (q : ℝ × (Fin (k + 1) → X))
    (hplateau : ∀ j, b (q.1, e j (q.1, q.2 j)) = 1) (a : ProjectionPolynomial V W degree) :
    projectionPolynomialIncidence π lift e b (q, a) =
      (fun i : Fin k => π (e i.succ (q.1, q.2 i.succ)) - π (e 0 (q.1, q.2 0))) +
        projectionPolynomialDifferenceEval (fun j => e j (q.1, q.2 j)) a := by
  ext i
  have hLift : ∀ w, π (lift w) = w := hπ
  simp only [projectionPolynomialIncidence, multisheetDifference, projectionPolynomialDisplacement,
    hplateau, one_smul,
    map_add, ContinuousLinearMap.comp_apply, hLift, Pi.add_apply,
    projectionPolynomialDifferenceEval,
    ContinuousLinearMap.pi_apply, sub_apply]
  abel

/-- Universal transversality of distinct multisheet incidence for one fixed
finite-dimensional coefficient space, without a lower separation bound. -/
theorem surjective_fderiv_projectionPolynomialIncidence {degree k : ℕ} (hk : k ≤ degree)
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hπ : Function.RightInverse lift π)
    {e : Fin (k + 1) → ℝ × X → V} (he : ∀ j, ContDiff ℝ ∞ (e j))
    {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b) (q : ℝ × (Fin (k + 1) → X))
    (hplateau : ∀ j, b (q.1, e j (q.1, q.2 j)) = 1)
    (hdistinct : Injective (fun j => e j (q.1, q.2 j))) (a : ProjectionPolynomial V W degree) :
    Surjective (fderiv ℝ (projectionPolynomialIncidence π lift e b) (q, a)) := by
  let A := projectionPolynomialDifferenceEval (W := W) (degree := degree)
    (fun j => e j (q.1, q.2 j))
  let base := fun i : Fin k => π (e i.succ (q.1, q.2 i.succ)) - π (e 0 (q.1, q.2 0))
  have hslice := fderiv_slice_right
    ((contDiff_projectionPolynomialIncidence π lift he hb).differentiable (by simp) (q, a))
  have heq : (fun t => projectionPolynomialIncidence π lift e b (q, t)) =
      fun t => base + A t :=
    funext (projectionPolynomialIncidence_plateau π lift hπ e b q hplateau)
  rw [heq, ((A.hasFDerivAt (x := a)).const_add base).fderiv] at hslice
  have hA : Surjective A := surjective_projectionPolynomialDifferenceEval hk hdistinct
  apply Surjective.of_comp (g := ContinuousLinearMap.inr ℝ
    (ℝ × (Fin (k + 1) → X)) (ProjectionPolynomial V W degree))
  rw [← ContinuousLinearMap.coe_comp, ← hslice]
  exact hA

section Atlas

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- One generic polynomial coefficient works simultaneously on a countable
atlas of distinct configurations. The number of participating sheets may
vary between chart indices, bounded by the common degree plus one. -/
theorem dense_forall_regular_projectionPolynomialIncidence
    {ι : Type*} [Countable ι] {degree : ℕ} (k : ι → ℕ) (hk : ∀ i, k i ≤ degree)
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hπ : RightInverse lift π)
    (e : ∀ i, Fin (k i + 1) → ℝ × X → V) (he : ∀ i j, ContDiff ℝ ∞ (e i j))
    {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b)
    (Q : ∀ i, Set (ℝ × (Fin (k i + 1) → X)))
    (hplateau : ∀ i q, q ∈ Q i → ∀ j, b (q.1, e i j (q.1, q.2 j)) = 1)
    (hdistinct : ∀ i q, q ∈ Q i → Injective (fun j => e i j (q.1, q.2 j))) :
    Dense {a : ProjectionPolynomial V W degree |
      ∀ i, IsRegularParameterOn (projectionPolynomialIncidence π lift (e i) b)
        (Q i ×ˢ univ) 0 a} := by
  borelize (ProjectionPolynomial V W degree)
  exact MeasureTheory.Measure.dense_of_ae (μ := MeasureTheory.Measure.addHaar)
    (MeasureTheory.ae_all_iff.2 fun i => ae_isRegularParameterOn
      MeasureTheory.Measure.addHaar (n := ∞)
      (fun _ _ _ => (contDiff_projectionPolynomialIncidence π lift (he i) hb).contDiffAt)
      (fun z hz _ => surjective_fderiv_projectionPolynomialIncidence (hk i) π lift hπ
        (he i) hb z.1 (hplateau i z.1 hz.1) (hdistinct i z.1 hz.1) z.2)
      (by simp))

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- An arbitrarily small supported polynomial displacement can be chosen from
any dense coefficient set, with a simultaneous Lipschitz and joint `C^5`
bound (F l.587–601). -/
theorem exists_small_projectionPolynomialDisplacement_of_dense {degree : ℕ}
    (lift : W →L[ℝ] V) {b : ℝ × V → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbC : HasCompactSupport b) {S : Set (ProjectionPolynomial V W degree)} (hS : Dense S)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ a ∈ S, let u := fun z => projectionPolynomialDisplacement lift b z a
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ tsupport b ∧
      (∃ L < min ε 1, LipschitzWith L u) ∧
      (∀ n ≤ 5, ∀ z, ‖iteratedFDeriv ℝ n u z‖ < ε) := by
  let P := projectionPolynomialDisplacement (degree := degree) lift b
  have hP : ContDiff ℝ ∞ P := contDiff_projectionPolynomialDisplacement lift hb
  have hSupp : tsupport P ⊆ tsupport b := tsupport_projectionPolynomialDisplacement lift b
  have hPC : HasCompactSupport P := hbC.isCompact.of_isClosed_subset isClosed_closure hSupp
  obtain ⟨B, hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hPC hP (by simp)
  obtain ⟨C, _, hC⟩ := HasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff hPC
    (n := 5) (hP.of_le (by simp))
  have hnear5 : ∀ᶠ a : ProjectionPolynomial V W degree in 𝓝 0, ‖a‖ * C < ε :=
    (continuous_norm.mul_const C).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε))
  have hnear : ∀ᶠ a : ProjectionPolynomial V W degree in 𝓝 0, ‖a‖₊ * B < min ε 1 :=
    (continuous_nnNorm.mul_const B).continuousAt.eventually
      (gt_mem_nhds (by simpa using lt_min hε zero_lt_one))
  obtain ⟨a, ⟨ha, ha5⟩, haS⟩ :=
    ((hnear.and hnear5).and_frequently (mem_closure_iff_frequently.mp (hS 0))).exists
  let eval := ContinuousLinearMap.apply ℝ V a
  let u := eval ∘ P
  have hN : ‖eval‖ ≤ ‖a‖ :=
    eval.opNorm_le_bound (norm_nonneg a) fun l => (l.le_opNorm a).trans_eq (mul_comm _ _)
  have hlip : LipschitzWith (‖a‖₊ * B) u :=
    (eval.lipschitzWith.comp hB).weaken
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity))
  have huSupp : tsupport u ⊆ tsupport P :=
    closure_mono fun z hz => Function.mem_support.mpr fun hPz =>
      (Function.mem_support.mp hz) (by simp [u, hPz])
  have hu5 : ∀ n ≤ 5, ∀ z, ‖iteratedFDeriv ℝ n u z‖ < ε := fun n hn z => by
    rw [eval.iteratedFDeriv_comp_left (hP.contDiffAt (x := z)) (by simp)]
    exact (eval.norm_compContinuousMultilinearMap_le _).trans_lt
      ((mul_le_mul hN (hC n hn z) (norm_nonneg _) (norm_nonneg _)).trans_lt ha5)
  exact ⟨a, haS, eval.contDiff.comp hP,
    hPC.isCompact.of_isClosed_subset isClosed_closure huSupp,
    huSupp.trans hSupp, ⟨_, ha, hlip⟩, hu5⟩

/-- One actual arbitrarily small supported perturbation makes the projected
difference regular on all the specified distinct chart configurations in the
common active core. Degree four handles two, three, four and five sheets at once
(F l.599–601). -/
theorem exists_supportedProjectionMultisheetPerturbation
    {ι : Type*} [Countable ι] {degree : ℕ} (k : ι → ℕ) (hk : ∀ i, k i ≤ degree)
    (π : V →L[ℝ] W) (hπ : Surjective π)
    (e : ∀ i, Fin (k i + 1) → ℝ × X → V) (he : ∀ i j, ContDiff ℝ ∞ (e i j))
    {U : Set V} (hU : IsOpen U) {K : Set (ℝ × V)} (hK : IsCompact K)
    (hKU : K ⊆ Ioo 0 1 ×ˢ U) (Q : ∀ i, Set (ℝ × (Fin (k i + 1) → X)))
    (htrack : ∀ i q, q ∈ Q i → ∀ j, (q.1, e i j (q.1, q.2 j)) ∈ K)
    (hdistinct : ∀ i q, q ∈ Q i → Injective (fun j => e i j (q.1, q.2 j)))
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ u : ℝ × V → V, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      tsupport u ⊆ Ioo 0 1 ×ˢ U ∧
      (∃ L < min ε 1, LipschitzWith L u) ∧
      (∀ n ≤ 5, ∀ z, ‖iteratedFDeriv ℝ n u z‖ < ε) ∧
      ∀ i q, q ∈ Q i → multisheetDifference π (e i) u q = 0 →
        Surjective (fderiv ℝ (multisheetDifference π (e i) u) q) := by
  obtain ⟨b, hb, -, hbOne, hbC, hbS⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one (isOpen_Ioo.prod hU) hKU
  let lift := projectionLift π hπ
  have hLift := projectionLift_rightInverse π hπ
  have hdense := dense_forall_regular_projectionPolynomialIncidence k hk π lift hLift e he hb Q
    (fun i q hq j => (hbOne _ (htrack i q hq j)).self_of_nhds) hdistinct
  obtain ⟨a, hreg, hu, huC, huS, hlip, hu5⟩ :=
    exists_small_projectionPolynomialDisplacement_of_dense lift hb hbC hdense hε
  let u := fun z => projectionPolynomialDisplacement lift b z a
  refine ⟨u, hu, huC, huS.trans hbS, hlip, hu5, fun i q hq hzero => ?_⟩
  have hslice := fderiv_slice_left
    ((contDiff_projectionPolynomialIncidence π lift (he i) hb).differentiable (by simp) (q, a))
  have hEq : (fun x => projectionPolynomialIncidence π lift (e i) b (x, a)) =
      multisheetDifference π (e i) u := rfl
  simpa only [← hslice, hEq] using
    (isRegularParameterOn_iff.mp (hreg i)) q ⟨hq, mem_univ a⟩ hzero

/-- Applied to an actual embedded family, the same polynomial displacement
preserves the entire source. The charts serve only to specify the configurations
where the projected difference is required to be regular (F l.599–601). -/
theorem exists_supportedProjectionMultisheetPerturbation_embeddedFamily
    {ι : Type*} [Countable ι] {degree : ℕ} (k : ι → ℕ) (hk : ∀ i, k i ≤ degree)
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    (A : ℝ → M → V) (hA : ∀ s, Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (A s))
    (c : ∀ i, Fin (k i + 1) → X → M)
    (he : ∀ i j, ContDiff ℝ ∞ (fun z : ℝ × X => A z.1 (c i j z.2)))
    (π : V →L[ℝ] W) (hπ : Surjective π)
    {U : Set V} (hU : IsOpen U) {K : Set (ℝ × V)} (hK : IsCompact K)
    (hKU : K ⊆ Ioo 0 1 ×ˢ U) (Q : ∀ i, Set (ℝ × (Fin (k i + 1) → X)))
    (htrack : ∀ i q, q ∈ Q i → ∀ j, (q.1, A q.1 (c i j (q.2 j))) ∈ K)
    (hdistinct : ∀ i q, q ∈ Q i → Injective (fun j => c i j (q.2 j))) :
    ∃ u : ℝ × V → V, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      tsupport u ⊆ Ioo 0 1 ×ˢ U ∧
      (∀ s, Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (fun x => A s x + u (s, A s x))) ∧
      ∀ i q, q ∈ Q i →
        multisheetDifference π (fun j z => A z.1 (c i j z.2)) u q = 0 →
          Surjective (fderiv ℝ (multisheetDifference π (fun j z => A z.1 (c i j z.2)) u) q) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨u, hu, huC, huS, ⟨L, hL, huL⟩, _, hreg⟩ :=
    exists_supportedProjectionMultisheetPerturbation k hk π hπ
      (fun i j z => A z.1 (c i j z.2)) he hU hK hKU Q htrack
      (fun i q hq => ((hA q.1).isEmbedding.injective).comp (hdistinct i q hq))
      (ε := 1) zero_lt_one
  let zeroSheet : ℝ × X → V := fun _ => 0
  let P : SupportedDoubleSheetPerturbation π zeroSheet zeroSheet ∅ U :=
    ⟨u, hu, huC, huS, L, huL, hL.trans_le (min_le_right _ 1), fun _ h => h.elim⟩
  exact ⟨u, hu, huC, huS, fun s => P.embedded_map (hA s) s, hreg⟩

end Atlas

/-- In the surface projection flag, incidence of five or more distinct sheets
cannot be transverse: the domain has dimension `1 + 2(k+1)` and the target
has dimension `3k` (F l.599–601; Astra GM.3 step 2a). -/
theorem FlagFamily.not_isRegularMultiple_of_four_le {M : Type*}
    [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    (A : FlagFamily M) {k : ℕ} (hk : 4 ≤ k) (q : A.multiple (k + 1)) :
    ¬ A.IsRegularMultiple q := by
  intro h
  let L := fderiv ℝ (A.multipleDifference q.val.2)
    (q.val.1, fun i => chartAt FlagSourcePlane (q.val.2 i) (q.val.2 i))
  have hdim := LinearMap.finrank_le_finrank_of_surjective (f := L.toLinearMap)
    (show Surjective L from h)
  simp only [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod, Module.finrank_self,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id]
    at hdim
  omega

end ExoticS4.Movie
