/-
Parameter-relative cut selection at a fixed boundary level (F l.698–701).
-/
module

public import ExoticS4.Lib.Movie.ActualCutBands
public import ExoticS4.Lib.Movie.HeightProductGerm

/-!
# Choosing relative cuts without shifting the boundary level

For a smooth family of carried sheets the spatial regularity condition is open
on a compact reference carrier. Relative transversality gives admissible cut
functions at each parameter, with the same prescribed level on the protected
collar. Compact parameters require only finitely many such functions.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric TauCeti
open scoped Manifold ContDiff Topology

section Stability

variable {D G P E H M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] {J : ModelWithCorners ℝ D G}
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ D] [IsManifold J ∞ P] [IsManifold I ∞ M] in
/-- Keeping the parameter in the output reduces regularity of the augmented
map to regularity in the spatial directions of its fiber. -/
private theorem regularPoint_preserve_parameter {f : P × M → ℝ}
    (hf : ContMDiff (J.prod I) 𝓘(ℝ, ℝ) ∞ f) (p : P) (x : M) :
    IsRegularPoint (J.prod I) (J.prod 𝓘(ℝ, ℝ)) (fun z => (z.1, f z)) (p, x) ↔
      IsRegularPoint I 𝓘(ℝ, ℝ) (fun y => f (p, y)) x := by
  let L : (D × E) →L[ℝ] ℝ := mfderiv (J.prod I) 𝓘(ℝ, ℝ) f (p, x)
  have hdiff := (hf (p, x)).mdifferentiableAt (by simp)
  have hfiber :
      mfderiv I 𝓘(ℝ, ℝ) (fun y => f (p, y)) x =
        L.comp (ContinuousLinearMap.inr ℝ D E) := by
    rw [show (fun y => f (p, y)) = f ∘ (fun y => (p, y)) from rfl,
      mfderiv_comp x hdiff (mdifferentiableAt_const.prodMk mdifferentiableAt_id),
      mfderiv_prod_right]
    rfl
  rw [isRegularPoint_iff, isRegularPoint_iff, hfiber,
    mfderiv_prodMk mdifferentiableAt_fst hdiff, mfderiv_fst]
  change Function.Surjective (fun v : D × E => (v.1, L v)) ↔
    Function.Surjective (fun v : E => L (0, v))
  constructor
  · intro h y
    obtain ⟨⟨a, b⟩, hab⟩ := h (0, y)
    have ha : a = 0 := congrArg Prod.fst hab
    exact ⟨b, by simpa only [ha] using congrArg Prod.snd hab⟩
  · intro h y
    obtain ⟨b, hb⟩ := h (y.2 - L (y.1, 0))
    exact ⟨(y.1, b), Prod.ext rfl (by
      have he : (y.1, b) = (y.1, 0) + (0, b) := by simp
      change L (y.1, b) = y.2
      change L (0, b) = y.2 - L (y.1, 0) at hb
      rw [he, map_add, hb, add_comm, sub_add_cancel])⟩

/-- F l.698–700: one cut function that is regular at a parameter on a compact
reference carrier works for a whole open neighborhood of that parameter. -/
theorem isOpen_regularSpatialCut (f : P × M → ℝ)
    (hf : ContMDiff (J.prod I) 𝓘(ℝ, ℝ) ∞ f) {K : Set M} (hK : IsCompact K) (a : ℝ) :
    IsOpen {p : P | ∀ x ∈ K, f (p, x) = a →
      IsRegularPoint I 𝓘(ℝ, ℝ) (fun y => f (p, y)) x} := by
  have hopen := (isOpen_ne_fun hf.continuous (continuous_const (y := a))).union
    (isOpen_setOf_isRegularPoint (contMDiff_fst.prodMk hf) (by simp))
  simpa only [mem_union, mem_ofPred_eq, or_iff_not_imp_left, not_not,
    regularPoint_preserve_parameter hf] using isOpen_compact_uniform hK hopen

end Stability

/-- F l.698–700: ambient regularity at the prescribed level survives sufficiently
small perturbations on the compact ambient manifold. -/
theorem isOpen_prescribedRegularParameters {X : ClosedSmooth4}
    (height cutoff : X → ℝ) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) (a : ℝ) :
    IsOpen {u : ℝ | IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) (fun x => height x + cutoff x * u) a} := by
  let f : ℝ × X → ℝ := fun z => height z.2 + cutoff z.2 * z.1
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ f :=
    (hh.comp contMDiff_snd).add ((hc.comp contMDiff_snd).mul contMDiff_fst)
  simpa only [f, isRegularValue_iff, mem_univ, true_implies] using
    isOpen_regularSpatialCut f hf (isCompact_univ : IsCompact (univ : Set X)) a

section Prescribed

variable {D G P E H M B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] {J : ModelWithCorners ℝ D G}
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M]
  [TopologicalSpace B] {X : ClosedSmooth4}

/-- F l.698–701: keep a prescribed boundary level in a compact parameter family.
For each parameter choose an arbitrarily small smooth cutoff perturbation
regular on the ambient manifold and the continued sheet. Finite selection
then retains these same *ambient cut functions* over neighborhoods of the
parameters. The protected cutoff-zero region is fixed, with initial regularity
where the sheet meets it. The original balls are assumed off the base level
throughout the parameter set. -/
theorem exists_prescribed_relativeCutCover
    (height cutoff : X → ℝ) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) (hcutoff : ∀ x, 0 ≤ cutoff x)
    (a : ℝ) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height a)
    (sheet : P × M → X) (hsheet : ContMDiff (J.prod I) (𝓡 4) ∞ sheet)
    (balls : P × B → X) (hballs : Continuous balls)
    {K : Set M} (hK : IsCompact K) {L : Set B} (hL : IsCompact L)
    {T : Set P} (hT : IsCompact T)
    (hprotected : ∀ p ∈ T, ∀ x, cutoff (sheet (p, x)) = 0 → height (sheet (p, x)) = a →
      IsRegularPoint I 𝓘(ℝ, ℝ) (fun y => height (sheet (p, y))) x)
    (hclear : ∀ p ∈ T, ∀ x ∈ L, height (balls (p, x)) ≠ a)
    {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset ℝ, (∀ u ∈ S, ‖u‖ < r ∧
      IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) (fun x => height x + cutoff x * u) a ∧
      EqOn (fun x => height x + cutoff x * u) height {x | cutoff x = 0}) ∧
      ∀ p ∈ T, ∃ u ∈ S, ∃ V : Set P, IsOpen V ∧ p ∈ V ∧ ∀ q ∈ V,
        (∀ x ∈ K, height (sheet (q, x)) + cutoff (sheet (q, x)) * u = a →
          IsRegularPoint I 𝓘(ℝ, ℝ)
            (fun y => height (sheet (q, y)) + cutoff (sheet (q, y)) * u) x) ∧
        ∀ x ∈ L, height (balls (q, x)) + cutoff (balls (q, x)) * u ≠ a := by
  let family : ℝ × X → ℝ := fun z => height z.2 + cutoff z.2 * z.1
  have hfamily : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ family :=
    (hh.comp contMDiff_snd).add ((hc.comp contMDiff_snd).mul contMDiff_fst)
  let Ambient := {u : ℝ | IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) (fun x => family (u, x)) a}
  have hAmbient : IsOpen Ambient := isOpen_prescribedRegularParameters height cutoff hh hc a
  have hzero : 0 ∈ Ambient := by
    simpa only [Ambient, family, mem_ofPred_eq, mul_zero, add_zero] using ha
  let Admissible := {u : ℝ | ‖u‖ < r ∧ u ∈ Ambient}
  let Good (u : ℝ) : Set P := {p |
    (∀ x ∈ K, family (u, sheet (p, x)) = a →
      IsRegularPoint I 𝓘(ℝ, ℝ) (fun y => family (u, sheet (p, y))) x) ∧
    ∀ x ∈ L, family (u, balls (p, x)) ≠ a}
  have hGood (u : ℝ) : IsOpen (Good u) :=
    (isOpen_regularSpatialCut (fun z => family (u, sheet z))
      (hfamily.comp (contMDiff_const.prodMk hsheet)) hK a).inter
      (isOpen_compact_uniform hL
        (isOpen_ne_fun (hfamily.continuous.comp (continuous_const.prodMk hballs)) continuous_const))
  have hex (p : P) (hp : p ∈ T) : ∃ u : Admissible, p ∈ Good u.val := by
    let ι : M → X := fun x => sheet (p, x)
    have hι : ContMDiff I (𝓡 4) ∞ ι := hsheet.comp (contMDiff_const.prodMk contMDiff_id)
    let Clear := {u : ℝ | ∀ x ∈ L, family (u, balls (p, x)) ≠ a}
    have hClear : IsOpen Clear :=
      isOpen_compact_uniform hL (isOpen_ne_fun (hfamily.continuous.comp
        (continuous_fst.prodMk (hballs.comp (continuous_const.prodMk continuous_snd))))
        continuous_const)
    have hClear₀ : 0 ∈ Clear := by
      simpa only [Clear, family, mem_ofPred_eq, mul_zero, add_zero] using hclear p hp
    have hdense := dense_relativeRegularCuts (fun x => height (ι x) - a) (cutoff ∘ ι)
      ((hh.comp hι).sub contMDiff_const) (hc.comp hι) (fun x => hcutoff (ι x))
      (fun x hx hz => by
        rw [isRegularPoint_iff_surjective_mvfderiv, mvfderiv_sub_const]
        exact isRegularPoint_iff_surjective_mvfderiv.mp
          (hprotected p hp x hx (sub_eq_zero.mp hz)))
    obtain ⟨u, hu, ⟨hur, huA⟩, hub⟩ := hdense.exists_mem_open
      ((isOpen_ball.inter hAmbient).inter hClear) ⟨0, ⟨mem_ball_self hr, hzero⟩, hClear₀⟩
    refine ⟨⟨u, mem_ball_zero_iff.mp hur, huA⟩, ?_, hub⟩
    intro x _ hx
    have he : (fun y => height (ι y) - a + cutoff (ι y) * u) =
        (fun y => family (u, sheet (p, y)) - a) :=
      funext fun y => sub_add_eq_add_sub _ _ _
    have hreg := hu.isRegularPoint (show height (ι x) - a + cutoff (ι x) * u = 0 by
      rw [sub_add_eq_add_sub]; exact sub_eq_zero.mpr hx)
    rw [isRegularPoint_iff_surjective_mvfderiv] at hreg
    simp only [Function.comp_apply] at hreg
    rw [he, mvfderiv_sub_const] at hreg
    exact isRegularPoint_iff_surjective_mvfderiv.mpr hreg
  classical
  obtain ⟨s, hs⟩ := hT.elim_finite_subcover (fun u : Admissible => Good u.val)
    (fun u => hGood u.val) (fun p hp => mem_iUnion.mpr (hex p hp))
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨v.property.1, v.property.2, fun x hx => by
      simp only [show cutoff x = 0 from hx, zero_mul, add_zero]⟩
  · intro p hp
    obtain ⟨u, hu, hpGood⟩ := mem_iUnion₂.mp (hs hp)
    exact ⟨u.val, Finset.mem_image_of_mem _ hu, Good u.val, hGood u.val, hpGood, fun _ hq => hq⟩

/-- F l.698–701: a compact family of embedded sheets with full height-product
germs at the fixed contacts admits a finite prescribed-level cut cover.
The height, carrier and ordered framing use the same spatial slice at
every contact. The input balls are already clear of the base level. -/
theorem exists_prescribed_relativeCutCover_of_heightProduct
    (height cutoff : X → ℝ) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cutoff) (hcutoff : ∀ x, 0 ≤ cutoff x)
    (a : ℝ) (ha : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) height a)
    (sheet : P × M → X) (hsheet : ContMDiff (J.prod I) (𝓡 4) ∞ sheet)
    (balls : P × B → X) (hballs : Continuous balls)
    {K : Set M} (hK : IsCompact K) {L : Set B} (hL : IsCompact L)
    {T : Set P} (hT : IsCompact T)
    (hι : ∀ p ∈ T, Manifold.IsSmoothEmbedding I (𝓡 4) ∞ (fun x => sheet (p, x)))
    (framing : P → X → E2)
    (hproduct : ∀ p ∈ T, ∀ x, cutoff (sheet (p, x)) = 0 → height (sheet (p, x)) = a →
      HasHeightProductGerm height (range fun y => sheet (p, y)) (framing p) (sheet (p, x)))
    (hclear : ∀ p ∈ T, ∀ x ∈ L, height (balls (p, x)) ≠ a)
    {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset ℝ, (∀ u ∈ S, ‖u‖ < r ∧
      IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) (fun x => height x + cutoff x * u) a ∧
      EqOn (fun x => height x + cutoff x * u) height {x | cutoff x = 0}) ∧
      ∀ p ∈ T, ∃ u ∈ S, ∃ V : Set P, IsOpen V ∧ p ∈ V ∧ ∀ q ∈ V,
        (∀ x ∈ K, height (sheet (q, x)) + cutoff (sheet (q, x)) * u = a →
          IsRegularPoint I 𝓘(ℝ, ℝ)
            (fun y => height (sheet (q, y)) + cutoff (sheet (q, y)) * u) x) ∧
        ∀ x ∈ L, height (balls (q, x)) + cutoff (balls (q, x)) * u ≠ a :=
  exists_prescribed_relativeCutCover height cutoff hh hc hcutoff a ha sheet hsheet balls hballs
    hK hL hT (fun p hp x hc₀ ha₀ =>
      (hproduct p hp x hc₀ ha₀).isRegularPoint_comp (hι p hp) hh) hclear hr

end Prescribed

end ExoticS4.Movie
