import ExoticS4.Paper.Manifold.BundleWinding
import ExoticS4.Paper.Manifold.CoreWinding

/-!
# Independence of the marked core homology classes

The two fiber windings distinguish the meridians of the exchanged pair and
the fixed hole. The B-base winding separates the third generator. Together
with marked generation they give the integral singular first-homology
basis of the actual corner-filled core (X l.569–581).
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

private theorem puncture_mem (a : ℝ) (ha : a = -1 ∨ a = 1 ∨ a = 3) :
    (a : ℂ) ∈ punctures := by
  rcases ha with rfl | rfl | rfl <;> simp [punctures]

private def puncturePhase (a : ℝ) (ha : a = -1 ∨ a = 1 ∨ a = 3) : C(WindingFiber, Circle) :=
  let h (z : WindingFiber) : (z : ℂ) - (a : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (fun he ↦ z.property (he.symm ▸ puncture_mem a ha))
  ⟨fun z ↦ PantsShear.circlePhase ((z : ℂ) - a) (h z),
    (PantsShear.contDiffOn_phase.continuousOn.comp_continuous
      (continuous_subtypeVal.sub continuous_const) h).subtype_mk _⟩

private def fiberTop (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) : WindingFiber :=
  ⟨meridianTop c, by simpa using meridianCircle_notMem hc 0⟩

private def smallFiberCircle (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    Path (fiberTop c hc) (fiberTop c hc) :=
  (meridianCircle c).codRestrict (meridianCircle_notMem hc)

private def fiberTail (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    Path puncturedFiberBase (fiberTop c hc) :=
  (meridianTail c).codRestrict (meridianTail_notMem c)

private theorem fiberMeridian_eq (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    fiberMeridian c hc = basedLoop (fiberTail c hc) (smallFiberCircle c hc) := by
  have hh : ((basedLoop (fiberTail c hc) (smallFiberCircle c hc)).map continuous_subtypeVal) =
      artinMeridian c := by
    have hτ : (fiberTail c hc).map continuous_subtypeVal = meridianTail c :=
      Path.map_codRestrict _ _
    have hδ : (smallFiberCircle c hc).map continuous_subtypeVal = meridianCircle c :=
      Path.map_codRestrict _ _
    simp only [artinMeridian, basedLoop, Path.map_trans, ← Path.map_symm, hτ, hδ]
    rfl
  apply Path.ext
  funext t
  apply Subtype.ext
  exact congrArg (fun p : Path fiberBase fiberBase ↦ p t) ((fiberMeridian_map c hc).trans hh.symm)

private def topDirection : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private theorem smallFiberCircle_own_degree (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    Circle.degree ((smallFiberCircle c hc).map (puncturePhase c hc).continuous) = 1 := by
  let η := (Path.refl topDirection).mul Circle.expLoop
  have he : Circle.degree η = 1 := by
    simp [η, Circle.degree_mul, Circle.degree_expLoop, Circle.degree_refl]
  refine (Circle.degree_congr _ η ?_).trans he
  intro t
  apply Circle.ext
  change PantsShear.phase (meridianCircle c t - (c : ℂ)) =
    ((topDirection * Circle.expLoop t : Circle) : ℂ)
  have h : meridianCircle c t - (c : ℂ) = ((1 / 8 : ℝ) : ℂ) *
      ((topDirection * Circle.expLoop t : Circle) : ℂ) := by
    rw [Circle.coe_mul, Circle.expLoop_apply, Circle.coe_exp]
    change (c : ℂ) + Complex.I / 8 * Complex.exp _ - (c : ℂ) = _
    change (c : ℂ) + Complex.I / 8 * Complex.exp _ - (c : ℂ) =
      ((1 / 8 : ℝ) : ℂ) * (Complex.I * Complex.exp _)
    push_cast
    ring
  rw [h]
  exact PantsShear.phase_pos_mul (by norm_num) _

private theorem puncture_separation (a c : ℝ)
    (ha : a = -1 ∨ a = 1 ∨ a = 3) (hc : c = -1 ∨ c = 1 ∨ c = 3) (hne : a ≠ c) :
    (1 / 8 : ℝ) < ‖(c : ℂ) - (a : ℂ)‖ := by
  rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;> norm_num at *

private theorem smallFiberCircle_other_degree (a c : ℝ)
    (ha : a = -1 ∨ a = 1 ∨ a = 3) (hc : c = -1 ∨ c = 1 ∨ c = 3) (hne : a ≠ c) :
    Circle.degree ((smallFiberCircle c hc).map (puncturePhase a ha).continuous) = 0 := by
  have hab := puncture_separation a c ha hc hne
  let F : C(I × I, ℂ) :=
    ⟨fun x ↦ (c : ℂ) - a + (1 - (x.1 : ℝ)) • (meridianCircle c x.2 - (c : ℂ)),
      by fun_prop⟩
  have hF (x : I × I) : F x ≠ 0 := by
    intro hz
    have he : (c : ℂ) - a = -((1 - (x.1 : ℝ)) • (meridianCircle c x.2 - (c : ℂ))) :=
      eq_neg_of_add_eq_zero_left hz
    rw [he, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr x.1.property.2),
      meridianCircle_radius] at hab
    nlinarith [x.1.property.1]
  have hc₀ : (c : ℂ) - (a : ℂ) ≠ 0 := fun h ↦ by norm_num [h] at hab
  let u := PantsShear.circlePhase ((c : ℂ) - a) hc₀
  refine (Circle.degree_eq_of_homotopy_div_norm _ (Path.refl u) F hF ?_ ?_ ?_).trans
    (Circle.degree_refl u)
  · intro t
    change PantsShear.phase (meridianCircle c t - (a : ℂ)) =
      F (0, t) / (‖F (0, t)‖ : ℂ)
    have h : F (0, t) = meridianCircle c t - (a : ℂ) := by
      change (c : ℂ) - a + (1 - (0 : ℝ)) • (meridianCircle c t - (c : ℂ)) = _
      simp only [sub_zero, one_smul]
      ring
    rw [h]
    rfl
  · intro t
    have h : F (1, t) = (c : ℂ) - a := by
      change (c : ℂ) - a + (1 - (1 : ℝ)) • (meridianCircle c t - (c : ℂ)) = _
      simp
    rw [h]
    rfl
  · intro s
    change _ + _ • (meridianCircle c 0 - (c : ℂ)) =
      _ + _ • (meridianCircle c 1 - (c : ℂ))
    rw [Path.source, Path.target]

private theorem degree_puncturePhase_meridian (a c : ℝ)
    (ha : a = -1 ∨ a = 1 ∨ a = 3) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    Circle.degree ((fiberMeridian c hc).map (puncturePhase a ha).continuous) =
      if a = c then 1 else 0 := by
  rw [fiberMeridian_eq]
  simp only [basedLoop, Path.map_trans, ← Path.map_symm]
  rw [Circle.degree_eq_of_homotopic (Path.Homotopic.trans_assoc _ _ _)]
  have he := Circle.degree_symm_trans_trans ((smallFiberCircle c hc).map
    (puncturePhase a ha).continuous) ((fiberTail c hc).map (puncturePhase a ha).continuous).symm
  rw [Path.symm_symm] at he
  rw [he]
  by_cases h : a = c
  · subst c
    simpa using smallFiberCircle_own_degree a hc
  · simpa [h] using smallFiberCircle_other_degree a c ha hc h

private theorem exchanged_phase_directions (z : WindingFiber) :
    FiberWindingPunctures.phase .exchanged z =
      puncturePhase (-1) (.inl rfl) z * puncturePhase 1 (.inr (.inl rfl)) z := by
  -- Work in the complex plane, where phase divides by the norm.
  apply Circle.ext
  change PantsShear.phase (((z : ℂ) - (-1)) * ((z : ℂ) - 1)) =
    PantsShear.phase ((z : ℂ) - (-1)) * PantsShear.phase ((z : ℂ) - 1)
  simp [PantsShear.phase, Complex.ofReal_mul, mul_div_mul_comm]

private theorem degree_exchanged_phase (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    Circle.degree ((fiberMeridian c hc).map (FiberWindingPunctures.phase .exchanged).continuous) =
      (if c = -1 then 1 else 0) + (if c = 1 then 1 else 0) := by
  let γ := fiberMeridian c hc
  let δ₁ := γ.map (puncturePhase (-1) (.inl rfl)).continuous
  let δ₂ := γ.map (puncturePhase 1 (.inr (.inl rfl))).continuous
  rw [Circle.degree_congr _ (δ₁.mul δ₂) (fun t ↦ exchanged_phase_directions (γ t)),
    Circle.degree_mul]
  change Circle.degree (γ.map (puncturePhase (-1) (.inl rfl)).continuous) +
    Circle.degree (γ.map (puncturePhase 1 (.inr (.inl rfl))).continuous) = _
  rw [degree_puncturePhase_meridian, degree_puncturePhase_meridian]
  rcases hc with rfl | rfl | rfl <;> norm_num

private theorem degree_fixed_phase (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    Circle.degree ((fiberMeridian c hc).map (FiberWindingPunctures.phase .fixed).continuous) =
      if c = 3 then 1 else 0 := by
  change Circle.degree ((fiberMeridian c hc).map (puncturePhase 3 (.inr (.inr rfl))).continuous) = _
  rw [degree_puncturePhase_meridian]
  rcases hc with rfl | rfl | rfl <;> norm_num

private theorem markedFiberMeridian_apply (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) (t : I) :
    markedFiberInCore (fiberMeridian c hc t) =
      ((bundleMeridian c hc).map bundleInclusion.continuous) t := by
  rw [markedFiberInCore_apply]
  rfl

private def fiberWindingH1 (k : FiberWindingPunctures) : OSpaceH1 →+ ℤ :=
  oSpaceWinding (coreFiberWinding k)

private theorem fiberWindingH1_meridian (k : FiberWindingPunctures)
    (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    fiberWindingH1 k (oLoopClass ((bundleMeridian c hc).map bundleInclusion.continuous)) =
      Circle.degree ((fiberMeridian c hc).map k.phase.continuous) := by
  rw [fiberWindingH1, oSpaceWinding_oLoopClass]
  refine (Circle.degree_congr _ _ ?_).trans (degree_coreFiberWinding k (fiberMeridian c hc))
  intro t
  exact congrArg (coreFiberWinding k) (markedFiberMeridian_apply c hc t).symm

/-- The two global fiber winding maps evaluate to the coordinate vectors on
the marked meridians `x` and `y` (X l.569–581). -/
theorem fiberWindingH1_marks :
    fiberWindingH1 .exchanged (oLoopClass oLoopP) = 1 ∧
    fiberWindingH1 .exchanged (oLoopClass oLoopY) = 0 ∧
    fiberWindingH1 .fixed (oLoopClass oLoopP) = 0 ∧
    fiberWindingH1 .fixed (oLoopClass oLoopY) = 1 := by
  change fiberWindingH1 .exchanged
      (oLoopClass ((bundleMeridian (-1) (.inl rfl)).map bundleInclusion.continuous)) = 1 ∧
    fiberWindingH1 .exchanged
      (oLoopClass ((bundleMeridian 3 (.inr (.inr rfl))).map bundleInclusion.continuous)) = 0 ∧
    fiberWindingH1 .fixed
      (oLoopClass ((bundleMeridian (-1) (.inl rfl)).map bundleInclusion.continuous)) = 0 ∧
    fiberWindingH1 .fixed
      (oLoopClass ((bundleMeridian 3 (.inr (.inr rfl))).map bundleInclusion.continuous)) = 1
  simp only [fiberWindingH1_meridian, degree_exchanged_phase, degree_fixed_phase]
  norm_num

/-- The actual three marked classes of Table 1 are integrally independent
(X l.569–581). -/
theorem tableOneCoreClass_injective : Function.Injective tableOneCoreClass := by
  intro m n h
  have hb := congrArg oSpaceBWind h
  simp only [oSpaceBWind_tableOneCoreClass] at hb
  obtain ⟨hxx, hxy, hyx, hyy⟩ := fiberWindingH1_marks
  have hx := congrArg (fiberWindingH1 .exchanged) h
  have hy := congrArg (fiberWindingH1 .fixed) h
  have hx' : m.1 = n.1 := by simpa [tableOneCoreClass, hxx, hxy, hb] using hx
  have hy' : m.2.1 = n.2.1 := by simpa [tableOneCoreClass, hyx, hyy, hb] using hy
  exact Prod.ext hx' (Prod.ext hy' hb)

/-- The basis `x,y,b` of integral singular first homology of the actual
corner-filled core in the order of Table 1 (X l.569–581). -/
def tableOneCoreBasis : (ℤ × ℤ × ℤ) ≃+ OSpaceH1 :=
  AddEquiv.ofBijective tableOneCoreClass ⟨tableOneCoreClass_injective, tableOneCoreClass_surjective⟩

end ExoticS4.KnotBar
