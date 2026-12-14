/- The exact-height framed comparison for a split birth (F l.582–598, 1272–1279). -/
module

public import ExoticS4.Lib.Movie.SphericalCobordismAssembly
public import ExoticS4.Lib.Movie.TraceSubdivision

/-!
# Normal-fibre heights of a split birth

Changing the ordered defining equation quadratically in the second normal
coordinate preserves the sheet and its normal differential. The change can be
supported away from the two regular cuts and the stationary exterior. The
nearby normal fibres distinguish this germ from the fixed cup at the original
movie height.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SphericalCobordism

open Filter Set Metric Gl2.Tangle SmoothSphericalCrossings
open scoped ContDiff Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Ambient" => SlabSpace E3

/-- Change the first defining coordinate by a supported quadratic term in the
second defining coordinate (F l.583–598). -/
@[no_expose] def perturbBirthNormal (b : ℝ) (T : SurfaceData Ambient) : SurfaceData Ambient :=
  ⟨T.carrier, fun x =>
    T.f x - (SplitBirth.criticalValueCutoff b x * (T.f x 1) ^ 2) • EuclideanSpace.single 0 1⟩

@[simp] theorem perturbBirthNormal_carrier (b : ℝ) (T : SurfaceData Ambient) :
    (perturbBirthNormal b T).carrier = T.carrier := by
  unfold perturbBirthNormal
  rfl

/-- The cutoff perturbation is smooth wherever the original equation is
smooth (F l.583–598). -/
theorem perturbBirthNormal_contDiffAt (b : ℝ) (T : SurfaceData Ambient) (x : Ambient)
    (hx : ContDiffAt ℝ ∞ T.f x) : ContDiffAt ℝ ∞ (perturbBirthNormal b T).f x :=
  hx.sub (((SplitBirth.criticalValueCutoff_contDiff b).contDiffAt.mul
    (((EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).contDiff.contDiffAt.comp x hx).pow 2)).smul
      contDiffAt_const)

/-- The perturbed equation has exactly the original zero set (F l.583–598). -/
theorem perturbBirthNormal_eq_zero_iff (b : ℝ) (T : SurfaceData Ambient) (x : Ambient) :
    (perturbBirthNormal b T).f x = 0 ↔ T.f x = 0 := by
  constructor
  · intro h
    have h₁ : T.f x 1 = 0 := by
      simpa [perturbBirthNormal, EuclideanSpace.single] using congrArg (fun n : E2 => n 1) h
    simpa [perturbBirthNormal, h₁] using h
  · intro h
    simp [perturbBirthNormal, h]

/-- At every zero the full first derivative of the ordered equation is
preserved (F l.596–598, 1276–1279). -/
theorem perturbBirthNormal_hasFDerivAt (b : ℝ) (T : SurfaceData Ambient) (x : Ambient)
    {D : Ambient →L[ℝ] E2} (hD : HasFDerivAt T.f D x) (hx : T.f x = 0) :
    HasFDerivAt (perturbBirthNormal b T).f D x := by
  let π : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hsecond : HasFDerivAt (fun y => T.f y 1) (π.comp D) x :=
    π.hasFDerivAt.comp x hD
  have hsquare : HasFDerivAt (𝕜 := ℝ) (fun y => (T.f y 1) ^ 2) 0 x := by
    simpa [hx] using hsecond.pow 2
  have hterm : HasFDerivAt (𝕜 := ℝ)
      (fun y => SplitBirth.criticalValueCutoff b y * (T.f y 1) ^ 2) 0 x := by
    change HasFDerivAt (SplitBirth.criticalValueCutoff b * fun y => (T.f y 1) ^ 2) 0 x
    have hB : DifferentiableAt ℝ (SplitBirth.criticalValueCutoff b) x :=
      (SplitBirth.criticalValueCutoff_contDiff b).contDiffAt.differentiableAt (by simp)
    simpa [hx] using hB.hasFDerivAt.mul hsquare
  change HasFDerivAt
    (T.f - fun y =>
      (SplitBirth.criticalValueCutoff b y * (T.f y 1) ^ 2) • EuclideanSpace.single 0 1) D x
  simpa using hD.sub (hterm.smul_const (EuclideanSpace.single 0 1 : E2))

/-- The defining maps coincide throughout both regular end bands and on the
half-plane of the stationary exterior (F l.582–598). -/
theorem perturbBirthNormal_agrees (b : ℝ) (T : SurfaceData Ambient) :
    AgreeOn (perturbBirthNormal b T) T
      {x | (1 / 2 : ℝ) < |x.1| ∨ x.2 0 < b + 1} := by
  intro x hx
  have hzero := SplitBirth.criticalValueCutoff_eq_zero (hx.imp le_of_lt le_of_lt)
  exact ⟨Iff.rfl, by simp [perturbBirthNormal, hzero]⟩

/-- Cutting the modified trace into either adjoining regular band preserves
the whole germ, including at the cuts (F l.582–598, 692–700). -/
theorem perturbBirthNormal_sameGerm_on_levels (b : ℝ) (T : SurfaceData Ambient)
    {levels : Set ℝ} (hlevels : ∀ s ∈ levels, (1 / 2 : ℝ) < |s|) :
    (traceOn (perturbBirthNormal b T) levels).SameGerm (traceOn T levels) := by
  refine ⟨rfl, eventually_nhdsSet_iff_forall.mpr ?_⟩
  intro x hx
  have hOpen : IsOpen {y : Ambient | (1 / 2 : ℝ) < |y.1|} :=
    isOpen_lt continuous_const continuous_fst.abs
  have hNear : ∀ᶠ y in 𝓝 x, (1 / 2 : ℝ) < |y.1| :=
    hOpen.mem_nhds (hlevels x.1 hx.2)
  exact hNear.mono fun y hy => (perturbBirthNormal_agrees b T y (Or.inl hy)).2

/-- The normal line through the minimum at the critical height (F l.583–598). -/
private def depthLine (b z : ℝ) : Ambient :=
  (0, EuclideanSpace.single 0 (b + 3) + EuclideanSpace.single 2 z)

private theorem depthLine_coordinates (b z : ℝ) :
    SplitBirth.coordinates b (depthLine b z) = (0, (0, 0), z) := by
  simp [SplitBirth.coordinates, depthLine, EuclideanSpace.single]

/-- The placed template used by GM.2 cannot identify the quadratic
perturbation with its fixed ordered equation at the original height, even
locally at the birth. The carrier is identical and
`perturbBirthNormal_agrees` gives the comparison on both adjoining regular
bands and on the stationary exterior. A placed Morse graph can retain the
varying normal-fibre critical values through its normal coordinate change
(F l.582–598, 1272–1279). -/
theorem splitBirthBandTrace_no_height_preserving_normal_comparison
    {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
    (hK : ∀ v, IsVertexSquare L p v (K v))
    (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
    {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type) :
    let b := Classical.choose (SplitBirth.exists_exterior_bound L p hK)
    let T := splitBirthBandTrace hK hdisj P k
    let c := SplitBirth.diskGraph b 0
    ∀ φ : Ambient → Ambient, ContinuousAt φ c → φ c = c →
      (∀ᶠ x in 𝓝 c, (φ x).1 = x.1) →
      ¬ ∀ᶠ x in 𝓝 c, (perturbBirthNormal b T).f (φ x) = T.f x := by
  intro b T c φ hφ hc hheight hnormal
  have hline₀ : depthLine b 0 = c := by
    apply Prod.ext
    · simp [depthLine, c, SplitBirth.diskGraph, MorseModel.height]
    · apply PiLp.ext
      intro i
      fin_cases i <;> simp [depthLine, c, SplitBirth.diskGraph, EuclideanSpace.single]
  have hT (x : Ambient) (hx : b + 1 < x.2 0) :
      T.f x = MorseModel.normal .birth (SplitBirth.coordinates b x) :=
    (SplitBirth.continuation_core L p b x hx).2
  have hline₁ (z : ℝ) : (depthLine b z).2 0 = b + 3 := by
    simp [depthLine, EuclideanSpace.single]
  have hc₁ : c.2 0 = b + 3 := hline₀ ▸ hline₁ 0
  have hφ₁ : ContinuousAt (fun x => (φ x).2 0) c :=
    ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).continuous.continuousAt.comp
      continuous_snd.continuousAt).comp hφ
  have hball : ∀ᶠ x in 𝓝 c, dist ((φ x).2 0) (b + 3) < 1 := by
    apply hφ₁.tendsto.eventually
      (show ball (b + 3) 1 ∈ 𝓝 ((φ c).2 0) from by
        rw [hc, hc₁]
        exact ball_mem_nhds _ (by norm_num))
  have hline : ContinuousAt (depthLine b) 0 := by
    apply Continuous.continuousAt
    refine continuous_const.prodMk (continuous_const.add ?_)
    change Continuous (fun z : ℝ => WithLp.toLp 2 (Pi.single (2 : Fin 3) z : Fin 3 → ℝ))
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    by_cases hi : i = 2
    · subst i
      simp only [Pi.single_eq_same]
      exact continuous_id
    · simpa [Pi.single_eq_of_ne hi] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have hlim : Tendsto (depthLine b) (𝓝 0) (𝓝 c) := hline₀ ▸ hline.tendsto
  have hev := hlim.eventually (hheight.and (hnormal.and hball))
  obtain ⟨z, ⟨ht, hn, hb⟩, hz⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] (0 : ℝ), z ∈ ({0} : Set ℝ)ᶜ)).exists
  let w := φ (depthLine b z)
  have hw : b + 1 < w.2 0 := by
    have h := neg_lt_of_abs_lt (show |w.2 0 - (b + 3)| < 1 by simpa [Real.dist_eq, w] using hb)
    linarith
  have ht₀ : w.1 = 0 := ht
  have hs : T.f (depthLine b z) = MorseModel.normal .birth (0, (0, 0), z) := by
    rw [hT _ (by rw [hline₁]; linarith), depthLine_coordinates]
  have hβ : SplitBirth.criticalValueCutoff b w = 1 :=
    SplitBirth.criticalValueCutoff_eq_one (by norm_num [ht₀]) (le_of_lt hb)
  have heq : (perturbBirthNormal b T).f w =
      MorseModel.curvedBirthNormal (SplitBirth.coordinates b w) := by
    apply PiLp.ext
    intro i
    fin_cases i <;>
      simp [perturbBirthNormal, hβ, hT w hw, MorseModel.normal,
        MorseModel.curvedBirthNormal, EuclideanSpace.single]
  change (perturbBirthNormal b T).f w = T.f (depthLine b z) at hn
  rw [hs, heq] at hn
  have hdepth : w.2 2 = z := by
    simpa [MorseModel.curvedBirthNormal, MorseModel.normal, SplitBirth.coordinates] using
      congrArg (fun n : E2 => n 1) hn
  exact MorseModel.curvedBirthNormal_obstruction _ _ z (by simpa using hz)
    (by simpa [SplitBirth.coordinates, ht₀, hdepth] using hn)

/-- At the GM.2 split birth a height-preserving placement identifying the two
minima cannot identify the two full trace germs (F l.582–598, 1272–1279). -/
theorem splitBirthBandTrace_not_sameGerm_of_height_preserving
    {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
    (hK : ∀ v, IsVertexSquare L p v (K v))
    (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
    {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type) :
    let b := Classical.choose (SplitBirth.exists_exterior_bound L p hK)
    let T := splitBirthBandTrace hK hdisj P k
    let c := SplitBirth.diskGraph b 0
    ∀ φ : Ambient ≃ₜ Ambient, φ c = c → (∀ x, (φ x).1 = x.1) →
      ¬ (T.map φ.toEquiv).SameGerm (perturbBirthNormal b T) := by
  intro b T c φ hc ht hG
  have hx : c ∈ T.carrier := by
    rw [(splitBirthBandTrace_geometry hK hdisj P k).2]
    exact Or.inr ⟨0, by norm_num [MorseModel.height], rfl⟩
  have hφx : φ c ∈ (T.map φ.toEquiv).carrier := mem_image_of_mem φ hx
  have hnear := hG.2.filter_mono (nhds_le_nhdsSet hφx)
  exact splitBirthBandTrace_no_height_preserving_normal_comparison hK hdisj P k
    φ φ.continuous.continuousAt hc (Eventually.of_forall ht)
    ((φ.continuous.continuousAt.tendsto.eventually hnear).mono fun x h => by
      change (perturbBirthNormal b T).f (φ x) = T.f x
      change T.f (φ.symm (φ x)) = (perturbBirthNormal b T).f (φ x) at h
      rw [φ.symm_apply_apply] at h
      exact h.symm)

/-- The critical-value template exactly represents the perturbed band of the
fixed-height obstruction. No ambient motion is needed after placing the
cup with its correct ordered normal coordinates (F l.582–598, 1272–1279). -/
theorem splitBirthBandTraceWithCriticalValues_quadratic
    {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
    (hK : ∀ v, IsVertexSquare L p v (K v))
    (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
    {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type) :
    splitBirthBandTraceWithCriticalValues hK hdisj P k 1 =
      perturbBirthNormal (Classical.choose (SplitBirth.exists_exterior_bound L p hK))
        (splitBirthBandTrace hK hdisj P k) := by
  refine congrArg₂ SurfaceData.mk rfl (funext fun x => ?_)
  let b := Classical.choose (SplitBirth.exists_exterior_bound L p hK)
  change (SplitBirth.continuationWithCriticalValues L p b (fun z => 1 * z ^ 2)).f x =
    (SplitBirth.continuation L p b).f x -
      (SplitBirth.criticalValueCutoff b x * ((SplitBirth.continuation L p b).f x 1) ^ 2) •
        EuclideanSpace.single 0 1
  rw [SplitBirth.continuationWithCriticalValues_f, one_mul]

/-- The corrected cup with its original regular tails realizes the
quadratically perturbed band relative to any protected collar. The cuts can
be chosen anywhere in the two specified regular end intervals
(F l.582–598, 698–713). -/
def realizePerturbedSplitBirthBand
    {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
    (hK : ∀ v, IsVertexSquare L p v (K v))
    (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
    {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
    (C : Set Ambient) {lo hi : ℝ} (hlo : lo ∈ Ioo (-1 : ℝ) (-(1 / 2)))
    (hhi : hi ∈ Ioo (1 / 2 : ℝ) 1) :
    let b := Classical.choose (SplitBirth.exists_exterior_bound L p hK)
    CollaredSlabRealization
      (traceOn (joinTrace
        (joinTrace (SplitBirth.continuation L p b)
          (SplitBirth.continuationWithCriticalValues L p b (fun z => 1 * z ^ 2)) lo)
        (SplitBirth.continuation L p b) hi) (Icc (-1) 1))
      (perturbBirthNormal b (splitBirthBandTrace hK hdisj P k)) C (-1) 1 :=
  CollaredSlabRealization.stationary inter_subset_right (by
    rw [splitBirthBandTraceWithCriticalValues_join_regular hK hdisj P k 1 hlo.2 hhi.1,
      splitBirthBandTraceWithCriticalValues_quadratic hK hdisj P k])

end ExoticS4.Movie.SphericalCobordism
