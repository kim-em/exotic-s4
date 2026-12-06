/-
Relative framed branch charts for MM7 and MM8 (F l.596–601,
Bar-Natan Figure 12, l.1298–1319).
-/
module

public import ExoticS4.Lib.Movie.ProjectionBranch
public import ExoticS4.Lib.Movie.EmbeddedPerturbation
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Ordered normal coordinates for explicit branch models

The ambient coordinates are `(y,x,t,u)`, where `t` is height and `u` is depth.
The ordered normal coordinates measure deviations in `y` and `x` from the
branch graph at fixed `(t,u)`. This gives the whole defining map and its
submersion certificate, including at the projected branch point.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ProjectionBranch.HeightGraph

open Set Function TauCeti
open scoped ContDiff Manifold Topology NNReal

/-- The branch graph's spatial projection, height and depth in their stored order. -/
abbrev Ambient := (ℝ × (ℝ × ℝ)) × ℝ

/-- Actual tubular coordinates extending the graph by the ordered normal plane
(F l.596–598). The normal displacement does not change height or depth. -/
def tube {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (s : ℝ) :
    ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₘ[ℝ] Ambient where
  toEquiv :=
    { toFun := fun z => ((z.2.1 + (z.1.1 - q (s, z.1.2)) * z.1.2,
        z.2.2 + z.1.2 ^ 2, z.1.1), z.1.2)
      invFun := fun z => ((z.1.2.2, z.2),
        (z.1.1 - (z.1.2.2 - q (s, z.2)) * z.2, z.1.2.1 - z.2 ^ 2))
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  contMDiff_toFun := contMDiff_iff_contDiff.mpr (by
    change ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((z.2.1 + (z.1.1 - q (s, z.1.2)) * z.1.2, z.2.2 + z.1.2 ^ 2, z.1.1), z.1.2))
    fun_prop)
  contMDiff_invFun := contMDiff_iff_contDiff.mpr (by
    change ContDiff ℝ ∞ (fun z : Ambient => ((z.1.2.2, z.2),
      (z.1.1 - (z.1.2.2 - q (s, z.2)) * z.2, z.1.2.1 - z.2 ^ 2)))
    fun_prop)

/-- The given smooth branch graph is the zero section of this tube. -/
@[simp] theorem tube_zero {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (s : ℝ) (z : ℝ × ℝ) : tube hq s (z, 0) = lift q s z := by
  change ((0 + (z.1 - q (s, z.2)) * z.2, 0 + z.2 ^ 2, z.1), z.2) = lift q s z
  simp [lift, projection]

/-- The actual defining map in the ordered normal coordinates. -/
def normal (q : ℝ × ℝ → ℝ) (s : ℝ) (z : Ambient) : ℝ × ℝ :=
  (z.1.1 - (z.1.2.2 - q (s, z.2)) * z.2, z.1.2.1 - z.2 ^ 2)

/-- The complete normal map is the second inverse tube coordinate. -/
@[simp] theorem normal_tube {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (s : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : normal q s (tube hq s z) = z.2 := by
  exact congrArg Prod.snd ((tube hq s).symm_apply_apply z)

/-- Smoothness of the defining map holds on the entire chart. -/
theorem smooth_normal {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (s : ℝ) :
    ContDiff ℝ ∞ (normal q s) := by
  fun_prop [normal]

/-- The second inverse coordinate of a framed graph tube is a submersion
(F l.596–598). -/
theorem surjective_fderiv_tubeNormal
    (τ : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₘ[ℝ] Ambient) (z : Ambient) :
    Surjective (fderiv ℝ (fun w => (τ.symm w).2) z) := by
  let p := τ.symm z
  let g := fun v : ℝ × ℝ => τ (p.1, v)
  have hg : ContDiff ℝ ∞ g := τ.contMDiff.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hz : g p.2 = z := τ.apply_symm_apply z
  have hcomp : (fun w => (τ.symm w).2) ∘ g = id :=
    funext fun v => congrArg Prod.snd (τ.symm_apply_apply (p.1, v))
  have hnormal : ContDiff ℝ ∞ (fun w => (τ.symm w).2) := contDiff_snd.comp
    τ.symm.contMDiff.contDiff
  have hf := ((hnormal.differentiable (by simp) (g p.2)).hasFDerivAt.comp p.2
    ((hg.differentiable (by simp) p.2).hasFDerivAt))
  rw [hcomp] at hf
  intro v
  exact ⟨fderiv ℝ g p.2 v, by
    rw [← hz]
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L v)
      (hf.unique (hasFDerivAt_id p.2))⟩

/-- The ordered defining coordinates are a submersion everywhere in the chart. -/
theorem surjective_fderiv_normal {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (s : ℝ) (z : Ambient) : Surjective (fderiv ℝ (normal q s) z) :=
  surjective_fderiv_tubeNormal (tube hq s) z

/-- The full zero set of the defining map is the actual lift. -/
theorem normal_eq_zero_iff {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (s : ℝ) (z : Ambient) : normal q s z = 0 ↔ z ∈ range (lift q s) := by
  let p := (tube hq s).symm z
  have hz : tube hq s p = z := (tube hq s).apply_symm_apply z
  rw [← hz, normal_tube]
  constructor
  · intro h
    exact ⟨p.1, (tube_zero hq s p.1).symm.trans (congrArg (tube hq s) (Prod.ext rfl h.symm))⟩
  · rintro ⟨w, hw⟩
    exact congrArg Prod.snd ((EquivLike.injective (tube hq s))
      ((tube_zero hq s w).trans hw)).symm

/-- A sufficiently small multiple of a smooth ambient displacement agrees on
a prescribed compact core with a motion supported in the allowed open set
(F l.596–598). -/
theorem exists_supportedDisplacement {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] {field : V → V}
    (hfield : ContDiff ℝ ∞ field) {A U : Set V} (hA : IsCompact A)
    (hU : IsOpen U) (hAU : A ∩ tsupport field ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, ‖s‖ < ε →
      ∃ Ψ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧
        (∀ t z, z ∉ K → Ψ (t, z) = z) ∧
        (∀ t z, z ∉ U → Ψ (t, z) = z) ∧
        ∀ (t : unitInterval) z, z ∈ A →
          Ψ (t, z) = z + ((unitInterval.smoothTransition t : ℝ) * s) • field z := by
  obtain ⟨ρ, hρ, -, hone, hρc, hρU⟩ :=
    (hA.inter_right (isClosed_tsupport field)).exists_contDiff_cutoff hU hAU
  let v := fun z : V => ρ z • field z
  have hv : ContDiff ℝ ∞ v := hρ.smul hfield
  have hvc : HasCompactSupport v := hρc.smul_right
  have hvs : tsupport v ⊆ U := (tsupport_smul_subset_left ρ field).trans hρU
  have hvA (z : V) (hz : z ∈ A) : v z = field z := by
    by_cases h : z ∈ tsupport field
    · have hz1 : ρ z = 1 := interior_subset (hone ⟨hz, h⟩)
      simp [v, hz1]
    · simp [v, image_eq_zero_of_notMem_tsupport h]
  obtain ⟨L, hL⟩ := hv.lipschitzWith_of_hasCompactSupport hvc (by simp)
  refine ⟨1 / ((L : ℝ) + 1), by positivity, fun s hs => ?_⟩
  have hsL : ‖s‖ * (L : ℝ) < 1 := by
    nlinarith [(lt_div_iff₀ (show (0 : ℝ) < (L : ℝ) + 1 by positivity)).mp hs,
      norm_nonneg s]
  obtain ⟨Ψ, K, hK, hout, hΨ, hfix⟩ := exists_relativeDisplacement
    (contDiff_const.smul hv) ((lipschitzWith_smul s).comp hL) (by exact_mod_cast hsL)
    hvc.smul_left hU ((tsupport_smul_subset_right (fun _ : V => s) v).trans hvs) hA
  refine ⟨Ψ, K, hK, hout, hfix, fun t z hz => ?_⟩
  have heq := hΨ t z hz
  change Ψ (t, z) = z + (unitInterval.smoothTransition t : ℝ) • (s • v z) at heq
  rwa [smul_smul, hvA z hz] at heq

end ExoticS4.Movie.ProjectionBranch.HeightGraph

namespace ExoticS4.Movie.ProjectionBranch.MM7

open Set Function TauCeti
open scoped ContDiff Manifold Topology NNReal
open HeightGraph (Ambient)

/-- The parameter is fully active for squared depth at most one and stationary
for squared depth at least two. -/
def depthCutoff (u : ℝ) : ℝ := Real.smoothTransition (2 - u ^ 2)

/-- Retain the exact MM7 model in the central depth band and make the two end
collars independent of the outer parameter (F l.596–601, Bar-Natan Fig. 12). -/
def relativeHeight (z : ℝ × ℝ) : ℝ := z.2 ^ 4 - depthCutoff z.2 * z.1 * z.2 ^ 2

/-- The whole relative branch family is smooth, including across the collars. -/
theorem smooth_relativeHeight : ContDiff ℝ ∞ relativeHeight := by
  fun_prop [relativeHeight, depthCutoff]

/-- The collar modification keeps the even branch-height equation. -/
theorem even_relativeHeight (s u : ℝ) : relativeHeight (s, -u) = relativeHeight (s, u) := by
  simp [relativeHeight, depthCutoff, show (-u) ^ 4 = u ^ 4 by ring]

/-- The central chart is exactly the `HeightGraph` model used by the incidence
calculation, with the same depth and the same height. -/
theorem relativeHeight_eq (s u : ℝ) (hu : u ^ 2 ≤ 1) :
    relativeHeight (s, u) = height (s, u) := by
  simp [relativeHeight, height, depthCutoff,
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2 - u ^ 2 by linarith)]

/-- The embedded relative branch agrees with the uncut MM7 model on the
central depth band. -/
theorem relativeHeight_lift_eq (s : ℝ) (p : ℝ × ℝ) (hp : p.2 ^ 2 ≤ 1) :
    HeightGraph.lift relativeHeight s p = HeightGraph.lift height s p := by
  simp [HeightGraph.lift, HeightGraph.projection, relativeHeight_eq s p.2 hp]

/-- The full defining map of the relative MM7 branch agrees pointwise with
that of the exact model throughout the central depth band. -/
theorem normal_relativeHeight_eq_on_core (s : ℝ) (z : Ambient) (hz : z.2 ^ 2 ≤ 1) :
    HeightGraph.normal relativeHeight s z = HeightGraph.normal height s z := by
  simp [HeightGraph.normal, relativeHeight_eq s z.2 hz]

/-- Both depth collars are stationary as complete defining maps, at every
ambient point in those collars (F l.596–598). -/
theorem normal_relativeHeight_eq_on_collar (s : ℝ) (z : Ambient) (hz : 2 ≤ z.2 ^ 2) :
    HeightGraph.normal relativeHeight s z = HeightGraph.normal relativeHeight 0 z := by
  simp [HeightGraph.normal, relativeHeight, depthCutoff,
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz)]

/-- There are no off-diagonal projected coincidences in the cutoff region in
the active range of outer parameter and movie height (Bar-Natan Fig. 12). -/
theorem depth_sq_lt_one_of_doublePoint (z : Configuration)
    (h : z ∈ HeightGraph.doublePoints relativeHeight)
    (hs : z.1 ≤ 1 / 4) (ht : z.2.1.1 ≤ 1 / 4) : z.2.1.2 ^ 2 < 1 := by
  have hroot : z.2.1.1 = relativeHeight (z.1, z.2.1.2) :=
    congrArg (fun w : Configuration => w.2.1.1)
      ((HeightGraph.mem_doublePoints_iff relativeHeight even_relativeHeight z).mp h).1
  let u := z.2.1.2
  have hcoeff : depthCutoff u * z.1 ≤ 1 / 4 := calc
    _ ≤ depthCutoff u * (1 / 4) :=
      mul_le_mul_of_nonneg_left hs (Real.smoothTransition.nonneg _)
    _ ≤ _ := by linarith [show depthCutoff u ≤ 1 from Real.smoothTransition.le_one _]
  by_contra! hu
  have hsq : u ^ 2 ≤ u ^ 4 := by nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg u)]
  have hterm := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg u)
  change 1 ≤ u ^ 2 at hu
  change z.2.1.1 = u ^ 4 - depthCutoff u * z.1 * u ^ 2 at hroot
  linarith

/-- The relative family is obtained by an explicit ambient shear in the first
planar coordinate. This is its amplitude-one displacement on the chart. -/
def relativeField (z : Ambient) : Ambient := ((depthCutoff z.2 * z.2 ^ 3, 0, 0), 0)

private theorem smooth_relativeField : ContDiff ℝ ∞ relativeField := by
  fun_prop [relativeField, depthCutoff]

/-- The explicit shear transports the full framed defining map, not only the
branch carrier or the normal differential (F l.596–598). -/
theorem normal_add_relativeField (s : ℝ) (z : Ambient) :
    HeightGraph.normal relativeHeight s (z + s • relativeField z) =
      HeightGraph.normal relativeHeight 0 z := by
  have hshift : z + s • relativeField z =
      ((z.1.1 + s * (depthCutoff z.2 * z.2 ^ 3), z.1.2), z.2) := by
    rcases z with ⟨⟨y, x, t⟩, u⟩
    simp [relativeField, Prod.smul_mk, smul_eq_mul]
  rw [hshift]
  simp only [HeightGraph.normal, relativeHeight, mul_zero, zero_mul, sub_zero]
  congr 1
  ring

/-- For a compact chart core, a small-amplitude branch shear can be performed
by an actual ambient diffeotopy supported in the allowed open set. The
amplitude margin is constructed and the full normal map pulls back on the
whole core at every time (F l.596–601). -/
theorem exists_supportedRelativeMotion {A U : Set Ambient} (hA : IsCompact A)
    (hU : IsOpen U) (hAU : A ∩ tsupport relativeField ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, ‖s‖ < ε →
      ∃ Ψ : Diffeotopy 𝓘(ℝ, Ambient) ∞ Ambient, ∃ K : Set Ambient, IsCompact K ∧
        (∀ t z, z ∉ K → Ψ (t, z) = z) ∧
        (∀ t z, z ∉ U → Ψ (t, z) = z) ∧
        ∀ (t : unitInterval) z, z ∈ A →
          let a := (unitInterval.smoothTransition t : ℝ) * s
          Ψ (t, z) = z + a • relativeField z ∧
            HeightGraph.normal relativeHeight a (Ψ (t, z)) =
              HeightGraph.normal relativeHeight 0 z := by
  obtain ⟨ε, hε, hmotion⟩ :=
    HeightGraph.exists_supportedDisplacement smooth_relativeField hA hU hAU
  refine ⟨ε, hε, fun s hs => ?_⟩
  obtain ⟨Ψ, K, hK, hout, hfix, hΨ⟩ := hmotion s hs
  exact ⟨Ψ, K, hK, hout, hfix, fun t z hz =>
    ⟨hΨ t z hz, hΨ t z hz ▸ normal_add_relativeField _ z⟩⟩

end ExoticS4.Movie.ProjectionBranch.MM7

namespace ExoticS4.Movie.ProjectionBranch.FramedMM8

open Set TauCeti
open scoped ContDiff Manifold Topology
open HeightGraph (Ambient)

/-- The regular MM8 sheet is parameterized by height and the first raw planar
coordinate. Its depth lies strictly above the active Whitney sheet.
(Bar-Natan Fig. 12, l.1305–1319.) -/
def regularSheet (s : ℝ) (p : ℝ × ℝ) : Ambient := ((p.2, s - p.1, p.1), 2)

/-- Ordered full defining coordinates on the additional sheet's neighbourhood. -/
def regularNormal (s : ℝ) (z : Ambient) : ℝ × ℝ :=
  (z.1.2.1 - (s - z.1.2.2), z.2 - 2)

/-- The second sheet has the actual normal tube in the `x` and depth directions
(F l.596–598). -/
def regularTube (s : ℝ) : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₘ[ℝ] Ambient where
  toEquiv :=
    { toFun := fun z => ((z.1.2, z.2.1 + (s - z.1.1), z.1.1), z.2.2 + 2)
      invFun := fun z => ((z.1.2.2, z.1.1), regularNormal s z)
      left_inv := fun z => by simp [regularNormal]
      right_inv := fun z => by simp [regularNormal] }
  contMDiff_toFun := contMDiff_iff_contDiff.mpr (by
    change ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((z.1.2, z.2.1 + (s - z.1.1), z.1.1), z.2.2 + 2))
    fun_prop)
  contMDiff_invFun := contMDiff_iff_contDiff.mpr (by
    change ContDiff ℝ ∞ (fun z : Ambient => ((z.1.2.2, z.1.1), regularNormal s z))
    fun_prop [regularNormal])

/-- The regular sheet is the zero section in the stored chart. -/
@[simp] theorem regularTube_zero (s : ℝ) (p : ℝ × ℝ) :
    regularTube s (p, 0) = regularSheet s p := by
  change ((p.2, 0 + (s - p.1), p.1), 0 + 2) = regularSheet s p
  simp [regularSheet]

/-- The second sheet is exactly the zero set of the stored defining map. -/
theorem regularNormal_eq_zero_iff (s : ℝ) (z : Ambient) :
    regularNormal s z = 0 ↔ z ∈ range (regularSheet s) := by
  rcases z with ⟨⟨y, x, t⟩, u⟩
  simp [regularNormal, regularSheet, Prod.ext_iff, sub_eq_zero]
  exact and_congr eq_comm eq_comm

/-- The regular sheet's actual defining map has rank two everywhere. -/
theorem surjective_fderiv_regularNormal (s : ℝ) (z : Ambient) :
    Function.Surjective (fderiv ℝ (regularNormal s) z) :=
  HeightGraph.surjective_fderiv_tubeNormal (regularTube s) z

/-- Translation in the second raw planar coordinate, equal to literal plane
translation near depth two and zero before the branch depth band. -/
def regularField (z : Ambient) : Ambient :=
  ((0, Real.smoothTransition (2 - 8 * (z.2 - 2) ^ 2), 0), 0)

private theorem smooth_regularField : ContDiff ℝ ∞ regularField := by
  fun_prop [regularField]

private theorem support_regularField : tsupport regularField ⊆ {z | 3 / 2 ≤ z.2} := by
  refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const continuous_snd)
  change (3 : ℝ) / 2 ≤ z.2
  by_contra! hlow
  have hzero : 2 - 8 * (z.2 - 2) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (z.2 - 3 / 2)]
  exact hz (by simp [regularField, Real.smoothTransition.zero_of_nonpos hzero])

/-- The actual near-sheet translation pulls the full normal coordinates back
without changing height or depth. -/
theorem regularNormal_add_regularField (s : ℝ) (z : Ambient)
    (hz : (z.2 - 2) ^ 2 ≤ 1 / 8) :
    regularNormal s (z + s • regularField z) = regularNormal 0 z := by
  have hon : Real.smoothTransition (2 - 8 * (z.2 - 2) ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rcases z with ⟨⟨y, x, t⟩, u⟩
  simp [regularField, regularNormal, Prod.smul_mk, hon, smul_eq_mul]
  ring

/-- F l.596–601, Bar-Natan Fig. 12: on a compact chart core, the regular sheet
moves by the specified translation with full normal-germ transport. The entire
branch depth band is fixed, independently of the supplied exterior region. -/
theorem exists_supportedRegularMotion {A U : Set Ambient} (hA : IsCompact A)
    (hU : IsOpen U) (hAU : A ∩ tsupport regularField ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, ‖s‖ < ε →
      ∃ Ψ : Diffeotopy 𝓘(ℝ, Ambient) ∞ Ambient, ∃ K : Set Ambient, IsCompact K ∧
        (∀ t z, z ∉ K → Ψ (t, z) = z) ∧
        (∀ t z, z ∉ U ∨ z.2 ≤ 1 → Ψ (t, z) = z) ∧
        ∀ (t : unitInterval) z, z ∈ A → (z.2 - 2) ^ 2 ≤ 1 / 8 →
          let a := (unitInterval.smoothTransition t : ℝ) * s
          Ψ (t, z) = z + a • regularField z ∧
            regularNormal a (Ψ (t, z)) = regularNormal 0 z := by
  have hregion : A ∩ tsupport regularField ⊆ U ∩ {z | 1 < z.2} := fun z hz =>
    ⟨hAU hz, (show (1 : ℝ) < 3 / 2 by norm_num).trans_le (support_regularField hz.2)⟩
  obtain ⟨ε, hε, hmotion⟩ := HeightGraph.exists_supportedDisplacement smooth_regularField hA
    (hU.inter (isOpen_lt continuous_const continuous_snd)) hregion
  refine ⟨ε, hε, fun s hs => ?_⟩
  obtain ⟨Ψ, K, hK, hout, hfix, hΨ⟩ := hmotion s hs
  refine ⟨Ψ, K, hK, hout, fun t z hz => hfix t z ?_, fun t z hz hdepth =>
    ⟨hΨ t z hz, hΨ t z hz ▸ regularNormal_add_regularField _ z hdepth⟩⟩
  exact fun hp => hz.elim (fun hn => hn hp.1) (fun hle => not_lt_of_ge hle hp.2)

end ExoticS4.Movie.ProjectionBranch.FramedMM8
