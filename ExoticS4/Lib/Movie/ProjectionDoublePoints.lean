/-
Supported double-sheet projection transversality for GM.3 (F l.599-601).
-/
module

public import ExoticS4.Lib.Movie.FramedPerturbation
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.Analysis.Calculus.FDeriv.Prod
public import TauCeti.Analysis.Calculus.Incidence.RelativeTranslate
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Supported perturbations of an embedded family

This is the first projection step of `blueprint/astra-gm3.md`, for F l.599-601.
The source is expressed in Euclidean sheet coordinates. Two compact space-time
tracks have disjoint open neighbourhoods in the unprotected parameter interior.
We construct independent bump translations of those tracks, with a uniform
Lipschitz bound strictly below one, and make the actual projected double-point
map transverse to zero. Transversality is a conclusion, not an input.

This does not analyze configuration diagonals, higher multiple points, rank-drop
jets, exceptional models, or the two-parameter coherence of projected movies.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter Function TauCeti
open scoped Manifold ContDiff Topology NNReal

variable {X V W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The actual ambient displacement, with independent coefficients for the two
space-time sheet cutoffs. The linear right inverse lifts projected translations. -/
def sheetDisplacement (lift : W →L[ℝ] V) (b₀ b₁ : ℝ × V → ℝ)
    (p : W × W) (z : ℝ × V) : V :=
  b₀ z • lift p.1 + b₁ z • lift p.2

/-- The actual projected difference after applying the same ambient displacement
to both sheets of the embedded family. The source variable retains movie time. -/
def sheetDifference (π : V →L[ℝ] W) (e e₁ : ℝ × X → V)
    (u : ℝ × V → V) (z : ℝ × (X × X)) : W :=
  π (e (z.1, z.2.1) + u (z.1, e (z.1, z.2.1))) -
    π (e₁ (z.1, z.2.2) + u (z.1, e₁ (z.1, z.2.2)))

/-- The finite-dimensional family of *actual* projected sheet differences. -/
def sheetDifferenceFamily (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    (e e₁ : ℝ × X → V) (b₀ b₁ : ℝ × V → ℝ)
    (z : (ℝ × (X × X)) × (W × W)) : W :=
  sheetDifference π e e₁ (sheetDisplacement lift b₀ b₁ z.2) z.1

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Joint smoothness of the actual ambient displacement. -/
theorem contDiff_sheetDisplacement (lift : W →L[ℝ] V)
    {b₀ b₁ : ℝ × V → ℝ} (h₀ : ContDiff ℝ ∞ b₀) (h₁ : ContDiff ℝ ∞ b₁)
    (p : W × W) : ContDiff ℝ ∞ (sheetDisplacement lift b₀ b₁ p) :=
  (h₀.smul contDiff_const).add (h₁.smul contDiff_const)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Joint smoothness includes the translation coefficients and movie time. -/
theorem contDiff_sheetDifferenceFamily (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    {e e₁ : ℝ × X → V} (he : ContDiff ℝ ∞ e) (he₁ : ContDiff ℝ ∞ e₁)
    {b₀ b₁ : ℝ × V → ℝ} (h₀ : ContDiff ℝ ∞ b₀) (h₁ : ContDiff ℝ ∞ b₁) :
    ContDiff ℝ ∞ (sheetDifferenceFamily π lift e e₁ b₀ b₁) := by
  unfold sheetDifferenceFamily sheetDifference sheetDisplacement
  fun_prop

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- On the separated tracks, the parameter family is an honest difference of
independent translations; this identity concerns the actual perturbed embedding. -/
theorem sheetDifferenceFamily_eq (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    (hlift : ∀ w, π (lift w) = w) (e e₁ : ℝ × X → V) (b₀ b₁ : ℝ × V → ℝ)
    (z : ℝ × (X × X))
    (h₀₀ : b₀ (z.1, e (z.1, z.2.1)) = 1)
    (h₁₀ : b₁ (z.1, e (z.1, z.2.1)) = 0)
    (h₀₁ : b₀ (z.1, e₁ (z.1, z.2.2)) = 0)
    (h₁₁ : b₁ (z.1, e₁ (z.1, z.2.2)) = 1) (p : W × W) :
    sheetDifferenceFamily π lift e e₁ b₀ b₁ (z, p) =
      π (e (z.1, z.2.1)) - π (e₁ (z.1, z.2.2)) + (p.1 - p.2) := by
  simp only [sheetDifferenceFamily, sheetDifference, sheetDisplacement,
    h₀₀, h₁₀, h₀₁, h₁₁, zero_smul, one_smul, zero_add, add_zero, map_add, hlift]
  abel

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Explicit parameter derivative of the actual sheet-difference family. -/
theorem fderiv_sheetDifferenceFamily_parameter (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    (hlift : ∀ w, π (lift w) = w) {e e₁ : ℝ × X → V} (he : ContDiff ℝ ∞ e) (he₁ : ContDiff ℝ ∞ e₁)
    {b₀ b₁ : ℝ × V → ℝ} (h₀ : ContDiff ℝ ∞ b₀) (h₁ : ContDiff ℝ ∞ b₁)
    (z : ℝ × (X × X))
    (h₀₀ : b₀ (z.1, e (z.1, z.2.1)) = 1)
    (h₁₀ : b₁ (z.1, e (z.1, z.2.1)) = 0)
    (h₀₁ : b₀ (z.1, e₁ (z.1, z.2.2)) = 0)
    (h₁₁ : b₁ (z.1, e₁ (z.1, z.2.2)) = 1) (p : W × W) :
    (fderiv ℝ (sheetDifferenceFamily π lift e e₁ b₀ b₁) (z, p)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × (X × X)) (W × W)) =
        ContinuousLinearMap.fst ℝ W W - ContinuousLinearMap.snd ℝ W W := by
  rw [← fderiv_slice_right
    ((contDiff_sheetDifferenceFamily π lift he he₁ h₀ h₁).differentiable (by simp) (z, p)),
    show (fun q => sheetDifferenceFamily π lift e e₁ b₀ b₁ (z, q)) =
      (fun q : W × W => π (e (z.1, z.2.1)) - π (e₁ (z.1, z.2.2)) + (q.1 - q.2)) from
        funext (sheetDifferenceFamily_eq π lift hlift e e₁ b₀ b₁ z h₀₀ h₁₀ h₀₁ h₁₁)]
  exact ((hasFDerivAt_fst.sub hasFDerivAt_snd).const_add
    (π (e (z.1, z.2.1)) - π (e₁ (z.1, z.2.2)))).fderiv

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Constructed universal transversality: vary only the first translation to
produce any requested projected difference velocity. -/
theorem surjective_fderiv_sheetDifferenceFamily (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    (hlift : ∀ w, π (lift w) = w) {e e₁ : ℝ × X → V} (he : ContDiff ℝ ∞ e) (he₁ : ContDiff ℝ ∞ e₁)
    {b₀ b₁ : ℝ × V → ℝ} (h₀ : ContDiff ℝ ∞ b₀) (h₁ : ContDiff ℝ ∞ b₁)
    (z : ℝ × (X × X))
    (h₀₀ : b₀ (z.1, e (z.1, z.2.1)) = 1)
    (h₁₀ : b₁ (z.1, e (z.1, z.2.1)) = 0)
    (h₀₁ : b₀ (z.1, e₁ (z.1, z.2.2)) = 0)
    (h₁₁ : b₁ (z.1, e₁ (z.1, z.2.2)) = 1) (p : W × W) :
    Surjective (fderiv ℝ (sheetDifferenceFamily π lift e e₁ b₀ b₁) (z, p)) := by
  exact fun w => ⟨(0, (w, 0)), by
    simpa using congrArg (fun L : (W × W) →L[ℝ] W => L (w, 0))
      (fderiv_sheetDifferenceFamily_parameter π lift hlift he he₁ h₀ h₁ z h₀₀ h₁₀ h₀₁ h₁₁ p)⟩

/-- Constructed cutoff data for two compact tracks. All support and plateau
conditions concern the ambient space-time, rather than a supplied difference map. -/
structure SheetCutoffs (K₀ K₁ O₀ O₁ : Set (ℝ × V)) where
  /-- Ambient space-time bump for the first sheet track. -/
  first : ℝ × V → ℝ
  /-- Independent ambient space-time bump for the second sheet track. -/
  second : ℝ × V → ℝ
  smooth_first : ContDiff ℝ ∞ first
  smooth_second : ContDiff ℝ ∞ second
  compact_first : HasCompactSupport first
  compact_second : HasCompactSupport second
  support_first : tsupport first ⊆ O₀
  support_second : tsupport second ⊆ O₁
  one_first : ∀ z ∈ K₀, first z = 1
  one_second : ∀ z ∈ K₁, second z = 1

/-- Compact track containment constructs the two bump functions; no derivative
or transversality property is assumed. -/
theorem exists_sheetCutoffs {K₀ K₁ O₀ O₁ : Set (ℝ × V)}
    (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (hO₀ : IsOpen O₀) (hO₁ : IsOpen O₁) (h₀ : K₀ ⊆ O₀) (h₁ : K₁ ⊆ O₁) :
    Nonempty (SheetCutoffs K₀ K₁ O₀ O₁) := by
  obtain ⟨b₀, h₀s, -, h₀one, h₀c, h₀supp⟩ :=
    hK₀.exists_contDiff_cutoff_eventuallyEq_one hO₀ h₀
  obtain ⟨b₁, h₁s, -, h₁one, h₁c, h₁supp⟩ :=
    hK₁.exists_contDiff_cutoff_eventuallyEq_one hO₁ h₁
  exact ⟨⟨b₀, b₁, h₀s, h₁s, h₀c, h₁c, h₀supp, h₁supp,
    fun z hz => (h₀one z hz).self_of_nhds, fun z hz => (h₁one z hz).self_of_nhds⟩⟩

namespace SheetCutoffs

variable {K₀ K₁ O₀ O₁ : Set (ℝ × V)} (b : SheetCutoffs K₀ K₁ O₀ O₁)

omit [FiniteDimensional ℝ V] in
/-- Disjoint ambient neighbourhoods kill the other sheet's translation. -/
theorem second_eq_zero (hdisj : Disjoint O₀ O₁) {z : ℝ × V} (hz : z ∈ O₀) :
    b.second z = 0 :=
  image_eq_zero_of_notMem_tsupport
    (fun hs => Set.disjoint_left.mp hdisj hz (b.support_second hs))

omit [FiniteDimensional ℝ V] in
/-- The symmetric vanishing law. -/
theorem first_eq_zero (hdisj : Disjoint O₀ O₁) {z : ℝ × V} (hz : z ∈ O₁) :
    b.first z = 0 :=
  image_eq_zero_of_notMem_tsupport
    (fun hs => Set.disjoint_left.mp hdisj (b.support_first hs) hz)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The two-track ambient displacement has compact support in space-time. -/
theorem compact_displacement (lift : W →L[ℝ] V) (p : W × W) :
    HasCompactSupport (sheetDisplacement lift b.first b.second p) :=
  b.compact_first.smul_right.add b.compact_second.smul_right

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Its support is contained in the prescribed two neighbourhoods. -/
theorem support_displacement (lift : W →L[ℝ] V) (p : W × W) :
    tsupport (sheetDisplacement lift b.first b.second p) ⊆ O₀ ∪ O₁ :=
  (tsupport_add _ _).trans (union_subset_union
    ((tsupport_smul_subset_left _ _).trans b.support_first)
    ((tsupport_smul_subset_left _ _).trans b.support_second))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Smooth compact cutoffs provide a fixed, coefficient-independent Lipschitz
budget. Its explicit dependence on the two translation vectors tends to zero. -/
theorem exists_lipschitz_budget (lift : W →L[ℝ] V) :
    ∃ L₀ L₁ : ℝ≥0, ∀ p : W × W,
      LipschitzWith (‖lift p.1‖₊ * L₀ + ‖lift p.2‖₊ * L₁)
        (sheetDisplacement lift b.first b.second p) := by
  obtain ⟨L₀, hL₀⟩ := b.smooth_first.lipschitzWith_of_hasCompactSupport b.compact_first (by simp)
  obtain ⟨L₁, hL₁⟩ := b.smooth_second.lipschitzWith_of_hasCompactSupport b.compact_second (by simp)
  refine ⟨L₀, L₁, fun p => ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  simpa [sheetDisplacement, Function.comp_def] using
    ((((ContinuousLinearMap.id ℝ ℝ).smulRight (lift p.1)).lipschitzWith.comp hL₀).add
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (lift p.2)).lipschitzWith.comp hL₁)).dist_le_mul

omit [FiniteDimensional ℝ V] in
/-- Localized transversality of the actual ambiently perturbed sheets. The core
may be compact: the genericity theorem is localized on an arbitrary subset. -/
theorem dense_regular (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    (hlift : ∀ w, π (lift w) = w) {e e₁ : ℝ × X → V} (he : ContDiff ℝ ∞ e) (he₁ : ContDiff ℝ ∞ e₁)
    (hdisj : Disjoint O₀ O₁) (hK₀ : K₀ ⊆ O₀) (hK₁ : K₁ ⊆ O₁)
    {Q : Set (ℝ × (X × X))}
    (htrack₀ : ∀ z ∈ Q, (z.1, e (z.1, z.2.1)) ∈ K₀)
    (htrack₁ : ∀ z ∈ Q, (z.1, e₁ (z.1, z.2.2)) ∈ K₁) :
    Dense {p | IsRegularParameterOn (sheetDifferenceFamily π lift e e₁ b.first b.second)
      (Q ×ˢ univ) 0 p} := by
  apply dense_setOf_isRegularParameterOn (n := ∞)
  · exact fun _ _ _ => (contDiff_sheetDifferenceFamily π lift he he₁ b.smooth_first
      b.smooth_second).contDiffAt
  · exact fun z hz _ => surjective_fderiv_sheetDifferenceFamily π lift hlift he he₁
      b.smooth_first b.smooth_second z.1
      (b.one_first _ (htrack₀ _ hz.1))
      (b.second_eq_zero hdisj (hK₀ (htrack₀ _ hz.1)))
      (b.first_eq_zero hdisj (hK₁ (htrack₁ _ hz.1)))
      (b.one_second _ (htrack₁ _ hz.1)) z.2
  · simp

end SheetCutoffs

/-- A genuine supported perturbation of the projected family. In particular its
transversality field differentiates in movie time and both source points, after
fixing the chosen ambient displacement. -/
structure SupportedDoubleSheetPerturbation (π : V →L[ℝ] W) (e e₁ : ℝ × X → V)
    (Q : Set (ℝ × (X × X))) (U : Set V) where
  /-- The actual jointly smooth ambient displacement. -/
  displacement : ℝ × V → V
  smooth : ContDiff ℝ ∞ displacement
  compact : HasCompactSupport displacement
  support : tsupport displacement ⊆ Ioo 0 1 ×ˢ U
  /-- A uniform space-time Lipschitz bound for the displacement. -/
  bound : ℝ≥0
  lipschitz : LipschitzWith bound displacement
  small : bound < 1
  transverse : ∀ z ∈ Q, sheetDifference π e e₁ displacement z = 0 →
    Surjective (fderiv ℝ (sheetDifference π e e₁ displacement) z)

namespace SheetCutoffs

variable {K₀ K₁ O₀ O₁ : Set (ℝ × V)} (b : SheetCutoffs K₀ K₁ O₀ O₁)

omit [FiniteDimensional ℝ V] in
/-- Pick genuinely transverse coefficients inside any positive Lipschitz budget.
Both bump coefficients are free; no genericity of the initial projection is needed
on the active core. Protected points lie outside the supports. -/
theorem exists_small_regular (π : V →L[ℝ] W) (lift : W →L[ℝ] V)
    (hlift : ∀ w, π (lift w) = w) {e e₁ : ℝ × X → V} (he : ContDiff ℝ ∞ e) (he₁ : ContDiff ℝ ∞ e₁)
    (hdisj : Disjoint O₀ O₁) (hK₀ : K₀ ⊆ O₀) (hK₁ : K₁ ⊆ O₁)
    {Q : Set (ℝ × (X × X))}
    (htrack₀ : ∀ z ∈ Q, (z.1, e (z.1, z.2.1)) ∈ K₀)
    (htrack₁ : ∀ z ∈ Q, (z.1, e₁ (z.1, z.2.2)) ∈ K₁)
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ (p : W × W) (k : ℝ≥0),
      LipschitzWith k (sheetDisplacement lift b.first b.second p) ∧ k < ε ∧
      IsRegularParameterOn (sheetDifferenceFamily π lift e e₁ b.first b.second)
        (Q ×ˢ univ) 0 p := by
  obtain ⟨L₀, L₁, hL⟩ := b.exists_lipschitz_budget lift
  have hsmall : ∀ᶠ p : W × W in 𝓝 0, ‖lift p.1‖₊ * L₀ + ‖lift p.2‖₊ * L₁ < ε :=
    (show Continuous (fun p : W × W => ‖lift p.1‖₊ * L₀ + ‖lift p.2‖₊ * L₁) from
      ((continuous_nnNorm.comp (lift.continuous.comp continuous_fst)).mul_const L₀).add
        ((continuous_nnNorm.comp (lift.continuous.comp continuous_snd)).mul_const L₁)
      ).continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨p, hp, hreg⟩ := (hsmall.and_frequently (mem_closure_iff_frequently.mp
    ((b.dense_regular π lift hlift he he₁ hdisj hK₀ hK₁ htrack₀ htrack₁) 0))).exists
  exact ⟨p, _, hL p, hp, hreg⟩

end SheetCutoffs

/-- F l.599-601, first GM.3 projection step: construct a smooth compactly supported
ambient perturbation making the actual double-point equation transverse on two
separated compact sheet tracks. All ambient and parameter support conditions,
including the strictly subunit Lipschitz bound, are conclusions.

`Q` is any chosen product of parameter and sheet patches (or a compact subset).
The compact tracks and their disjoint open neighbourhoods are geometric input;
there is no supplied surjectivity or independently perturbed difference map. -/
theorem exists_supportedDoubleSheetPerturbation
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hlift : ∀ w, π (lift w) = w)
    {e e₁ : ℝ × X → V} (he : ContDiff ℝ ∞ e) (he₁ : ContDiff ℝ ∞ e₁) {U : Set V}
    {K₀ K₁ O₀ O₁ : Set (ℝ × V)}
    (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (hO₀ : IsOpen O₀) (hO₁ : IsOpen O₁) (hdisj : Disjoint O₀ O₁)
    (h₀ : K₀ ⊆ O₀) (h₁ : K₁ ⊆ O₁)
    (hO : O₀ ∪ O₁ ⊆ Ioo 0 1 ×ˢ U)
    {Q : Set (ℝ × (X × X))}
    (htrack₀ : ∀ z ∈ Q, (z.1, e (z.1, z.2.1)) ∈ K₀)
    (htrack₁ : ∀ z ∈ Q, (z.1, e₁ (z.1, z.2.2)) ∈ K₁) :
    Nonempty (SupportedDoubleSheetPerturbation π e e₁ Q U) := by
  obtain ⟨b⟩ := exists_sheetCutoffs hK₀ hK₁ hO₀ hO₁ h₀ h₁
  obtain ⟨p, k, hlip, hk, hreg⟩ :=
    b.exists_small_regular π lift hlift he he₁ hdisj h₀ h₁ htrack₀ htrack₁ 1 zero_lt_one
  refine ⟨⟨sheetDisplacement lift b.first b.second p,
    contDiff_sheetDisplacement lift b.smooth_first b.smooth_second p,
    b.compact_displacement lift p, (b.support_displacement lift p).trans hO,
    k, hlip, hk, fun z hz hzero => ?_⟩⟩
  simpa only [← fderiv_slice_left
    ((contDiff_sheetDifferenceFamily π lift he he₁ b.smooth_first b.smooth_second).differentiable
      (by simp) (z, p)), sheetDifferenceFamily] using
      (isRegularParameterOn_iff.mp hreg) z ⟨hz, mem_univ p⟩ hzero

namespace SupportedDoubleSheetPerturbation

variable {π : V →L[ℝ] W} {e e₁ : ℝ × X → V} {Q : Set (ℝ × (X × X))} {U : Set V}
  (P : SupportedDoubleSheetPerturbation π e e₁ Q U)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Smooth ambient displacement at each movie time. -/
theorem smooth_slice (s : ℝ) : ContDiff ℝ ∞ (fun y => P.displacement (s, y)) :=
  P.smooth.comp (contDiff_const.prodMk contDiff_id)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The same strictly subunit bound works for every movie time. -/
theorem lipschitz_slice (s : ℝ) : LipschitzWith P.bound (fun y => P.displacement (s, y)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  exact fun x y => by simpa [Prod.dist_eq] using P.lipschitz.dist_le_mul (s, x) (s, y)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Compact space-time support implies compact support of every time slice. -/
theorem compact_slice (s : ℝ) : HasCompactSupport (fun y => P.displacement (s, y)) :=
  HasCompactSupport.intro (P.compact.isCompact.image continuous_snd)
    (fun y hy => image_eq_zero_of_notMem_tsupport (fun hs => hy ⟨(s, y), hs, rfl⟩))

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Every time slice has support inside the allowed ball region. -/
theorem support_slice (s : ℝ) : tsupport (fun y => P.displacement (s, y)) ⊆ U :=
  fun _ hy => (P.support ((tsupport_comp_subset_preimage P.displacement
    (continuous_const.prodMk continuous_id)) hy)).2

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The whole protected exterior is fixed for every time, including its full
neighbourhood germ because the displacement support lies in the allowed region. -/
theorem displacement_eq_zero_outside (s : ℝ) {y : V} (hy : y ∉ U) :
    P.displacement (s, y) = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hs => hy (P.support hs).2)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Parameter endpoints and exterior parameters are stationary. Compact support
in the open interval also gives actual collars of stationarity. -/
theorem displacement_eq_zero_parameter {s : ℝ} (hs : s ∉ Ioo (0 : ℝ) 1) (y : V) :
    P.displacement (s, y) = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hz => hs (P.support hz).1)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- A single open set of parameter collars around both ends is stationary for
all ambient points; this follows from compact space-time support. -/
theorem parameter_end_collars : ∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ 1 ∈ T ∧
    ∀ s ∈ T, ∀ y, P.displacement (s, y) = 0 :=
  ⟨(Prod.fst '' tsupport P.displacement)ᶜ,
    (P.compact.isCompact.image continuous_fst).isClosed.isOpen_compl,
    fun ⟨_, hz, heq⟩ => (ne_of_gt (P.support hz).1.1) heq,
    fun ⟨_, hz, heq⟩ => (ne_of_lt (P.support hz).1.2) heq,
    fun s hs y => image_eq_zero_of_notMem_tsupport (fun hz => hs ⟨(s, y), hz, rfl⟩)⟩

variable [CompleteSpace V]

/-- The constructed displacement gives an actual ambient diffeomorphism at every
time, by the uniform Lipschitz bound rather than an assumed invertibility. -/
def diffeomorph (s : ℝ) : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V :=
  (P.lipschitz_slice s).idAddDiffeomorph P.small (P.smooth_slice s) (by simp)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Literal ambient perturbation formula. -/
@[simp] theorem diffeomorph_apply (s : ℝ) (y : V) :
    P.diffeomorph s y = y + P.displacement (s, y) :=
  congrFun (LipschitzWith.coe_idAddDiffeomorph _ _ _ _) y

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [CompleteSpace V] in
/-- The actual perturbed family is smooth jointly in time and the source. -/
theorem smooth_perturbed (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (fun z : ℝ × X => e z + P.displacement (z.1, e z)) :=
  he.add (P.smooth.comp (contDiff_fst.prodMk he))

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The original embedding property is preserved at every time. -/
theorem embedded (s : ℝ)
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, X) 𝓘(ℝ, V) ∞ (fun x => e (s, x))) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, X) 𝓘(ℝ, V) ∞
      (fun x => e (s, x) + P.displacement (s, e (s, x))) := by
  simpa only [Function.comp_def, diffeomorph_apply] using
    isSmoothEmbedding_diffeomorph_comp he (P.diffeomorph s)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The same ambient perturbation preserves any embedded source manifold,
including the boundaryless continuation sheet used by the geometric movie APIs.
The coordinate patches used to select the perturbation need not cover it. -/
theorem embedded_map {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {f : M → V}
    (hf : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f) (s : ℝ) :
    Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞
      (fun x => f x + P.displacement (s, f x)) := by
  simpa only [Function.comp_def, diffeomorph_apply] using
    isSmoothEmbedding_diffeomorph_comp hf (P.diffeomorph s)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The diffeomorphism fixes the protected exterior. -/
theorem diffeomorph_eq_outside (s : ℝ) {y : V} (hy : y ∉ U) :
    P.diffeomorph s y = y := by
  simp only [diffeomorph_apply, P.displacement_eq_zero_outside s hy, add_zero]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The ambient diffeomorphism is the identity at every inactive parameter. -/
theorem diffeomorph_eq_parameter {s : ℝ} (hs : s ∉ Ioo (0 : ℝ) 1) (y : V) :
    P.diffeomorph s y = y := by
  simp only [diffeomorph_apply, P.displacement_eq_zero_parameter hs y, add_zero]

end SupportedDoubleSheetPerturbation

namespace SupportedDoubleSheetPerturbation

variable {π : E4 →L[ℝ] W} {e e₁ : ℝ × X → E4} {Q : Set (ℝ × (X × X))} {U : Set E4}
  (P : SupportedDoubleSheetPerturbation π e e₁ Q U)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ W] in
/-- Full framed-germ transport by the *actual* constructed ambient diffeomorphism.
The holes are carried by exactly the same map. -/
theorem framed_slice {S : SurfaceData E4} {hole : Set E4}
    (hS : IsFramedSurface S hole) (s : ℝ) :
    IsFramedSurface (S.map (P.diffeomorph s).toEquiv) (P.diffeomorph s '' hole) :=
  hS.map (P.diffeomorph s)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ W] in
/-- Equality of full defining functions after pullback, everywhere and therefore
as germs. This is stronger than equality of tangent kernels or integer framings. -/
theorem defining_germ_slice (S : SurfaceData E4) (s : ℝ) (y : E4) :
    (S.map (P.diffeomorph s).toEquiv).f (P.diffeomorph s y) = S.f y :=
  congrArg S.f ((P.diffeomorph s).symm_apply_apply y)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ W] in
/-- On the protected exterior the transported full defining function is fixed. -/
theorem defining_germ_outside (S : SurfaceData E4) (s : ℝ) {y : E4} (hy : y ∉ U) :
    (S.map (P.diffeomorph s).toEquiv).f y = S.f y := by
  simpa only [P.diffeomorph_eq_outside s hy] using P.defining_germ_slice S s y

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ W] in
/-- Reuse the existing relative framed-displacement adapter to realize each
constructed slice by a compactly supported ambient motion, with exact carrier
and defining-germ transport. No new lift or transversality assumption is needed. -/
theorem exists_relativeFramedSlice {S : SurfaceData E4} {hole : Set E4}
    (hS : IsFramedSurface S hole) (hcarrier : IsCompact S.carrier)
    (hU : IsOpen U) (s : ℝ) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4, ∃ K : Set E4, IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∉ U, Φ (t, x) = x) ∧
      IsFramedSurface (S.map Φ.final.toEquiv) (Φ.final '' hole) ∧
      (S.map Φ.final.toEquiv).carrier =
        (fun x => x + P.displacement (s, x)) '' S.carrier ∧
      (∀ x, (S.map Φ.final.toEquiv).f (Φ.final x) = S.f x) ∧
      ∀ x ∉ U, (S.map Φ.final.toEquiv).f x = S.f x :=
  exists_relativeFramedDisplacement hS hcarrier (P.smooth_slice s) (P.lipschitz_slice s)
    P.small (P.compact_slice s) hU (P.support_slice s)

end SupportedDoubleSheetPerturbation

/-- F l.599-601: the construction applied to two patches of an actual embedded
family. Its *entire* source stays embedded, not just the selected patches. The
smoothness assumptions concern the actual two coordinate restrictions; there is
no surjectivity hypothesis. In the intended specialization `X = E2`, `V = E4`,
`W = E3` and `U` is the unprotected part of the chosen ball. -/
theorem exists_supportedDoubleSheetPerturbation_embeddedFamily
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    (A : ℝ → M → V)
    (hA : ∀ s, Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (A s))
    (c₀ c₁ : X → M)
    (he₀ : ContDiff ℝ ∞ (fun z : ℝ × X => A z.1 (c₀ z.2)))
    (he₁ : ContDiff ℝ ∞ (fun z : ℝ × X => A z.1 (c₁ z.2)))
    (π : V →L[ℝ] W) (lift : W →L[ℝ] V) (hlift : ∀ w, π (lift w) = w)
    {U : Set V} {K₀ K₁ O₀ O₁ : Set (ℝ × V)}
    (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (hO₀ : IsOpen O₀) (hO₁ : IsOpen O₁) (hdisj : Disjoint O₀ O₁)
    (h₀ : K₀ ⊆ O₀) (h₁ : K₁ ⊆ O₁) (hO : O₀ ∪ O₁ ⊆ Ioo 0 1 ×ˢ U)
    {Q : Set (ℝ × (X × X))}
    (htrack₀ : ∀ z ∈ Q, (z.1, A z.1 (c₀ z.2.1)) ∈ K₀)
    (htrack₁ : ∀ z ∈ Q, (z.1, A z.1 (c₁ z.2.2)) ∈ K₁) :
    ∃ P : SupportedDoubleSheetPerturbation π
      (fun z : ℝ × X => A z.1 (c₀ z.2)) (fun z : ℝ × X => A z.1 (c₁ z.2)) Q U,
      ∀ s, Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞
        (fun x => A s x + P.displacement (s, A s x)) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨P⟩ := exists_supportedDoubleSheetPerturbation π lift hlift he₀ he₁
    hK₀ hK₁ hO₀ hO₁ hdisj h₀ h₁ hO htrack₀ htrack₁
  exact ⟨P, fun s => P.embedded_map (hA s) s⟩

end ExoticS4.Movie
