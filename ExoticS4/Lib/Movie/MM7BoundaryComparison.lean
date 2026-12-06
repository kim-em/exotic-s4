module

public import ExoticS4.Lib.Movie.MM7Endpoints
public import ExoticS4.Lib.Movie.ProjectionMM7FramedNormalization
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Place the MM7 recut scenes inside a normalized branch germ

F l.596–601 and Bar-Natan Fig. 12, l.1298–1319. Weighted dilation carries the
actual oriented recut arcs to arbitrarily small levels of the polynomial MM7
branch. The same dilation acts on the planar drawings and on the full ordered
normal coordinates.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MM7Endpoints

open Set Filter ProjectionBranch
open HeightGraph (Ambient)
open ExceptionalQuadruple (Plane planarDet)
open scoped ContDiff Manifold Topology

/-- Weighted dilation of the ambient branch chart in displayed coordinates. -/
def dilate (a : ℝ) (z : Ambient) : Ambient :=
  ((a ^ 5 * z.1.1, a ^ 2 * z.1.2.1, a ^ 4 * z.1.2.2), a * z.2)

/-- Positive weighted dilations are smooth ambient changes of chart. -/
def dilation (a : ℝ) (ha : 0 < a) : Ambient ≃ₘ[ℝ] Ambient where
  toEquiv :=
    { toFun := dilate a
      invFun := dilate a⁻¹
      left_inv := fun z => by
        ext <;> simp [dilate, ne_of_gt ha]
      right_inv := fun z => by
        ext <;> simp [dilate, ne_of_gt ha] }
  contMDiff_toFun := contMDiff_iff_contDiff.2 (by
    change ContDiff ℝ ∞ (dilate a)
    fun_prop [dilate])
  contMDiff_invFun := contMDiff_iff_contDiff.2 (by
    change ContDiff ℝ ∞ (dilate a⁻¹)
    fun_prop [dilate])

/-- Exact transport of the full ordered defining coordinates of the relative
chart on the central depth band. Both factors of the normal gauge are positive
for positive dilation. -/
theorem normal_dilate (a s : ℝ) (z : Ambient) (hu : z.2 ^ 2 ≤ 1) :
    HeightGraph.normal MM7.height (a ^ 2 * s) (dilate a z) =
      let n := HeightGraph.normal MM7.relativeHeight s z
      (a ^ 5 * n.1, a ^ 2 * n.2) := by
  rw [MM7.normal_relativeHeight_eq_on_core _ _ hu]
  simp only [HeightGraph.normal, MM7.height, dilate, Prod.mk.injEq]
  constructor <;> ring

namespace Scene

/-- The placement of the already decorated arc in the time track. -/
def placed (scene : Scene) (a u : ℝ) : ℝ × Ambient :=
  (a ^ 2 * scene.level.1, dilate a (scene.arc u))

/-- The placed arc is exactly a still of the central model, at the weighted
parameter and height and with increasing signed depth. -/
theorem placed_eq (scene : Scene) (a u : ℝ) (hu : u ^ 2 ≤ 1) :
    scene.placed a u =
      (a ^ 2 * scene.level.1,
        HeightGraph.lift MM7.height (a ^ 2 * scene.level.1) (a ^ 4 * scene.level.2, a * u)) := by
  ext <;> simp [placed, arc, MM7.relativeHeight_eq scene.level.1 u hu, dilate, HeightGraph.lift,
    HeightGraph.projection, MM7.height] <;> ring

/-- The mirrored drawing in the placed chart, using the original blue depth
parameter. -/
def placedMirror (scene : Scene) (a u : ℝ) : Plane :=
  (a ^ 5 * (scene.mirror u).1, a ^ 2 * (scene.mirror u).2)

/-- Weighted placement multiplies the oriented determinant by a positive
factor. In particular it preserves the three actual crossing signs of #368. -/
theorem placedMirror_det (scene : Scene) (a u : ℝ) :
    planarDet (deriv (scene.placedMirror a) u) (deriv (scene.placedMirror a) (-u)) =
      a ^ 7 * scene.crossingDet u := by
  have hm : ContDiff ℝ ∞ scene.mirror := by
    have hq := MM7.smooth_relativeHeight.comp
      ((contDiff_const (c := scene.level.1)).prodMk
        (contDiff_id : ContDiff ℝ ∞ (fun u : ℝ => u)))
    unfold mirror plane ExceptionalBranchMovies.strand
    exact (((contDiff_const.sub hq).mul contDiff_id).prodMk (contDiff_id.pow 2))
  let L : Plane →L[ℝ] Plane :=
    (a ^ 5 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (a ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hd (v : ℝ) :
      deriv (scene.placedMirror a) v =
        (a ^ 5 * (deriv scene.mirror v).1, a ^ 2 * (deriv scene.mirror v).2) :=
    (L.hasFDerivAt.comp_hasDerivAt v (hm.differentiable (by simp) v).hasDerivAt).deriv
  rw [hd, hd, crossingDet]
  unfold planarDet
  ring

/-- All three scenes, including their common cuts, fit within any prescribed
germ neighborhood after one positive dilation. -/
theorem exists_placed_mem {U : Set (ℝ × Ambient)} (hU : U ∈ 𝓝 0) :
    ∃ a > 0, ∀ scene : Scene, ∀ u ∈ Icc (-1 : ℝ) 1, scene.placed a u ∈ U := by
  have h (scene : Scene) :
      ∀ᶠ a in 𝓝 (0 : ℝ), ∀ u ∈ Icc (-1 : ℝ) 1, scene.placed a u ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u _
    have hc : Continuous (fun z : ℝ × ℝ => scene.placed z.1 z.2) := by
      have hq := MM7.smooth_relativeHeight.continuous.comp
        ((continuous_const (y := scene.level.1)).prodMk
          (continuous_snd : Continuous (fun z : ℝ × ℝ => z.2)))
      unfold placed dilate arc HeightGraph.lift HeightGraph.projection
      fun_prop
    have hzero : scene.placed 0 u = 0 := by simp [placed, dilate, Prod.zero_eq_mk]
    have hU' : U ∈ 𝓝 (scene.placed 0 u) := hzero.symm ▸ hU
    exact (hc.continuousAt (x := (0, u))).eventually hU'
  have he : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      0 < a ∧ ∀ scene : Scene, ∀ u ∈ Icc (-1 : ℝ) 1, scene.placed a u ∈ U := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (h .strand),
      eventually_nhdsWithin_of_eventually_nhds (h .curl),
      eventually_nhdsWithin_of_eventually_nhds (h .bigon)] with a ha h₁ h₂ h₃
    exact ⟨ha, fun scene => by cases scene <;> assumption⟩
  exact he.exists

end Scene

/-- Restore the model's signed height, the linear boundary-height slope and
the positive constant depth scale retained by the supported MM7 lift. -/
def framedPlacement (ε κ offset : ℝ) (z : Ambient) : Ambient :=
  ((ε * z.1.1 / κ, z.1.2.1 / κ ^ 2, offset + ε * z.1.2.2), z.2 / κ)

/-- The model's full defining coordinates transform by the same signed
linear gauge as the underlying planar coordinates. -/
theorem normal_framedPlacement {σ : ℝ → ℝ} {s r κ : ℝ} (hk : κ ≠ 0)
    (hσ : σ s = r) (ε d : ℝ) (z : Ambient) :
    HeightGraph.normal (MM7.framedModelHeight σ ε κ d) s (framedPlacement ε κ (d * s) z) =
      let n := HeightGraph.normal MM7.height r z
      (ε * n.1 / κ, n.2 / κ ^ 2) := by
  have hd : κ * (z.2 / κ) = z.2 := by field_simp
  simp only [HeightGraph.normal, framedPlacement, MM7.framedModelHeight, hσ, hd, Prod.mk.injEq]
  constructor
  · field_simp
    ring
  · field_simp

/-- The signed placement sends each actual recut arc into the framed model
at the corresponding physical time and height. -/
theorem framedPlacement_arc {σ : ℝ → ℝ} {s a κ : ℝ}
    (scene : Scene) (hk : κ ≠ 0) (hσ : σ s = a ^ 2 * scene.level.1)
    (ε d u : ℝ) (hu : u ^ 2 ≤ 1) :
    framedPlacement ε κ (d * s) (dilate a (scene.arc u)) =
      HeightGraph.lift (MM7.framedModelHeight σ ε κ d) s
        (d * s + ε * a ^ 4 * scene.level.2, a * u / κ) := by
  have hl := congrArg Prod.snd (scene.placed_eq a u hu)
  change dilate a (scene.arc u) = _ at hl
  rw [hl]
  have hd : κ * (a * u / κ) = a * u := by field_simp
  ext <;> simp [HeightGraph.lift, HeightGraph.projection, framedPlacement, MM7.framedModelHeight,
    hσ, hd] <;> field_simp

/-- Choose one scale for all three oriented scenes in an arbitrarily small
neighborhood of the rescaled normal model from the supported chart theorem.
The physical outer parameter of each scene comes from the actual inverse
of the time coordinate. -/
theorem exists_framed_scene_placement {σ : ℝ → ℝ} (hσ : ContDiffAt ℝ ∞ σ 0)
    (hσ0 : σ 0 = 0) (hσD : deriv σ 0 ≠ 0) (ε κ d : ℝ)
    {U : Set (ℝ × Ambient)} (hU : U ∈ 𝓝 0) :
    ∃ a > 0, ∃ time : Scene → ℝ, ∀ scene,
      σ (time scene) = a ^ 2 * scene.level.1 ∧
      ∀ u ∈ Icc (-1 : ℝ) 1,
        (time scene, framedPlacement ε κ (d * time scene) (dilate a (scene.arc u))) ∈ U := by
  have hs := hσ.hasStrictDerivAt_deriv (by simp)
  let η := hs.localInverse σ (deriv σ 0) 0 hσD
  have hleft := hs.eventually_left_inverse hσD
  have hright : ∀ᶠ s in 𝓝 0, σ (η s) = s := by
    simpa only [hσ0] using hs.eventually_right_inverse hσD
  have hη : ContinuousAt η 0 := by
    simpa only [hσ0] using (hs.to_localInverse hσD).hasDerivAt.continuousAt
  have hη0 : η 0 = 0 := by simpa only [hσ0] using hleft.self_of_nhds
  let G (z : ℝ × Ambient) := (η z.1, framedPlacement ε κ (d * η z.1) z.2)
  have hfst : Tendsto (fun z : ℝ × Ambient => z.1) (𝓝 0) (𝓝 (0 : ℝ)) :=
    (continuous_fst.continuousAt (x := (0 : ℝ × Ambient))).tendsto
  have hG : ContinuousAt G 0 := by
    have hη' : ContinuousAt (fun z : ℝ × Ambient => η z.1) 0 :=
      hη.tendsto.comp hfst
    dsimp only [G, framedPlacement]
    fun_prop
  have hG0 : G 0 = 0 := by simp [G, framedPlacement, hη0, ← Prod.zero_eq_mk]
  have hV : G ⁻¹' U ∩ {z : ℝ × Ambient | σ (η z.1) = z.1} ∈ 𝓝 0 :=
    (hG.eventually (hG0.symm ▸ hU)).and (hfst.eventually hright)
  obtain ⟨a, ha, hscenes⟩ := Scene.exists_placed_mem hV
  refine ⟨a, ha, fun scene => η (a ^ 2 * scene.level.1), fun scene => ⟨?_, ?_⟩⟩
  · exact (hscenes scene 0 (by norm_num)).2
  · exact fun u hu => (hscenes scene u hu).1

/-- An ordinary branch event is a zero derivative of the projected still. -/
def BranchLevel (s t : ℝ) : Prop :=
  ∃ u, deriv (ExceptionalBranchMovies.strand MM7.relativeHeight s t) u = 0

/-- An ordinary two-sheet tangency of the actual relative branch level. -/
def TangencyLevel (s t : ℝ) : Prop :=
  let p := ExceptionalBranchMovies.strand MM7.relativeHeight s t
  ∃ u > 0, p u = p (-u) ∧ planarDet (deriv p u) (deriv p (-u)) = 0

/-- Every branch level of the relative model occurs at the height of the
central branch, including on the capped family used for the recuts. -/
theorem branchLevel_iff (s t : ℝ) : BranchLevel s t ↔ t = 0 := by
  have hd (u : ℝ) :
      HasDerivAt (ExceptionalBranchMovies.strand MM7.relativeHeight s t)
        (2 * u, t - MM7.relativeHeight (s, u) -
          deriv (fun v => MM7.relativeHeight (s, v)) u * u) u := by
    have hq : DifferentiableAt ℝ (fun v : ℝ => MM7.relativeHeight (s, v)) u :=
      (MM7.smooth_relativeHeight.comp (contDiff_const.prodMk contDiff_id))
        |>.differentiable (by simp) u
    exact ExceptionalBranchMovies.hasDerivAt_strand hq.hasDerivAt
  constructor
  · rintro ⟨u, hu⟩
    rw [(hd u).deriv] at hu
    have h0 : u = 0 := by simpa using congrArg Prod.fst hu
    simpa [h0, MM7.relativeHeight] using congrArg Prod.snd hu
  · intro ht
    exact ⟨0, by rw [(hd 0).deriv]; simp [ht, MM7.relativeHeight, Prod.zero_eq_mk]⟩

private theorem deriv_relative_eq (s t : ℝ) {u : ℝ} (hu : u ^ 2 < 1) :
    deriv (ExceptionalBranchMovies.strand MM7.relativeHeight s t) u =
      deriv (ExceptionalBranchMovies.strand MM7.height s t) u := by
  apply EventuallyEq.deriv_eq
  filter_upwards [(isOpen_lt (continuous_id.pow 2) (continuous_const (y := (1 : ℝ)))).mem_nhds hu]
    with v hv
  exact congrArg (fun q : ℝ => (v ^ 2, (t - q) * v))
    (MM7.relativeHeight_eq s v (show v ^ 2 < 1 from hv).le)

/-- The only tangency level in the active range is the negative R2 minimum
on the positive outer parameter side. The support cutoff introduces no
additional tangencies. -/
theorem tangencyLevel_iff {s t : ℝ} (hs : s ≤ 1 / 4) (ht : t ≤ 1 / 4) :
    TangencyLevel s t ↔ 0 < s ∧ t = -(s ^ 2 / 4) := by
  let p := ExceptionalBranchMovies.strand MM7.relativeHeight s t
  have hd (u : ℝ) (hu : 0 < u) : p u = p (-u) ↔ t = MM7.relativeHeight (s, u) := by
    simp only [p, ExceptionalBranchMovies.strand, MM7.even_relativeHeight, Prod.mk.injEq, neg_sq,
      true_and]
    constructor <;> intro h <;> nlinarith
  have hdet (u : ℝ) (hu : u ^ 2 < 1) (he : t = MM7.relativeHeight (s, u)) :
      planarDet (deriv p u) (deriv p (-u)) =
        -8 * u ^ 3 * MM7.reducedJacobian (s, u ^ 2) := by
    dsimp [p]
    rw [deriv_relative_eq s t hu, deriv_relative_eq s t (by simpa using hu),
      he, MM7.relativeHeight_eq s u hu.le]
    exact ExceptionalBranchMovies.MM7Movie.crossing_det s u
  constructor
  · rintro ⟨u, hu, he, hj⟩
    have ht0 := (hd u hu).mp he
    have hdouble : (s, ((t, u), (t, -u))) ∈ HeightGraph.doublePoints MM7.relativeHeight :=
      (HeightGraph.mem_doublePoints_iff _ MM7.even_relativeHeight _).mpr
        ⟨by simp [HeightGraph.resolve, coordinates, ht0], ne_of_gt hu⟩
    have hcore := MM7.depth_sq_lt_one_of_doublePoint _ hdouble hs ht
    have hj' : MM7.reducedJacobian (s, u ^ 2) = 0 :=
      (mul_eq_zero.mp ((hdet u hcore ht0).symm.trans hj)).resolve_left
        (mul_ne_zero (by norm_num) (pow_ne_zero _ (ne_of_gt hu)))
    obtain ⟨hsp, heq⟩ := (MM7.r2_iff s (u ^ 2)).mp ⟨sq_pos_of_pos hu, hj'⟩
    refine ⟨hsp, ?_⟩
    rw [ht0, MM7.relativeHeight_eq s u hcore.le]
    rw [← MM7.reducedHeight_sq, heq, ExceptionalBranchMovies.MM7Movie.minimum_height]
  · rintro ⟨hsp, rfl⟩
    let u := Real.sqrt (s / 2)
    have hu : 0 < u := Real.sqrt_pos.2 (by positivity)
    have hu2 : u ^ 2 = s / 2 := Real.sq_sqrt (by positivity)
    have hcore : u ^ 2 < 1 := by rw [hu2]; linarith
    have ht0 : -(s ^ 2 / 4) = MM7.relativeHeight (s, u) := by
      rw [MM7.relativeHeight_eq s u hcore.le]
      rw [← MM7.reducedHeight_sq, hu2, ExceptionalBranchMovies.MM7Movie.minimum_height]
    refine ⟨u, hu, (hd u hu).mpr ht0, ?_⟩
    have hj := ((MM7.r2_iff s (s / 2)).mpr ⟨hsp, rfl⟩).2
    rw [hdet u hcore ht0, hu2, hj, mul_zero]

/-- The two fixed-parameter reference sides have the MM7 event order.
Read upward on the negative parameter side, then downward on the positive
side. The middle regular scene between the downward branch and tangency is
the bigon of the recut. -/
theorem reference_event_order :
    let sLeft := Scene.curl.level.1
    let sRight := Scene.bigon.level.1
    let t₂ := -(sRight ^ 2 / 4)
    Scene.strand.level.2 < t₂ ∧ t₂ < Scene.bigon.level.2 ∧
      Scene.bigon.level.2 < 0 ∧ 0 < Scene.curl.level.2 ∧
      (∀ t, BranchLevel sLeft t ↔ t = 0) ∧
      (∀ t ≤ 1 / 4, ¬ TangencyLevel sLeft t) ∧
      (∀ t, BranchLevel sRight t ↔ t = 0) ∧
      ∀ t ≤ 1 / 4, TangencyLevel sRight t ↔ t = t₂ := by
  dsimp only
  refine ⟨by norm_num [Scene.level], by norm_num [Scene.level], by norm_num [Scene.level],
    by norm_num [Scene.level], branchLevel_iff _, ?_, branchLevel_iff _, ?_⟩
  · intro t ht
    rw [tangencyLevel_iff (by norm_num [Scene.level]) ht]
    norm_num [Scene.level]
  · intro t ht
    rw [tangencyLevel_iff (by norm_num [Scene.level]) ht]
    norm_num [Scene.level]

/-- The horizontal coefficient on the crossingless lower strip, as a
function of projected squared depth. -/
def bottomCoefficient (s y : ℝ) : ℝ :=
  -1 / 16 - y ^ 2 + Real.smoothTransition (2 - y) * s * y

private theorem bottomCoefficient_neg {s : ℝ} (hs : |s| ≤ 1 / 4) (y : ℝ) :
    bottomCoefficient s y < 0 := by
  have hsy : Real.smoothTransition (2 - y) * s * y ≤ |y| / 4 := calc
    _ ≤ |Real.smoothTransition (2 - y) * s * y| := le_abs_self _
    _ ≤ 1 * (1 / 4) * |y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      gcongr
      exact Real.smoothTransition.le_one _
    _ = |y| / 4 := by ring
  unfold bottomCoefficient
  nlinarith [sq_nonneg (|y| - 1 / 8), sq_abs y]

/-- A plane diffeomorphism joining lower-strip stills. It fixes the complete
planar depth collar `y ≥ 2`. -/
def bottomChart (s₀ s₁ : ℝ) (h₀ : |s₀| ≤ 1 / 4) (h₁ : |s₁| ≤ 1 / 4) : Plane ≃ₘ[ℝ] Plane where
  toEquiv :=
    { toFun := fun p => (p.1 * bottomCoefficient s₁ p.2 / bottomCoefficient s₀ p.2, p.2)
      invFun := fun p => (p.1 * bottomCoefficient s₀ p.2 / bottomCoefficient s₁ p.2, p.2)
      left_inv := fun p => by
        ext <;> dsimp
        · field_simp [ne_of_lt (bottomCoefficient_neg h₀ p.2),
            ne_of_lt (bottomCoefficient_neg h₁ p.2)]
      right_inv := fun p => by
        ext <;> dsimp
        · field_simp [ne_of_lt (bottomCoefficient_neg h₀ p.2),
            ne_of_lt (bottomCoefficient_neg h₁ p.2)] }
  contMDiff_toFun := contMDiff_iff_contDiff.2 (by
    change ContDiff ℝ ∞ (fun p : Plane =>
      (p.1 * bottomCoefficient s₁ p.2 / bottomCoefficient s₀ p.2, p.2))
    refine ((contDiff_fst.mul ?_).div ?_ (fun p => ne_of_lt (bottomCoefficient_neg h₀ p.2)))
      |>.prodMk contDiff_snd
    all_goals fun_prop [bottomCoefficient])
  contMDiff_invFun := contMDiff_iff_contDiff.2 (by
    change ContDiff ℝ ∞ (fun p : Plane =>
      (p.1 * bottomCoefficient s₀ p.2 / bottomCoefficient s₁ p.2, p.2))
    refine ((contDiff_fst.mul ?_).div ?_ (fun p => ne_of_lt (bottomCoefficient_neg h₁ p.2)))
      |>.prodMk contDiff_snd
    all_goals fun_prop [bottomCoefficient])

/-- The lower-strip chart carries the actual projected arc and its increasing
blue depth parameter to the other still. -/
theorem bottomChart_maps (s₀ s₁ : ℝ) (h₀ : |s₀| ≤ 1 / 4) (h₁ : |s₁| ≤ 1 / 4) (u : ℝ) :
    let p (s : ℝ) := ExceptionalBranchMovies.strand MM7.relativeHeight s (-1 / 16) u
    bottomChart s₀ s₁ h₀ h₁ ((p s₀).2, (p s₀).1) = ((p s₁).2, (p s₁).1) := by
  have hh (s : ℝ) :
      (-1 / 16 : ℝ) - MM7.relativeHeight (s, u) = bottomCoefficient s (u ^ 2) := by
    unfold bottomCoefficient MM7.relativeHeight MM7.depthCutoff
    ring
  change (((-1 / 16 - MM7.relativeHeight (s₀, u)) * u) *
        bottomCoefficient s₁ (u ^ 2) / bottomCoefficient s₀ (u ^ 2), u ^ 2) =
    ((-1 / 16 - MM7.relativeHeight (s₁, u)) * u, u ^ 2)
  rw [hh, hh]
  ext <;> dsimp
  field_simp [ne_of_lt (bottomCoefficient_neg h₀ (u ^ 2))]

/-- The chart is stationary on the lower-strip depth collar. -/
theorem bottomChart_fixed (s₀ s₁ : ℝ) (h₀ : |s₀| ≤ 1 / 4) (h₁ : |s₁| ≤ 1 / 4)
    (p : Plane) (hp : 2 ≤ p.2) : bottomChart s₀ s₁ h₀ h₁ p = p := by
  have hmatch : bottomCoefficient s₁ p.2 = bottomCoefficient s₀ p.2 := by
    simp [bottomCoefficient, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hp)]
  change (p.1 * bottomCoefficient s₁ p.2 / bottomCoefficient s₀ p.2, p.2) = p
  rw [hmatch, mul_div_cancel_right₀ _ (ne_of_lt (bottomCoefficient_neg h₀ p.2))]

namespace Recut

/-- The same normalized level and the same oriented arc serve as both
geometric ends of each of the four recut programs. -/
theorem placed_same (r : Recut) (a u : ℝ) :
    r.source.scene.placed a u = r.target.scene.placed a u :=
  congrArg (fun scene : Scene => scene.placed a u) r.same_scene

end Recut
end ExoticS4.Movie.MM7Endpoints
