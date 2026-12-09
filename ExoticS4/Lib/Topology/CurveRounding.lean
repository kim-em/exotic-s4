module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.ToIntervalMod
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Immersion.Interior
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.Geometry.Manifold.LinearSlice
public import TauCeti.Geometry.Manifold.Orientation.Atlas
public import TauCeti.Geometry.Manifold.Orientation.OneDimensional
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Circle.Degree

/-!
# Rounding the corners of a curve in a surface

Let `c` be an embedded circle in a smooth surface `S`, made of finitely many regular smooth arcs
whose endpoints are vertices. At each vertex a local diffeomorphism carries the curve into the two
coordinate axes. We replace the curve near each vertex by a smooth graph, keeping it fixed outside
prescribed disjoint neighbourhoods of the vertices, and show that the result is the image of a
smooth embedding `d` of the circle, homotopic to `c` through embeddings that agree with `c`
outside the neighbourhoods.

* Near a vertex the curve is the graph of `|u|` or of `0` in a box chart
  (`ExoticS4.CurveRound.exists_vertexChart`); near an interior point of an arc it is the graph
  of `0` (`ExoticS4.CurveRound.exists_edgeChart`), by the immersion normal form and invariance of
  domain.
* Inside each vertex chart the profile `|u|` is interpolated to a smooth profile, which moves the
  curve through embeddings (`ExoticS4.CurveRound.isEmbedding_rhom`).
* The rounded curve has straight charts at every point
  (`ExoticS4.CurveRound.exists_straightChart`), which can be chosen increasing along the curve
  (`ExoticS4.CurveRound.StraightChart.exists_incr`). Their slice charts form an oriented smooth
  atlas (`ExoticS4.CurveRound.orientationPreservingOn_transition`), so the classification of
  compact one-manifolds parametrizes the rounded curve by the circle.
* A reparametrization of degree one is isotopic to the identity, which joins the rounded curve to
  its smooth parametrization.

The main result is `ExoticS4.CurveRound.exists_round`.
-/

@[expose] public noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.CurveRound


/-- The four unit vectors along the coordinate axes of `ℝ × ℝ`. -/
def axisDirs : Set (ℝ × ℝ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- The direction of a point of the plane. -/
noncomputable def dir (p : ℝ × ℝ) : ℝ × ℝ := ‖p‖⁻¹ • p

/-- A nonzero point is its norm times its direction. -/
theorem eq_norm_smul_dir {p : ℝ × ℝ} (hp : p ≠ 0) : p = ‖p‖ • dir p := by
  rw [dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hp), one_smul]

/-- The direction of a nonzero point on a coordinate axis is an axis direction. -/
theorem dir_mem_axisDirs {p : ℝ × ℝ} (hp : p ≠ 0) (hax : p.1 = 0 ∨ p.2 = 0) :
    dir p ∈ axisDirs := by
  obtain ⟨x, y⟩ := p
  simp only at hax
  rcases hax with rfl | rfl
  · have hy : y ≠ 0 := fun h ↦ hp (by simp [h])
    have hn : ‖((0 : ℝ), y)‖ = |y| := by simp [Prod.norm_def]
    simp only [dir, hn, Prod.smul_mk, smul_eq_mul, mul_zero, axisDirs, mem_insert_iff,
      mem_singleton_iff, Prod.mk.injEq]
    rcases lt_or_gt_of_ne hy with h | h
    · right; right; right; refine ⟨trivial, ?_⟩; rw [abs_of_neg h]; field_simp
    · right; right; left; refine ⟨trivial, ?_⟩; rw [abs_of_pos h]; field_simp
  · have hx : x ≠ 0 := fun h ↦ hp (by simp [h])
    have hn : ‖(x, (0 : ℝ))‖ = |x| := by simp [Prod.norm_def]
    simp only [dir, hn, Prod.smul_mk, smul_eq_mul, mul_zero, axisDirs, mem_insert_iff,
      mem_singleton_iff, Prod.mk.injEq]
    rcases lt_or_gt_of_ne hx with h | h
    · right; left; refine ⟨?_, trivial⟩; rw [abs_of_neg h]; field_simp
    · left; refine ⟨?_, trivial⟩; rw [abs_of_pos h]; field_simp

/-- The direction map is continuous away from the origin. -/
theorem continuousAt_dir {p : ℝ × ℝ} (hp : p ≠ 0) : ContinuousAt dir p :=
  ((continuous_norm.continuousAt).inv₀ (norm_ne_zero_iff.2 hp)).smul continuousAt_id

/-- The axis directions form a discrete set. -/
theorem isDiscrete_axisDirs : IsDiscrete axisDirs :=
  Set.Finite.isDiscrete (by simp [axisDirs])

/-- A continuous injective path through `0` inside the coordinate axes leaves `0` along two
distinct half-axes. -/
theorem exists_rays {β : ℝ → ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ) (hc : ContinuousOn β (Icc (-δ) δ))
    (hi : InjOn β (Icc (-δ) δ)) (h0 : β 0 = 0)
    (hax : ∀ θ ∈ Icc (-δ) δ, (β θ).1 = 0 ∨ (β θ).2 = 0) :
    ∃ a b, a ∈ axisDirs ∧ b ∈ axisDirs ∧ a ≠ b ∧ (∀ θ ∈ Ioc 0 δ, β θ = ‖β θ‖ • a) ∧
      ∀ θ ∈ Ico (-δ) 0, β θ = ‖β θ‖ • b := by
  have hz : ∀ θ ∈ Icc (-δ) δ, θ ≠ 0 → β θ ≠ 0 := fun θ hθ hne h ↦
    hne (hi hθ ⟨by linarith, hδ.le⟩ (h.trans h0.symm))
  have key : ∀ T ⊆ Icc (-δ) δ, (0 : ℝ) ∉ T → IsPreconnected T → ∀ θ₀ ∈ T, ∀ θ ∈ T,
      β θ = ‖β θ‖ • dir (β θ₀) := by
    intro T hT h0T hpc θ₀ hθ₀ θ hθ
    have hne : ∀ t ∈ T, β t ≠ 0 := fun t ht ↦ hz t (hT ht) (fun h ↦ h0T (h ▸ ht))
    have hcd : ContinuousOn (dir ∘ β) T := fun t ht ↦
      ((continuousAt_dir (hne t ht)).comp_continuousWithinAt
        ((hc t (hT ht)).mono hT))
    have := hpc.constant_of_mapsTo isDiscrete_axisDirs hcd
      (fun t ht ↦ dir_mem_axisDirs (hne t ht) (hax t (hT ht))) hθ hθ₀
    rw [← show dir (β θ) = dir (β θ₀) from this]
    exact eq_norm_smul_dir (hne θ hθ)
  have hδm : δ ∈ Ioc 0 δ := ⟨hδ, le_rfl⟩
  have hδm' : -δ ∈ Ico (-δ) 0 := ⟨le_rfl, by linarith⟩
  have hsub₁ : Ioc 0 δ ⊆ Icc (-δ) δ := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hsub₂ : Ico (-δ) 0 ⊆ Icc (-δ) δ := fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
  have hA := key _ hsub₁ (fun h ↦ lt_irrefl _ h.1) isPreconnected_Ioc δ hδm
  have hB := key _ hsub₂ (fun h ↦ lt_irrefl _ h.2) isPreconnected_Ico (-δ) hδm'
  refine ⟨_, _, dir_mem_axisDirs (hz δ (hsub₁ hδm) hδ.ne') (hax δ (hsub₁ hδm)),
    dir_mem_axisDirs (hz (-δ) (hsub₂ hδm') (by linarith)) (hax (-δ) (hsub₂ hδm')), ?_, hA, hB⟩
  intro hab
  set a := dir (β δ)
  have hall : ∀ θ ∈ Icc (-δ) δ, β θ = ‖β θ‖ • a := by
    intro θ hθ
    rcases lt_trichotomy θ 0 with h | rfl | h
    · rw [hab]; exact hB θ ⟨hθ.1, h⟩
    · simp [h0]
    · exact hA θ ⟨h, hθ.2⟩
  have hψi : InjOn (fun θ ↦ ‖β θ‖) (Icc (-δ) δ) := fun x hx y hy h ↦
    hi hx hy (by rw [hall x hx, hall y hy]; exact congrArg (· • a) h)
  have hψc : ContinuousOn (fun θ ↦ ‖β θ‖) (Icc (-δ) δ) := hc.norm
  have hm : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  rcases hψc.strictMonoOn_of_injOn_Icc' (by linarith) hψi with h | h
  · have := h (left_mem_Icc.2 (by linarith)) hm (by linarith)
    simp only [h0, norm_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  · have := h hm (right_mem_Icc.2 (by linarith)) hδ
    simp only [h0, norm_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))




/-- A linear map of the plane given by a matrix `[[a, b], [c, d]]`. -/
noncomputable def mat2 (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((a, c) : ℝ × ℝ)) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((b, d) : ℝ × ℝ))

/-- The action of the linear map with a given matrix. -/
theorem mat2_apply (a b c d : ℝ) (p : ℝ × ℝ) :
    mat2 a b c d p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := by
  ext <;> simp [mat2] <;> ring

/-- An orthogonal linear map of the plane, given by its matrix, as a linear equivalence. -/
noncomputable def signedPerm (a b c d : ℝ) (h : a * a + c * c = 1 ∧ b * b + d * d = 1 ∧
    a * b + c * d = 0 ∧ a * a + b * b = 1 ∧ c * c + d * d = 1 ∧ a * c + b * d = 0) :
    (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.ofContinuousLinearMap (mat2 a b c d) (mat2 a c b d)
    (ContinuousLinearMap.ext fun p ↦ by
      obtain ⟨-, -, -, h4, h5, h6⟩ := h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, mat2_apply]
      ext
      · linear_combination p.1 * h4 + p.2 * h6
      · linear_combination p.1 * h6 + p.2 * h5)
    (ContinuousLinearMap.ext fun p ↦ by
      obtain ⟨h1, h2, h3, -⟩ := h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, mat2_apply]
      ext
      · linear_combination p.1 * h1 + p.2 * h3
      · linear_combination p.1 * h3 + p.2 * h2)

/-- The action of the orthogonal map with a given matrix. -/
theorem signedPerm_apply (a b c d : ℝ) (h) (p : ℝ × ℝ) :
    signedPerm a b c d h p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := mat2_apply _ _ _ _ _

/-- Any two distinct axis directions are carried to `e₁` and to `e₂` or `-e₁` by a signed
permutation of the coordinates, and to `e₁` and `-e₁` when both lie on the first axis. -/
theorem exists_signedPerm {a b : ℝ × ℝ} (ha : a ∈ axisDirs) (hb : b ∈ axisDirs) (hab : a ≠ b) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, A a = (1, 0) ∧ (A b = (0, 1) ∨ A b = (-1, 0)) ∧
      (a.2 = 0 → b.2 = 0 → A b = (-1, 0)) := by
  simp only [axisDirs, mem_insert_iff, mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    try exact absurd rfl hab
  · refine ⟨signedPerm 1 0 0 1 (by norm_num), by simp [signedPerm_apply],
      Or.inr (by simp [signedPerm_apply]), fun h1 h2 ↦ ?_⟩
    simp [signedPerm_apply]
  · refine ⟨signedPerm 1 0 0 1 (by norm_num), by simp [signedPerm_apply],
      Or.inl (by simp [signedPerm_apply]), fun h1 h2 ↦ ?_⟩
    simp at h2
  · refine ⟨signedPerm 1 0 0 (-1) (by norm_num), by simp [signedPerm_apply],
      Or.inl (by simp [signedPerm_apply]), fun h1 h2 ↦ ?_⟩
    simp at h2
  · refine ⟨signedPerm (-1) 0 0 1 (by norm_num), by simp [signedPerm_apply],
      Or.inr (by simp [signedPerm_apply]), fun h1 h2 ↦ ?_⟩
    simp [signedPerm_apply]
  · refine ⟨signedPerm (-1) 0 0 1 (by norm_num), by simp [signedPerm_apply],
      Or.inl (by simp [signedPerm_apply]), fun h1 h2 ↦ ?_⟩
    simp at h2
  · refine ⟨signedPerm (-1) 0 0 (-1) (by norm_num), by simp [signedPerm_apply],
      Or.inl (by simp [signedPerm_apply]), fun h1 h2 ↦ ?_⟩
    simp at h2
  · refine ⟨signedPerm 0 1 1 0 (by norm_num), by simp [signedPerm_apply],
      Or.inl (by simp [signedPerm_apply]), fun h1 h2 ↦ ?_⟩
    simp at h1
  · refine ⟨signedPerm 0 1 (-1) 0 (by norm_num), by simp [signedPerm_apply],
      Or.inl (by simp [signedPerm_apply]), fun h1 h2 ↦ ?_⟩
    simp at h1
  · refine ⟨signedPerm 0 1 1 0 (by norm_num), by simp [signedPerm_apply],
      Or.inr (by simp [signedPerm_apply]), fun h1 h2 ↦ ?_⟩
    simp at h1
  · refine ⟨signedPerm 0 (-1) 1 0 (by norm_num), by simp [signedPerm_apply],
      Or.inl (by simp [signedPerm_apply]), fun h1 h2 ↦ ?_⟩
    simp at h1
  · refine ⟨signedPerm 0 (-1) (-1) 0 (by norm_num), by simp [signedPerm_apply],
      Or.inl (by simp [signedPerm_apply]), fun h1 h2 ↦ ?_⟩
    simp at h1
  · refine ⟨signedPerm 0 (-1) 1 0 (by norm_num), by simp [signedPerm_apply],
      Or.inr (by simp [signedPerm_apply]), fun h1 h2 ↦ ?_⟩
    simp at h1

/-- The profile of the curve in a vertex chart: `|u|` at a corner and `0` at a straight vertex. -/
def profile (corner : Bool) (u : ℝ) : ℝ := if corner then |u| else 0

/-- The shear `(x, y) ↦ (x - y, x + y)`, which carries the quadrant corner to the graph of `|·|`. -/
noncomputable def shear : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.ofContinuousLinearMap (mat2 1 (-1) 1 1)
    (mat2 (1 / 2) (1 / 2) (-(1 / 2)) (1 / 2))
    (ContinuousLinearMap.ext fun p ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, mat2_apply]
      ext <;> ring)
    (ContinuousLinearMap.ext fun p ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, mat2_apply]
      ext <;> ring)

/-- The action of the shear. -/
theorem shear_apply (p : ℝ × ℝ) : shear p = (p.1 - p.2, p.1 + p.2) := by
  rw [shear, ContinuousLinearEquiv.coe_ofContinuousLinearMap, mat2_apply]
  ext <;> ring

/-- Two distinct axis directions are carried onto the two branches of a profile graph. -/
theorem exists_profileEquiv {a b : ℝ × ℝ} (ha : a ∈ axisDirs) (hb : b ∈ axisDirs) (hab : a ≠ b) :
    ∃ (L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) (corner : Bool), (∀ s : ℝ, 0 ≤ s →
      L (s • a) = (s, profile corner s) ∧ L (s • b) = (-s, profile corner (-s))) ∧
      (a.2 = 0 → b.2 = 0 → corner = false) := by
  obtain ⟨A, hAa, hAb, hstr⟩ := exists_signedPerm ha hb hab
  rcases hAb with hAb | hAb
  · refine ⟨A.trans shear, true, fun s hs ↦ ⟨?_, ?_⟩, fun h1 h2 ↦ ?_⟩
    · simp [map_smul, hAa, shear_apply, profile, abs_of_nonneg hs]
    · simp [map_smul, hAb, shear_apply, profile, abs_of_nonneg hs]
    · have := hAb.symm.trans (hstr h1 h2); simp at this
  · refine ⟨A, false, fun s hs ↦ ⟨?_, ?_⟩, fun _ _ ↦ rfl⟩
    · simp [map_smul, hAa, profile]
    · simp [map_smul, hAb, profile]

section CircleArc

open Real

/-- Arcs of length less than `2π` parametrize the circle injectively. -/
theorem circle_exp_injOn {δ : ℝ} (hδ : δ < π) (z₀ : Circle) :
    InjOn (fun θ ↦ z₀ * Circle.exp θ) (Icc (-δ) δ) := by
  intro x hx y hy h
  have h' : Circle.exp x = Circle.exp y := mul_left_cancel h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h'
  have hb : |(m : ℝ) * (2 * π)| < 2 * π := by
    rw [show (m : ℝ) * (2 * π) = x - y by linarith, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hm0 : m = 0 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hb
    have : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    rw [← Int.cast_abs] at this
    have : |m| < 1 := by exact_mod_cast this
    exact abs_eq_zero.1 (le_antisymm (by omega) (abs_nonneg m))
  rw [hm, hm0]; simp

/-- The base point does not lie on the complementary arc. -/
theorem notMem_arcCompl {δ : ℝ} (hδ0 : 0 < δ) (z₀ : Circle) :
    z₀ ∉ (fun θ ↦ z₀ * Circle.exp θ) '' Icc δ (2 * π - δ) := by
  rintro ⟨θ, hθ, h⟩
  have h1 : Circle.exp θ = Circle.exp 0 := by
    rw [Circle.exp_zero]; exact mul_eq_left.1 h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  rw [zero_add] at hm
  rcases le_or_gt m 0 with h0 | h0
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast h0
    nlinarith [hθ.1, Real.pi_pos]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
    nlinarith [hθ.2, Real.pi_pos]

/-- A point off the complementary arc lies on the open arc around the base point. -/
theorem exists_mem_arc {δ : ℝ} (hδ : δ < π) (z₀ w : Circle)
    (hw : w ∉ (fun θ ↦ z₀ * Circle.exp θ) '' Icc δ (2 * π - δ)) :
    ∃ θ ∈ Ioo (-δ) δ, w = z₀ * Circle.exp θ := by
  obtain ⟨θ', hθ'⟩ := Circle.exp_surjective (z₀⁻¹ * w)
  have hw' : w = z₀ * Circle.exp θ' := by rw [hθ', mul_inv_cancel_left]
  set θ := toIcoMod two_pi_pos (-δ) θ'
  have hθ : θ ∈ Ico (-δ) (-δ + 2 * π) := toIcoMod_mem_Ico _ _ _
  have he : Circle.exp θ = Circle.exp θ' := by
    rw [Circle.exp_eq_exp]
    refine ⟨-toIcoDiv two_pi_pos (-δ) θ', ?_⟩
    have := toIcoMod_add_toIcoDiv_zsmul two_pi_pos (-δ) θ'
    rw [zsmul_eq_mul] at this
    push_cast
    linarith
  rw [← he] at hw'
  by_cases h1 : δ ≤ θ
  · exact absurd ⟨θ, ⟨h1, by linarith [hθ.2]⟩, hw'.symm⟩ hw
  by_cases h2 : θ = -δ
  · refine absurd ⟨2 * π - δ, ⟨by linarith, le_rfl⟩, ?_⟩ hw
    change z₀ * Circle.exp (2 * π - δ) = w
    rw [hw', h2, show 2 * π - δ = -δ + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi,
      mul_one]
  exact ⟨θ, ⟨lt_of_le_of_ne hθ.1 (Ne.symm h2), not_le.1 h1⟩, hw'⟩

end CircleArc

/-- The open parameter interval of an edge of the curve. -/
abbrev edgeInterior : TopologicalSpace.Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩

/-- Restrict a closed parametrized arc to its open part. -/
def edgeInteriorMap {S : Type*} [TopologicalSpace S] (γ : C(I, S)) (t : edgeInterior) : S :=
  γ ⟨t.val, t.property.1.le, t.property.2.le⟩

section Profiles

/-- Model smoothing of `|x|` at the scale `ε`. -/
def cornerModel (ε x : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + ε ^ 2 * Real.smoothTransition (1 - x ^ 2 / ε ^ 2))

/-- The corner model is `C^∞` for a positive rounding radius: the smooth cutoff vanishes where
`x²` is small, so the radicand is everywhere positive and `ContDiff.sqrt` applies. -/
theorem contDiff_cornerModel {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (cornerModel ε) := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => (1 : ℝ) - x ^ 2 / ε ^ 2) :=
    contDiff_const.sub ((contDiff_id.pow 2).div_const _)
  have h2 : ContDiff ℝ ∞
      (fun x : ℝ => x ^ 2 + ε ^ 2 * Real.smoothTransition (1 - x ^ 2 / ε ^ 2)) :=
    (contDiff_id.pow 2).add (contDiff_const.mul (Real.smoothTransition.contDiff.comp h1))
  apply h2.sqrt
  intro x
  by_cases hx : x = 0
  · subst x
    simp only [pow_two]
    rw [zero_mul, zero_div, sub_zero, Real.smoothTransition.one_of_one_le le_rfl, mul_one,
      zero_add]
    exact mul_ne_zero (ne_of_gt hε) (ne_of_gt hε)
  · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx)
      (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _))).ne'

/-- Outside the rounding band the model coincides with the absolute value, so the spliced
curve agrees with the original corner arcs outside the corner disk. -/
theorem cornerModel_eq_abs {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ |x|) :
    cornerModel ε x = |x| := by
  have hsq : ε ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ hε.le hx 2
  have harg : 1 - x ^ 2 / ε ^ 2 ≤ 0 :=
    sub_nonpos.mpr ((le_div_iff₀ (sq_pos_of_pos hε)).mpr (by simpa [one_mul] using hsq))
  rw [cornerModel, Real.smoothTransition.zero_of_nonpos harg, mul_zero, add_zero,
    Real.sqrt_sq_eq_abs]


/-- The corner model is nonnegative. -/
theorem cornerModel_nonneg (ε x : ℝ) : 0 ≤ cornerModel ε x := Real.sqrt_nonneg _

/-- The corner model exceeds `|x|` by at most `ε`. -/
theorem cornerModel_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) : cornerModel ε x ≤ |x| + ε := by
  rw [cornerModel, Real.sqrt_le_left (by positivity)]
  have h1 := Real.smoothTransition.le_one (1 - x ^ 2 / ε ^ 2)
  have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  nlinarith [abs_nonneg x, sq_nonneg ε]

/-- The rounded profile: the corner model at a corner and `0` at a straight vertex. -/
def rprofile (corner : Bool) (ε u : ℝ) : ℝ := if corner then cornerModel ε u else 0

/-- The interpolation between the profile and the rounded profile. -/
def gprof (corner : Bool) (ε t u : ℝ) : ℝ := (1 - t) * profile corner u + t * rprofile corner ε u

/-- At time `0` the interpolated profile is the original profile. -/
theorem gprof_zero (corner : Bool) (ε u : ℝ) : gprof corner ε 0 u = profile corner u := by
  simp [gprof]

/-- At time `1` the interpolated profile is the rounded profile. -/
theorem gprof_one (corner : Bool) (ε u : ℝ) : gprof corner ε 1 u = rprofile corner ε u := by
  simp [gprof]

/-- Outside the rounding band the interpolated profile is the original profile. -/
theorem gprof_of_le {corner : Bool} {ε : ℝ} (hε : 0 < ε) (t : ℝ) {u : ℝ} (hu : ε ≤ |u|) :
    gprof corner ε t u = profile corner u := by
  cases corner
  · simp [gprof, rprofile, profile]
  · simp only [gprof, rprofile, profile, ite_true, cornerModel_eq_abs hε hu]
    ring

/-- The interpolated profile is nonnegative. -/
theorem gprof_nonneg (corner : Bool) (ε : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    0 ≤ gprof corner ε t u := by
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  cases corner <;> simp only [gprof, rprofile, profile, Bool.false_eq_true, ite_false, ite_true]
  · simp
  · have := cornerModel_nonneg ε u
    have := abs_nonneg u
    nlinarith [ht.1]

/-- The interpolated profile exceeds `|u|` by at most `ε`. -/
theorem gprof_le (corner : Bool) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (u : ℝ) : gprof corner ε t u ≤ |u| + ε := by
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  cases corner <;> simp only [gprof, rprofile, profile, Bool.false_eq_true, ite_false, ite_true]
  · simp only [mul_zero, add_zero]; positivity
  · have := cornerModel_le hε u
    nlinarith [ht.1]

/-- The interpolated profile is jointly continuous in time and position. -/
theorem continuous_gprof (corner : Bool) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun q : ℝ × ℝ ↦ gprof corner ε q.1 q.2 := by
  have hc : Continuous (cornerModel ε) := (contDiff_cornerModel hε).continuous
  cases corner <;> simp only [gprof, rprofile, profile, Bool.false_eq_true, ite_false, ite_true]
  · fun_prop
  · fun_prop

/-- The rounded profile is smooth. -/
theorem contDiff_rprofile (corner : Bool) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (rprofile corner ε) := by
  cases corner
  · exact contDiff_const
  · exact contDiff_cornerModel hε

end Profiles

section Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]


/-- Reading `E¹ × E¹` as `ℝ × ℝ`. -/
noncomputable def pairEquiv :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] ℝ × ℝ :=
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  e.prodCongr e

/-- The action of `pairEquiv`. -/
theorem pairEquiv_apply (a b : EuclideanSpace ℝ (Fin 1)) : pairEquiv (a, b) = (a 0, b 0) := rfl

/-- A crossing chart at a vertex: a local diffeomorphism to the plane sending the vertex to `0`
and the curve near it into the coordinate axes. -/
theorem exists_axisChart {K : Set S} {p : S} {f : S → Circle × Circle}
    (hf : IsLocalDiffeomorphAt (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ f p)
    (hK : ∀ᶠ q in 𝓝[K] p, (f q).1 = (f p).1 ∨ (f q).2 = (f p).2) :
    ∃ F : S → ℝ × ℝ, IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ F p ∧ F p = 0 ∧
      ∀ᶠ q in 𝓝[K] p, (F q).1 = 0 ∨ (F q).2 = 0 := by
  set χ := extChartAt ((𝓡 1).prod (𝓡 1)) (f p)
  let T : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℝ × ℝ :=
    fun z ↦ pairEquiv z - pairEquiv (χ (f p))
  refine ⟨T ∘ χ ∘ f, ?_, by simp [T], ?_⟩
  · have hT : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
        𝓘(ℝ, ℝ × ℝ) ∞ T (χ (f p)) := by
      let D : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃ₘ^∞⟮
          𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), 𝓘(ℝ, ℝ × ℝ)⟯ ℝ × ℝ :=
        { toEquiv := (pairEquiv.toEquiv).trans (Equiv.subRight (pairEquiv (χ (f p))))
          contMDiff_toFun := (pairEquiv.contDiff.sub contDiff_const).contMDiff
          contMDiff_invFun := (pairEquiv.symm.contDiff.comp
            (contDiff_id.add contDiff_const)).contMDiff }
      exact D.isLocalDiffeomorph _
    have hχ : IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ∞ χ (f p) :=
      TauCeti.isLocalDiffeomorphAt_extChartAt_self (f p)
    exact IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.comp (hf := hf) (hg := hχ))
      (hg := hT)
  · filter_upwards [hK] with q hq
    simp only [T, comp_apply, χ, extChartAt_prod, PartialEquiv.prod_coe, Prod.fst_sub,
      Prod.snd_sub]
    rcases hq with h | h
    · left; rw [show (f q).1 = (f p).1 from h]; simp [pairEquiv_apply]
    · right; rw [show (f q).2 = (f p).2 from h]; simp [pairEquiv_apply]


/-- The box `(-ρ, ρ) × (-3ρ, 3ρ)` in the plane. -/
def box (ρ : ℝ) : Set (ℝ × ℝ) := Ioo (-ρ) ρ ×ˢ Ioo (-(3 * ρ)) (3 * ρ)

/-- Boxes are open. -/
theorem isOpen_box (ρ : ℝ) : IsOpen (box ρ) := isOpen_Ioo.prod isOpen_Ioo


/-- A chart in which the curve `K` is the graph of `profile corner` over `(-ρ, ρ)`. -/
structure VertexChart (K : Set S) (p : S) (U : Set S) where
  /-- The chart. -/
  φ : OpenPartialHomeomorph S (ℝ × ℝ)
  /-- The half-width of the box. -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  /-- Whether the vertex is a corner. -/
  corner : Bool
  map_p : φ p = 0
  mem_source : p ∈ φ.source
  source_subset : φ.source ⊆ U
  target_eq : φ.target = box ρ
  smooth : ∀ z ∈ φ.source, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ φ z
  smooth_symm : ∀ z ∈ φ.target, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ φ.symm z
  mem_iff : ∀ z ∈ φ.source, z ∈ K ↔ (φ z).2 = profile corner (φ z).1

/-- A box lies in a ball of three times its half-width. -/
theorem box_subset_ball {ρ r : ℝ} (h : 3 * ρ < r) : box ρ ⊆ Metric.ball 0 r := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
  have : 0 ≤ ρ := by linarith [hx.1, hx.2]
  exact ⟨by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2],
    by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]⟩

/-- An open partial homeomorphism with prescribed source, given by a homeomorphism onto a box. -/
def boxChart (Φ : OpenPartialHomeomorph S (ℝ × ℝ)) (L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) (V : Set S)
    (hV : IsOpen V) (ρ : ℝ) (hsub : box ρ ⊆ L.symm ⁻¹' (Φ.target ∩ Φ.symm ⁻¹' V)) :
    OpenPartialHomeomorph S (ℝ × ℝ) where
  toFun z := L (Φ z)
  invFun y := Φ.symm (L.symm y)
  source := Φ.source ∩ V ∩ (fun z ↦ L (Φ z)) ⁻¹' box ρ
  target := box ρ
  map_source' z hz := hz.2
  map_target' y hy := by
    have h := hsub hy
    refine ⟨⟨Φ.map_target h.1, h.2⟩, ?_⟩
    simpa [Φ.right_inv h.1] using hy
  left_inv' z hz := by simp [Φ.left_inv hz.1.1]
  right_inv' y hy := by simp [Φ.right_inv (hsub hy).1]
  open_source := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (Φ.open_source.inter hV) (isOpen_box ρ)
    exact (L.continuous.comp_continuousOn Φ.continuousOn).mono inter_subset_left
  open_target := isOpen_box ρ
  continuousOn_toFun :=
    (L.continuous.comp_continuousOn Φ.continuousOn).mono fun _ hz ↦ hz.1.1
  continuousOn_invFun :=
    Φ.continuousOn_symm.comp L.symm.continuous.continuousOn fun _ hy ↦ (hsub hy).1

/-- A box chart at a point of an embedded circle, from a local diffeomorphism carrying the circle
into the coordinate axes. The chart is straight when the circle is carried into the first axis. -/
theorem exists_vertexChart [T2Space S] {c : C(Circle, S)} (hc : IsEmbedding c) {p : S}
    (hp : p ∈ range c) {F : S → ℝ × ℝ} (hF : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ F p)
    (hF0 : F p = 0) (hax : ∀ᶠ q in 𝓝[range c] p, (F q).1 = 0 ∨ (F q).2 = 0) {U : Set S}
    (hU : IsOpen U) (hpU : p ∈ U) : ∃ V : VertexChart (range c) p U,
      (∀ᶠ q in 𝓝[range c] p, (F q).2 = 0) → V.corner = false := by
  obtain ⟨z₀, rfl⟩ := hp
  obtain ⟨Φ, hpΦ, -, hFΦ⟩ := hF.exists_partialDiffeomorph_eqOn isOpen_univ (mem_univ _)
  set Ψ := Φ.toOpenPartialHomeomorph with hΨdef
  have hpΨ : c z₀ ∈ Ψ.source := hpΦ
  have hFΨ : EqOn F Ψ Ψ.source := fun z hz ↦ by simpa [Ψ] using hFΦ hz
  obtain ⟨W₁, hW₁o, hpW₁, hW₁⟩ := mem_nhdsWithin.1 hax
  set W := W₁ ∩ Ψ.source ∩ U with hWdef
  have hWo : IsOpen W := (hW₁o.inter Ψ.open_source).inter hU
  have hpW : c z₀ ∈ W := ⟨⟨hpW₁, hpΨ⟩, hpU⟩
  set γ : ℝ → S := fun θ ↦ c (z₀ * Circle.exp θ) with hγ
  have hγc : Continuous γ := c.continuous.comp (continuous_const.mul Circle.exp.continuous)
  have hγ0 : γ 0 = c z₀ := by simp [hγ]
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 (hWo.preimage hγc) 0 (by simpa [hγ0] using hpW)
  set δ := min (ε / 2) (Real.pi / 2) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by linarith [Real.pi_pos])
  have hδπ : δ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hγW : ∀ θ ∈ Icc (-δ) δ, γ θ ∈ W := fun θ hθ ↦ hεW (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have : δ ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith [hθ.1, hθ.2])
  set β : ℝ → ℝ × ℝ := fun θ ↦ Ψ (γ θ) with hβ
  have hβc : ContinuousOn β (Icc (-δ) δ) :=
    Ψ.continuousOn_toFun.comp hγc.continuousOn fun θ hθ ↦ (hγW θ hθ).1.2
  have hβi : InjOn β (Icc (-δ) δ) := fun x hx y hy h ↦
    circle_exp_injOn hδπ z₀ hx hy (hc.injective
      (Ψ.injOn (hγW x hx).1.2 (hγW y hy).1.2 h))
  have hβF : ∀ θ ∈ Icc (-δ) δ, β θ = F (γ θ) := fun θ hθ ↦ (hFΨ (hγW θ hθ).1.2).symm
  have hβ0 : β 0 = 0 := by
    rw [hβF 0 ⟨by linarith, hδ.le⟩, hγ0, hF0]
  have hβax : ∀ θ ∈ Icc (-δ) δ, (β θ).1 = 0 ∨ (β θ).2 = 0 := fun θ hθ ↦ by
    rw [hβF θ hθ]; exact hW₁ ⟨(hγW θ hθ).1.1, ⟨_, rfl⟩⟩
  obtain ⟨a, b, ha, hb, hab, hA, hB⟩ := exists_rays hδ hβc hβi hβ0 hβax
  obtain ⟨L, corner, hL, hLstr⟩ := exists_profileEquiv ha hb hab
  -- the far part of the curve
  set C : Set S := c '' ((fun θ ↦ z₀ * Circle.exp θ) '' Icc δ (2 * Real.pi - δ)) with hC
  have hCc : IsClosed C :=
    ((isCompact_Icc.image (continuous_const.mul Circle.exp.continuous)).image
      c.continuous).isClosed
  have hpC : c z₀ ∉ C := by
    rintro ⟨w, hw, h⟩
    rw [hc.injective h] at hw
    exact notMem_arcCompl hδ z₀ hw
  set V := W ∩ Cᶜ
  have hVo : IsOpen V := hWo.inter hCc.isOpen_compl
  set O := L.symm ⁻¹' (Ψ.target ∩ Ψ.symm ⁻¹' V)
  have hOo : IsOpen O :=
    (Ψ.continuousOn_symm.isOpen_inter_preimage Ψ.open_target hVo).preimage L.symm.continuous
  have h0O : (0 : ℝ × ℝ) ∈ O := by
    have hΨp : Ψ (c z₀) = 0 := by rw [← hFΨ hpΨ, hF0]
    simp only [O, mem_preimage, map_zero, mem_inter_iff]
    rw [← hΨp]
    exact ⟨Ψ.map_source hpΨ, by rw [Ψ.left_inv hpΨ]; exact ⟨hpW, hpC⟩⟩
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hOo 0 h0O
  have hβδ : β δ ≠ 0 := fun h ↦ hδ.ne' (hβi ⟨by linarith, le_rfl⟩ ⟨by linarith, hδ.le⟩
    (h.trans hβ0.symm))
  have hβδ' : β (-δ) ≠ 0 := fun h ↦ (by linarith : -δ ≠ 0) (hβi ⟨le_rfl, by linarith⟩
    ⟨by linarith, hδ.le⟩ (h.trans hβ0.symm))
  set ρ := min (r / 4) (min ‖β δ‖ ‖β (-δ)‖) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (lt_min (norm_pos_iff.2 hβδ) (norm_pos_iff.2 hβδ'))
  have hsub : box ρ ⊆ O := (box_subset_ball (by
    have : ρ ≤ r / 4 := min_le_left _ _
    linarith)).trans hrO
  have hρa : ρ ≤ ‖β δ‖ := (min_le_right _ _).trans (min_le_left _ _)
  have hρb : ρ ≤ ‖β (-δ)‖ := (min_le_right _ _).trans (min_le_right _ _)
  have hΨ0 : Ψ (c z₀) = 0 := by rw [← hFΨ hpΨ, hF0]
  have hprof0 : profile corner 0 = 0 := by cases corner <;> simp [profile]
  let φ := boxChart Ψ L V hVo ρ hsub
  have hφ : ∀ z, φ z = L (Ψ z) := fun _ ↦ rfl
  have hφs : ∀ y, φ.symm y = Ψ.symm (L.symm y) := fun _ ↦ rfl
  -- points of the curve near the vertex lie on the graph
  have hβL : ∀ θ ∈ Ioo (-δ) δ, (L (β θ)).2 = profile corner (L (β θ)).1 := by
    intro θ hθ
    rcases lt_trichotomy θ 0 with h | rfl | h
    · rw [hB θ ⟨hθ.1.le, h⟩, (hL _ (norm_nonneg _)).2]
    · simp [hβ0, hprof0]
    · rw [hA θ ⟨h, hθ.2.le⟩, (hL _ (norm_nonneg _)).1]
  -- every point of the graph in the box is on the curve
  have hgraph : ∀ u : ℝ, |u| < ρ → ∃ θ ∈ Icc (-δ) δ, L (β θ) = (u, profile corner u) := by
    intro u hu
    have hn : ContinuousOn (fun θ ↦ ‖β θ‖) (Icc (-δ) δ) := hβc.norm
    rcases le_or_gt 0 u with h0 | h0
    · have hmem : u ∈ Icc ‖β 0‖ ‖β δ‖ := by
        rw [hβ0, norm_zero]; exact ⟨h0, by linarith [abs_lt.1 hu]⟩
      obtain ⟨θ, hθ, hθu⟩ := intermediate_value_Icc hδ.le
        (hn.mono (Icc_subset_Icc (by linarith) le_rfl)) hmem
      have hθu : ‖β θ‖ = u := hθu
      refine ⟨θ, ⟨by linarith [hθ.1], hθ.2⟩, ?_⟩
      rcases eq_or_lt_of_le hθ.1 with h | h
      · have hu0 : u = 0 := by rw [← hθu, ← h, hβ0, norm_zero]
        rw [← h, hβ0, map_zero, hu0, hprof0]; rfl
      · rw [hA θ ⟨h, hθ.2⟩, (hL _ (norm_nonneg _)).1, hθu]
    · have hmem : -u ∈ Icc ‖β 0‖ ‖β (-δ)‖ := by
        rw [hβ0, norm_zero]; exact ⟨by linarith, by linarith [abs_lt.1 hu]⟩
      obtain ⟨θ, hθ, hθu⟩ := intermediate_value_Icc' (by linarith : -δ ≤ 0)
        (hn.mono (Icc_subset_Icc le_rfl (by linarith))) hmem
      have hθu : ‖β θ‖ = -u := hθu
      refine ⟨θ, ⟨hθ.1, by linarith [hθ.2]⟩, ?_⟩
      rcases eq_or_lt_of_le hθ.2 with h | h
      · rw [h, hβ0, norm_zero] at hθu; linarith
      · rw [hB θ ⟨hθ.1, h⟩, (hL _ (norm_nonneg _)).2, hθu, neg_neg]
  refine ⟨⟨φ, ρ, hρ, corner, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩, fun hs ↦ ?_⟩
  rotate_left 6
  · -- the rays lie on the first axis
    have hγt : Tendsto γ (𝓝 0) (𝓝[range c] (c z₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ0 ▸ hγc.tendsto 0, Eventually.of_forall fun θ ↦ ⟨_, rfl⟩⟩
    have hev := hγt.eventually hs
    have hsmall : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo 0 δ ∧ (F (γ θ)).2 = 0 :=
      Filter.Eventually.and (show ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo 0 δ from Ioo_mem_nhdsGT hδ)
        (nhdsWithin_le_nhds hev)
    have hsmall' : ∀ᶠ θ in 𝓝[<] (0 : ℝ), θ ∈ Ioo (-δ) 0 ∧ (F (γ θ)).2 = 0 :=
      Filter.Eventually.and (show ∀ᶠ θ in 𝓝[<] (0 : ℝ), θ ∈ Ioo (-δ) 0 from
        Ioo_mem_nhdsLT (by linarith)) (nhdsWithin_le_nhds hev)
    obtain ⟨θ, hθ, hθ2⟩ := hsmall.exists
    obtain ⟨θ', hθ', hθ2'⟩ := hsmall'.exists
    have hm : θ ∈ Icc (-δ) δ := ⟨by linarith [hθ.1], hθ.2.le⟩
    have hm' : θ' ∈ Icc (-δ) δ := ⟨hθ'.1.le, by linarith [hθ'.2]⟩
    have hn : β θ ≠ 0 := fun h ↦ hθ.1.ne' (hβi hm ⟨by linarith, hδ.le⟩ (h.trans hβ0.symm))
    have hn' : β θ' ≠ 0 := fun h ↦ hθ'.2.ne (hβi hm' ⟨by linarith, hδ.le⟩ (h.trans hβ0.symm))
    have e1 := hA θ ⟨hθ.1, hθ.2.le⟩
    have e2 := hB θ' ⟨hθ'.1.le, hθ'.2⟩
    rw [← hβF θ hm] at hθ2
    rw [← hβF θ' hm'] at hθ2'
    refine hLstr ?_ ?_
    · have : (β θ).2 = ‖β θ‖ * a.2 := by simpa using congrArg Prod.snd e1
      rw [hθ2] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (norm_ne_zero_iff.2 hn)
    · have : (β θ').2 = ‖β θ'‖ * b.2 := by simpa using congrArg Prod.snd e2
      rw [hθ2'] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (norm_ne_zero_iff.2 hn')
  · rw [hφ, hΨ0, map_zero]
  · refine ⟨⟨hpΨ, hpW, hpC⟩, ?_⟩
    change L (Ψ (c z₀)) ∈ box ρ
    rw [hΨ0, map_zero]
    refine ⟨⟨neg_lt_zero.2 hρ, hρ⟩, ?_, ?_⟩ <;> simp <;> linarith
  · exact fun z hz ↦ hz.1.2.1.2
  · intro z hz
    have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ Φ z :=
      Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hz.1.1)
    exact L.contDiff.contMDiff.contMDiffAt.comp z h1
  · intro y hy
    have hy' := hsub hy
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Φ.symm (L.symm y) :=
      Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy'.1)
    exact h1.comp y L.symm.contDiff.contMDiff.contMDiffAt
  · intro z hz
    constructor
    · rintro ⟨w, rfl⟩
      have hw : w ∉ (fun θ ↦ z₀ * Circle.exp θ) '' Icc δ (2 * Real.pi - δ) :=
        fun h ↦ hz.1.2.2 ⟨w, h, rfl⟩
      obtain ⟨θ, hθ, rfl⟩ := exists_mem_arc hδπ z₀ w hw
      exact hβL θ hθ
    · intro hzg
      have hbox : φ z ∈ box ρ := hz.2
      obtain ⟨θ, hθ, hθe⟩ := hgraph (φ z).1 (abs_lt.2 hbox.1)
      have : Ψ (γ θ) = Ψ z := by
        apply L.injective
        rw [show L (Ψ (γ θ)) = L (β θ) from rfl, hθe, ← hzg]
        rfl
      rw [← Ψ.injOn (hγW θ hθ).1.2 hz.1.1 this]
      exact ⟨_, rfl⟩

/-- A vertex chart at a crossing point of the curve. -/
theorem exists_vertexChart_of_cross [T2Space S] {c : C(Circle, S)} (hc : IsEmbedding c) {p : S}
    (hp : p ∈ range c) {f : S → Circle × Circle}
    (hf : IsLocalDiffeomorphAt (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ f p)
    (hK : ∀ᶠ q in 𝓝[range c] p, (f q).1 = (f p).1 ∨ (f q).2 = (f p).2) {U : Set S}
    (hU : IsOpen U) (hpU : p ∈ U) : Nonempty (VertexChart (range c) p U) := by
  obtain ⟨F, hF, hF0, hax⟩ := exists_axisChart hf hK
  obtain ⟨V, -⟩ := exists_vertexChart hc hp hF hF0 hax hU hpU
  exact ⟨V⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- An arc of the curve, parametrized injectively by an open interval, is open in the curve. -/
theorem exists_isOpen_inter_eq_image {c : C(Circle, S)} (hc : IsEmbedding c)
    {g : ℝ → S} {a b : ℝ} (hg : ContinuousOn g (Ioo a b)) (hinj : InjOn g (Ioo a b))
    (hgK : MapsTo g (Ioo a b) (range c)) : ∃ O : Set S, IsOpen O ∧ range c ∩ O = g '' Ioo a b := by
  classical
  let e := hc.toHomeomorph
  let f : ℝ → Circle := fun t ↦ if h : g t ∈ range c then e.symm ⟨g t, h⟩ else 1
  have hcf : ∀ t ∈ Ioo a b, c (f t) = g t := fun t ht ↦ by
    simp only [f, dite_eq_left (hgK ht)]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨g t, hgK ht⟩)
  have hfc : ContinuousOn f (Ioo a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Ioo a b).domRestrict f = fun t : Ioo a b ↦ e.symm ⟨g t, hgK t.property⟩ := by
      funext t; simp only [domRestrict_apply, f, dite_eq_left (hgK t.property)]
    rw [this]
    exact e.symm.continuous.comp (Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.1 hg) _)
  have hfi : InjOn f (Ioo a b) := fun s hs t ht h ↦
    hinj hs ht (by rw [← hcf s hs, ← hcf t ht, h])
  have hopen : IsOpen (f '' Ioo a b) :=
    isOpen_Ioo.image_of_continuousOn_of_injOn (E := ℝ) (F := EuclideanSpace ℝ (Fin 1)) hfc hfi
      (by simp)
  obtain ⟨O, hO, hOf⟩ := hc.isInducing.isOpen_iff.1 hopen
  refine ⟨O, hO, ?_⟩
  ext q
  constructor
  · rintro ⟨⟨w, rfl⟩, hq⟩
    obtain ⟨t, ht, rfl⟩ : w ∈ f '' Ioo a b := hOf ▸ hq
    exact ⟨t, ht, (hcf t ht).symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨hgK ht, ?_⟩
    rw [← hcf t ht]
    change f t ∈ c ⁻¹' O
    rw [hOf]; exact ⟨t, ht, rfl⟩

/-- A straight chart at an interior point of a regular edge of the curve. -/
theorem exists_edgeChart [T2Space S] [IsManifold (𝓡 2) ∞ S] {c : C(Circle, S)}
    (hc : IsEmbedding c) {γ : C(I, S)} (hγ : IsEmbedding γ) (hγK : range γ ⊆ range c)
    (hreg : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (edgeInteriorMap γ))
    (himm : ∀ t, Injective (mfderiv 𝓘(ℝ) (𝓡 2) (edgeInteriorMap γ) t)) (t : edgeInterior)
    {O : Set S} (hO : IsOpen O) (hxO : edgeInteriorMap γ t ∈ O) :
    ∃ V : VertexChart (range c) (edgeInteriorMap γ t) O, V.corner = false := by
  set f := edgeInteriorMap γ with hfdef
  have hI : Manifold.IsImmersionAt 𝓘(ℝ) (𝓡 2) ∞ f t :=
    (hreg.contMDiffOn (s := univ)).isImmersionAt_of_injective_mfderiv_of_isInteriorPoint
      isOpen_univ (mem_univ t) (by simp) BoundarylessManifold.isInteriorPoint
      BoundarylessManifold.isInteriorPoint (himm t)
  set ψ := hI.codChart
  set δc := hI.domChart
  set A := hI.equiv
  have : FiniteDimensional ℝ (ℝ × hI.complement) := A.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ hI.complement :=
    Module.Finite.of_injective (LinearMap.inr ℝ ℝ hI.complement) LinearMap.inr_injective
  have hrk : Module.finrank ℝ hI.complement = Module.finrank ℝ ℝ := by
    have h1 := A.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self] at h1
    rw [Module.finrank_self]; omega
  let κ : hI.complement ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq hrk
  let M : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    A.symm.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr κ)
  have hM : ∀ u : ℝ, M (A (u, 0)) = (u, 0) := fun u ↦ by simp [M]
  -- the curve in the immersion charts
  have hwr : ∀ s ∈ δc.source, ψ (f s) = A (δc s, 0) := by
    intro s hs
    have hmem : δc s ∈ (δc.extend 𝓘(ℝ)).target := by
      rw [OpenPartialHomeomorph.extend_target']
      simpa using δc.map_source hs
    have h := hI.writtenInCharts hmem
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      comp_apply, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq] at h
    rwa [show hI.domChart.symm (δc s) = s from δc.left_inv hs] at h
  set x := f t
  let F : S → ℝ × ℝ := fun q ↦ M (ψ q) - M (ψ x)
  have hxψ : x ∈ ψ.source := hI.mem_codChart_source
  have hF : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ F x := by
    have hψd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ψ x :=
      ψ.isLocalDiffeomorphAt_of_mem_maximalAtlas hI.codChart_mem_maximalAtlas hxψ
    let Dm : EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ ℝ × ℝ :=
      { toEquiv := M.toEquiv.trans (Equiv.subRight (M (ψ x)))
        contMDiff_toFun := (M.contDiff.sub contDiff_const).contMDiff
        contMDiff_invFun := (M.symm.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff }
    exact IsLocalDiffeomorphAt.comp (hf := hψd) (hg := Dm.isLocalDiffeomorph _)
  have hF0 : F x = 0 := sub_self _
  -- an interval of parameters inside the domain chart
  have hQ : IsOpen (Subtype.val '' δc.source : Set ℝ) :=
    edgeInterior.isOpen.isOpenMap_subtypeVal _ δc.open_source
  obtain ⟨η, hη, hηQ⟩ := Metric.isOpen_iff.1 hQ t.val ⟨t, hI.mem_domChart_source, rfl⟩
  set J := Ioo (t.val - η) (t.val + η)
  have hJ : J ⊆ Subtype.val '' δc.source := fun r hr ↦ hηQ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have hJI : ∀ r ∈ J, r ∈ Ioo (0 : ℝ) 1 := fun r hr ↦ by
    obtain ⟨s, -, rfl⟩ := hJ hr; exact s.property
  let g : ℝ → S := fun r ↦ γ (projIcc 0 1 zero_le_one r)
  have hgf : ∀ s : edgeInterior, g s.val = f s := fun s ↦ by
    simp only [g, hfdef, edgeInteriorMap, projIcc_of_mem _ ⟨s.property.1.le, s.property.2.le⟩]
  have hgc : ContinuousOn g J := (γ.continuous.comp continuous_projIcc).continuousOn
  have hgi : InjOn g J := fun r hr r' hr' h ↦ by
    have := congrArg Subtype.val (hγ.injective h)
    rwa [projIcc_of_mem _ ⟨(hJI r hr).1.le, (hJI r hr).2.le⟩,
      projIcc_of_mem _ ⟨(hJI r' hr').1.le, (hJI r' hr').2.le⟩] at this
  have hgK : MapsTo g J (range c) := fun r _ ↦ hγK ⟨_, rfl⟩
  obtain ⟨O', hO', hO'eq⟩ := exists_isOpen_inter_eq_image hc hgc hgi hgK
  have hxK : x ∈ range c := hγK ⟨_, rfl⟩
  have hstr : ∀ᶠ q in 𝓝[range c] x, (F q).2 = 0 := by
    have hxO' : x ∈ O' := by
      have : x ∈ g '' J := ⟨t.val, ⟨by linarith, by linarith⟩, hgf t⟩
      rw [← hO'eq] at this; exact this.2
    refine mem_nhdsWithin.2 ⟨O', hO', hxO', fun q hq ↦ ?_⟩
    obtain ⟨r, hr, rfl⟩ : q ∈ g '' J := hO'eq ▸ ⟨hq.2, hq.1⟩
    obtain ⟨s, hs, rfl⟩ := hJ hr
    change (M (ψ (g s.val)) - M (ψ x)).2 = 0
    rw [hgf s, hwr s hs, hwr t hI.mem_domChart_source, hM, hM]
    simp
  obtain ⟨V, hV⟩ := exists_vertexChart hc hxK hF hF0 (hstr.mono fun _ h ↦ Or.inr h) hO hxO
  exact ⟨V, hV hstr⟩

namespace VertexChart

variable {K : Set S} {p : S} {U : Set S} (V : VertexChart K p U)

/-- The rounding radius of a vertex chart. -/
def ε : ℝ := V.ρ / 2

/-- The rounding radius is positive. -/
theorem ε_pos : 0 < V.ε := half_pos V.ρ_pos

/-- The rounded point over the first coordinate of `z`, at time `t`. -/
def move (t : ℝ) (z : S) : S := V.φ.symm ((V.φ z).1, gprof V.corner V.ε t (V.φ z).1)

/-- The interpolated graph over the box stays in the box. -/
theorem mem_box {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : |u| < V.ρ) :
    (u, gprof V.corner V.ε t u) ∈ box V.ρ := by
  have h1 := gprof_nonneg V.corner V.ε ht u
  have h2 := gprof_le V.corner V.ε_pos ht u
  have h3 : V.ε = V.ρ / 2 := rfl
  have hρ := V.ρ_pos
  exact ⟨abs_lt.1 hu, by linarith, by linarith⟩

/-- The first coordinate of a point of the chart is bounded by the half-width. -/
theorem fst_lt {z : S} (hz : z ∈ V.φ.source) : |(V.φ z).1| < V.ρ := by
  have := V.φ.map_source hz
  rw [V.target_eq] at this
  exact abs_lt.2 this.1

/-- The rounded point over a point of the chart lies in the chart target. -/
theorem mem_target {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : S} (hz : z ∈ V.φ.source) :
    ((V.φ z).1, gprof V.corner V.ε t (V.φ z).1) ∈ V.φ.target := by
  rw [V.target_eq]; exact V.mem_box ht (V.fst_lt hz)

/-- Rounding stays in the chart source. -/
theorem move_mem_source {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : S} (hz : z ∈ V.φ.source) :
    V.move t z ∈ V.φ.source :=
  V.φ.map_target (V.mem_target ht hz)

/-- The chart coordinates of a rounded point. -/
theorem apply_move {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : S} (hz : z ∈ V.φ.source) :
    V.φ (V.move t z) = ((V.φ z).1, gprof V.corner V.ε t (V.φ z).1) :=
  V.φ.right_inv (V.mem_target ht hz)

/-- At time `0` rounding fixes the curve. -/
theorem move_zero {z : S} (hz : z ∈ V.φ.source) (hzK : z ∈ K) : V.move 0 z = z := by
  have h := (V.mem_iff z hz).1 hzK
  rw [move, gprof_zero, ← h, Prod.mk.eta, V.φ.left_inv hz]

/-- Outside the rounding band rounding fixes the curve. -/
theorem move_of_le (t : ℝ) {z : S} (hz : z ∈ V.φ.source) (hzK : z ∈ K)
    (hle : V.ε ≤ |(V.φ z).1|) : V.move t z = z := by
  have h := (V.mem_iff z hz).1 hzK
  rw [move, gprof_of_le V.ε_pos t hle, ← h, Prod.mk.eta, V.φ.left_inv hz]

/-- Rounding is injective on the curve. -/
theorem move_injOn {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z z' : S} (hz : z ∈ V.φ.source)
    (hz' : z' ∈ V.φ.source) (hK : z ∈ K) (hK' : z' ∈ K) (h : V.move t z = V.move t z') :
    z = z' := by
  have h1 := congrArg (fun q ↦ (V.φ q).1) h
  simp only [V.apply_move ht hz, V.apply_move ht hz'] at h1
  apply V.φ.injOn hz hz'
  rw [← Prod.mk.eta (p := V.φ z), ← Prod.mk.eta (p := V.φ z'), (V.mem_iff z hz).1 hK,
    (V.mem_iff z' hz').1 hK', h1]

end VertexChart

section Rounding

variable {K : Set S} {ι : Type*} {p : ι → S} {U : ι → Set S} (V : ∀ i, VertexChart K (p i) (U i))

open Classical in
/-- The rounding map: inside a vertex chart, replace the profile by the interpolated profile. -/
def rmap (t : ℝ) (z : S) : S :=
  if h : ∃ i, z ∈ (V i).φ.source then (V h.choose).move t z else z

variable {V}

/-- Inside a vertex chart the rounding map is the rounding of that chart. -/
theorem rmap_eq (hdisj : Pairwise fun i j ↦ Disjoint (V i).φ.source (V j).φ.source) {i : ι}
    {z : S} (hz : z ∈ (V i).φ.source) (t : ℝ) : rmap V t z = (V i).move t z := by
  have h : ∃ i, z ∈ (V i).φ.source := ⟨i, hz⟩
  have hi : h.choose = i := by
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) h.choose_spec hz
  rw [rmap, dite_eq_left h, hi]

/-- Outside the vertex charts the rounding map is the identity. -/
theorem rmap_eq_self {z : S} (hz : ∀ i, z ∉ (V i).φ.source) (t : ℝ) : rmap V t z = z := by
  rw [rmap, dite_eq_right (by push Not; exact hz)]

/-- The compact part of the chart in which the rounding takes place. -/
def VertexChart.core {p : S} {U : Set S} (W : VertexChart K p U) : Set S :=
  W.φ.symm '' (Icc (-W.ε) W.ε ×ˢ Icc 0 W.ρ)

/-- The core box lies in the chart target. -/
theorem VertexChart.core_box {p : S} {U : Set S} (W : VertexChart K p U) :
    Icc (-W.ε) W.ε ×ˢ Icc 0 W.ρ ⊆ W.φ.target := by
  rintro ⟨u, w⟩ ⟨hu, hw⟩
  have h3 : W.ε = W.ρ / 2 := rfl
  have hρ := W.ρ_pos
  rw [W.target_eq]
  exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, by linarith [hw.1], by linarith [hw.2]⟩

/-- The core is compact. -/
theorem VertexChart.isCompact_core {p : S} {U : Set S} (W : VertexChart K p U) :
    IsCompact W.core :=
  (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (W.φ.continuousOn_symm.mono W.core_box)

/-- The core lies in the chart source. -/
theorem VertexChart.core_subset {p : S} {U : Set S} (W : VertexChart K p U) :
    W.core ⊆ W.φ.source := by
  rintro _ ⟨y, hy, rfl⟩; exact W.φ.map_target (W.core_box hy)

/-- A point of the chart over the rounding band with bounded height lies in the core. -/
theorem VertexChart.mem_core_of_le {p : S} {U : Set S} (W : VertexChart K p U) {z : S}
    (hz : z ∈ W.φ.source) {w : ℝ} (hw : (W.φ z).2 = w) (hw0 : 0 ≤ w) (hwρ : w ≤ W.ρ)
    (hle : |(W.φ z).1| ≤ W.ε) : z ∈ W.core :=
  ⟨W.φ z, ⟨abs_le.1 hle, hw ▸ ⟨hw0, hwρ⟩⟩, W.φ.left_inv hz⟩

/-- The profile is nonnegative. -/
theorem profile_nonneg (corner : Bool) (u : ℝ) : 0 ≤ profile corner u := by
  cases corner <;> simp [profile]

/-- The profile is at most `|u|`. -/
theorem profile_le (corner : Bool) (u : ℝ) : profile corner u ≤ |u| := by
  cases corner <;> simp [profile]

/-- Rounding fixes the points of the curve outside the cores. -/
theorem rmap_eq_self_of_notMem_core (hdisj : Pairwise fun i j ↦ Disjoint (V i).φ.source
    (V j).φ.source) {z : S} (hzK : z ∈ K) (hz : ∀ i, z ∉ (V i).core) (t : ℝ) :
    rmap V t z = z := by
  by_cases h : ∃ i, z ∈ (V i).φ.source
  · obtain ⟨i, hi⟩ := h
    rw [rmap_eq hdisj hi]
    refine (V i).move_of_le t hi hzK ?_
    by_contra hlt
    push Not at hlt
    have hm := ((V i).mem_iff z hi).1 hzK
    have h3 : (V i).ε = (V i).ρ / 2 := rfl
    have hle := profile_le (V i).corner ((V i).φ z).1
    have hρ := (V i).ρ_pos
    exact hz i ((V i).mem_core_of_le hi hm (profile_nonneg _ _) (by linarith) hlt.le)
  · push Not at h; exact rmap_eq_self h t

/-- Rounding is continuous in time and position. -/
theorem VertexChart.continuousAt_move {p : S} {U : Set S} (W : VertexChart K p U) {X : Type*}
    [TopologicalSpace X] {τ : X → ℝ} {g : X → S} {x₀ : X} (hτ : ContinuousAt τ x₀)
    (hg : ContinuousAt g x₀) (ht : τ x₀ ∈ Icc (0 : ℝ) 1) (hgs : g x₀ ∈ W.φ.source) :
    ContinuousAt (fun x ↦ W.move (τ x) (g x)) x₀ := by
  have hφ : ContinuousAt (fun x ↦ W.φ (g x)) x₀ := (W.φ.continuousAt hgs).comp hg
  have hG : ContinuousAt (fun x ↦ ((W.φ (g x)).1, gprof W.corner W.ε (τ x) (W.φ (g x)).1))
      x₀ := by
    have h2 : ContinuousAt (fun x ↦ (W.φ (g x)).1) x₀ :=
      ContinuousAt.comp (g := Prod.fst) (f := fun x ↦ W.φ (g x)) continuous_fst.continuousAt hφ
    refine h2.prodMk ?_
    exact ContinuousAt.comp (g := fun q : ℝ × ℝ ↦ gprof W.corner W.ε q.1 q.2)
      (f := fun x ↦ (τ x, (W.φ (g x)).1)) (continuous_gprof W.corner W.ε_pos).continuousAt
      (hτ.prodMk h2)
  have h1 := W.φ.continuousAt_symm (W.mem_target ht hgs)
  exact ContinuousAt.comp (g := W.φ.symm)
    (f := fun x ↦ ((W.φ (g x)).1, gprof W.corner W.ε (τ x) (W.φ (g x)).1)) h1 hG

end Rounding

section RoundCurve

variable {c : C(Circle, S)} {ι : Type*} {p : ι → S} {U : ι → Set S}
  {V : ∀ i, VertexChart (range c) (p i) (U i)}

/-- At time `0` the rounding map fixes the curve. -/
theorem rmap_zero (hdisj : Pairwise fun i j ↦ Disjoint (V i).φ.source (V j).φ.source) (w : Circle) :
    rmap V 0 (c w) = c w := by
  by_cases h : ∃ i, c w ∈ (V i).φ.source
  · obtain ⟨i, hi⟩ := h
    rw [rmap_eq hdisj hi, (V i).move_zero hi ⟨w, rfl⟩]
  · push Not at h; exact rmap_eq_self h 0

/-- The rounding homotopy is continuous. -/
theorem continuous_rhom [T2Space S] [Finite ι]
    (hdisj : Pairwise fun i j ↦ Disjoint (V i).φ.source (V j).φ.source) :
    Continuous fun q : I × Circle ↦ rmap V (q.1 : ℝ) (c q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, w₀⟩
  by_cases h : ∃ i, c w₀ ∈ (V i).φ.source
  · obtain ⟨i, hi⟩ := h
    have hev : (fun q : I × Circle ↦ rmap V (q.1 : ℝ) (c q.2)) =ᶠ[𝓝 (t₀, w₀)]
        fun q ↦ (V i).move (q.1 : ℝ) (c q.2) := by
      have : IsOpen {q : I × Circle | c q.2 ∈ (V i).φ.source} :=
        (V i).φ.open_source.preimage (c.continuous.comp continuous_snd)
      filter_upwards [this.mem_nhds hi] with q hq
      exact rmap_eq hdisj hq _
    refine ContinuousAt.congr ?_ hev.symm
    exact (V i).continuousAt_move (continuous_subtypeVal.comp continuous_fst).continuousAt
      (c.continuous.comp continuous_snd).continuousAt t₀.property hi
  · push Not at h
    have hZ : IsClosed (⋃ i, (V i).core) :=
      isClosed_iUnion_of_finite fun i ↦ (V i).isCompact_core.isClosed
    have hw₀ : c w₀ ∉ ⋃ i, (V i).core := by
      simp only [mem_iUnion, not_exists]
      exact fun i hi ↦ h i ((V i).core_subset hi)
    have hev : (fun q : I × Circle ↦ rmap V (q.1 : ℝ) (c q.2)) =ᶠ[𝓝 (t₀, w₀)]
        fun q ↦ c q.2 := by
      have : IsOpen {q : I × Circle | c q.2 ∉ ⋃ i, (V i).core} :=
        hZ.isOpen_compl.preimage (c.continuous.comp continuous_snd)
      filter_upwards [this.mem_nhds hw₀] with q hq
      simp only [mem_iUnion, not_exists] at hq
      exact rmap_eq_self_of_notMem_core hdisj ⟨q.2, rfl⟩ hq _
    exact ContinuousAt.congr (c.continuous.comp continuous_snd).continuousAt hev.symm

/-- Each stage of the rounding homotopy is injective. -/
theorem injective_rhom (hc : IsEmbedding c)
    (hdisj : Pairwise fun i j ↦ Disjoint (V i).φ.source (V j).φ.source) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Injective fun w ↦ rmap V t (c w) := by
  intro w w' hww
  simp only at hww
  apply hc.injective
  by_cases h : ∃ i, c w ∈ (V i).φ.source <;> by_cases h' : ∃ i, c w' ∈ (V i).φ.source
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := h'
    rw [rmap_eq hdisj hi, rmap_eq hdisj hj] at hww
    by_cases hij : i = j
    · subst hij
      exact (V i).move_injOn ht hi hj ⟨w, rfl⟩ ⟨w', rfl⟩ hww
    · exact absurd hww (Set.disjoint_left.1 (hdisj hij) ((V i).move_mem_source ht hi)
        |> fun h ↦ fun he ↦ h (he ▸ (V j).move_mem_source ht hj))
  · obtain ⟨i, hi⟩ := h
    push Not at h'
    rw [rmap_eq hdisj hi, rmap_eq_self h'] at hww
    exact absurd (hww ▸ (V i).move_mem_source ht hi) (h' i)
  · obtain ⟨i, hi⟩ := h'
    push Not at h
    rw [rmap_eq hdisj hi, rmap_eq_self h] at hww
    exact absurd (hww.symm ▸ (V i).move_mem_source ht hi) (h i)
  · push Not at h h'
    rwa [rmap_eq_self h, rmap_eq_self h'] at hww

/-- Each stage of the rounding homotopy is an embedding. -/
theorem isEmbedding_rhom [T2Space S] [Finite ι] (hc : IsEmbedding c)
    (hdisj : Pairwise fun i j ↦ Disjoint (V i).φ.source (V j).φ.source) (t : I) :
    IsEmbedding fun w ↦ rmap V (t : ℝ) (c w) :=
  ((continuous_rhom hdisj).comp (Continuous.prodMk_right t)).isClosedEmbedding
    (injective_rhom hc hdisj t.property) |>.isEmbedding

/-- Each stage of the rounding homotopy agrees with the curve outside the neighbourhoods. -/
theorem range_rhom_diff (hdisj : Pairwise fun i j ↦ Disjoint (V i).φ.source (V j).φ.source)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    range (fun w ↦ rmap V t (c w)) \ (⋃ i, U i) = range c \ (⋃ i, U i) := by
  have key : ∀ w, c w ∉ ⋃ i, U i ∨ rmap V t (c w) ∉ ⋃ i, U i → rmap V t (c w) = c w := by
    intro w hw
    by_cases h : ∃ i, c w ∈ (V i).φ.source
    · obtain ⟨i, hi⟩ := h
      exfalso
      rcases hw with hw | hw
      · exact hw (mem_iUnion.2 ⟨i, (V i).source_subset hi⟩)
      · rw [rmap_eq hdisj hi] at hw
        exact hw (mem_iUnion.2 ⟨i, (V i).source_subset ((V i).move_mem_source ht hi)⟩)
    · push Not at h; exact rmap_eq_self h t
  ext y
  constructor
  · rintro ⟨⟨w, rfl⟩, hy⟩
    have e := key w (Or.inr hy)
    simp only [e] at hy ⊢
    exact ⟨⟨w, rfl⟩, hy⟩
  · rintro ⟨⟨w, rfl⟩, hy⟩
    exact ⟨⟨w, key w (Or.inl hy)⟩, hy⟩

end RoundCurve

/-- A chart flattening the set `A` onto the first axis, with an interval as slice. -/
structure StraightChart (A : Set S) (y : S) where
  /-- The chart. -/
  ψ : OpenPartialHomeomorph S (ℝ × ℝ)
  /-- The half-length of the slice. -/
  r : ℝ
  mem_source : y ∈ ψ.source
  smooth : ∀ z ∈ ψ.source, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ ψ z
  smooth_symm : ∀ z ∈ ψ.target, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ.symm z
  mem_iff : ∀ z ∈ ψ.source, z ∈ A ↔ (ψ z).2 = 0
  slice_iff : ∀ u : ℝ, (u, (0 : ℝ)) ∈ ψ.target ↔ u ∈ Ioo (-r) r

/-- A straight vertex chart is a straight chart. -/
def VertexChart.toStraight {A : Set S} {y : S} {O : Set S} (W : VertexChart A y O)
    (hW : W.corner = false) : StraightChart A y where
  ψ := W.φ
  r := W.ρ
  mem_source := W.mem_source
  smooth := W.smooth
  smooth_symm := W.smooth_symm
  mem_iff z hz := by rw [W.mem_iff z hz, hW]; simp [profile]
  slice_iff u := by
    rw [W.target_eq]
    have := W.ρ_pos
    simp only [box, mem_prod, mem_Ioo]
    constructor
    · exact fun h ↦ h.1
    · exact fun h ↦ ⟨h, by linarith, by linarith⟩

/-- The vertical shear `(u, w) ↦ (u, w - g u)`. -/
def vshear {g : ℝ → ℝ} (hg : Continuous g) : (ℝ × ℝ) ≃ₜ ℝ × ℝ where
  toFun q := (q.1, q.2 - g q.1)
  invFun q := (q.1, q.2 + g q.1)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

section RoundedCurve

variable {c : C(Circle, S)} {ι : Type*} {p : ι → S} {U : ι → Set S}
  {V : ∀ i, VertexChart (range c) (p i) (U i)}

/-- Inside a vertex chart the rounded curve is the graph of the rounded profile. -/
theorem mem_rounded_iff (hdisj : Pairwise fun i j ↦ Disjoint (V i).φ.source (V j).φ.source)
    {i : ι} {z : S} (hz : z ∈ (V i).φ.source) :
    z ∈ range (fun w ↦ rmap V 1 (c w)) ↔
      ((V i).φ z).2 = rprofile (V i).corner (V i).ε ((V i).φ z).1 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · rintro ⟨w, rfl⟩
    beta_reduce at hz ⊢
    by_cases h : ∃ j, c w ∈ (V j).φ.source
    · obtain ⟨j, hj⟩ := h
      rw [rmap_eq hdisj hj] at hz ⊢
      have hij : j = i := by
        by_contra hne
        exact Set.disjoint_left.1 (hdisj hne) ((V j).move_mem_source h1 hj) hz
      subst hij
      rw [(V j).apply_move h1 hj, gprof_one]
    · push Not at h
      rw [rmap_eq_self h] at hz
      exact absurd hz (h i)
  · intro hzr
    set u := ((V i).φ z).1
    have hu := (V i).fst_lt hz
    have hbox : (u, profile (V i).corner u) ∈ (V i).φ.target := by
      rw [(V i).target_eq]
      have := gprof_zero (V i).corner (V i).ε u
      rw [← this]
      exact (V i).mem_box ⟨le_rfl, zero_le_one⟩ hu
    set q := (V i).φ.symm (u, profile (V i).corner u)
    have hq : q ∈ (V i).φ.source := (V i).φ.map_target hbox
    have hφq : (V i).φ q = (u, profile (V i).corner u) := (V i).φ.right_inv hbox
    obtain ⟨w, hw⟩ : q ∈ range c := ((V i).mem_iff q hq).2 (by rw [hφq])
    refine ⟨w, ?_⟩
    simp only
    rw [hw, rmap_eq hdisj hq, VertexChart.move, hφq, gprof_one]
    simp only
    rw [← hzr, Prod.mk.eta, (V i).φ.left_inv hz]

/-- Outside the cores the rounded curve agrees with the curve. -/
theorem mem_rounded_iff_of_notMem_core
    (hdisj : Pairwise fun i j ↦ Disjoint (V i).φ.source (V j).φ.source) {z : S}
    (hz : ∀ i, z ∉ (V i).core) :
    z ∈ range (fun w ↦ rmap V 1 (c w)) ↔ z ∈ range c := by
  by_cases h : ∃ i, z ∈ (V i).φ.source
  · obtain ⟨i, hi⟩ := h
    rw [mem_rounded_iff hdisj hi, (V i).mem_iff z hi]
    set u := ((V i).φ z).1
    have h3 : (V i).ε = (V i).ρ / 2 := rfl
    have hρ := (V i).ρ_pos
    rcases le_or_gt (V i).ε |u| with hle | hlt
    · rw [← gprof_one, gprof_of_le (V i).ε_pos 1 hle]
    · constructor
      · intro hr
        exfalso
        have a1 : rprofile (V i).corner (V i).ε u = gprof (V i).corner (V i).ε 1 u :=
          (gprof_one _ _ _).symm
        have a2 := gprof_nonneg (V i).corner (V i).ε ⟨zero_le_one, le_rfl⟩ u
        have a3 := gprof_le (V i).corner (V i).ε_pos ⟨zero_le_one, le_rfl⟩ u
        exact hz i ((V i).mem_core_of_le hi hr (by linarith) (by linarith) hlt.le)
      · intro hr
        exfalso
        have a2 := profile_nonneg (V i).corner u
        have a3 := profile_le (V i).corner u
        exact hz i ((V i).mem_core_of_le hi hr a2 (by linarith) hlt.le)
  · push Not at h
    constructor
    · rintro ⟨w, rfl⟩
      beta_reduce at h ⊢
      by_cases h' : ∃ j, c w ∈ (V j).φ.source
      · obtain ⟨j, hj⟩ := h'
        have := (V j).move_mem_source ⟨zero_le_one, le_rfl⟩ hj
        rw [← rmap_eq hdisj hj] at this
        exact absurd this (h j)
      · push Not at h'
        rw [rmap_eq_self h' 1]
        exact ⟨w, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, rmap_eq_self h 1⟩

/-- The rounded straight chart inside a vertex chart. -/
def roundedChart (hdisj : Pairwise fun i j ↦ Disjoint (V i).φ.source (V j).φ.source) (i : ι)
    {y : S} (hy : y ∈ (V i).φ.source) : StraightChart (range (fun w ↦ rmap V 1 (c w))) y where
  ψ := (V i).φ.transHomeomorph
    (vshear (contDiff_rprofile (V i).corner (V i).ε_pos).continuous)
  r := (V i).ρ
  mem_source := hy
  smooth z hz := by
    have hg := contDiff_rprofile (V i).corner (V i).ε_pos
    have hsh : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ (q.1, q.2 - rprofile (V i).corner (V i).ε q.1) :=
      contDiff_fst.prodMk (contDiff_snd.sub (hg.comp contDiff_fst))
    exact hsh.contMDiff.contMDiffAt.comp z ((V i).smooth z hz)
  smooth_symm z hz := by
    have hg := contDiff_rprofile (V i).corner (V i).ε_pos
    have hsh : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ (q.1, q.2 + rprofile (V i).corner (V i).ε q.1) :=
      contDiff_fst.prodMk (contDiff_snd.add (hg.comp contDiff_fst))
    exact ((V i).smooth_symm _ hz).comp z hsh.contMDiff.contMDiffAt
  mem_iff z hz := by
    rw [mem_rounded_iff hdisj hz]
    simp [vshear, sub_eq_zero]
  slice_iff u := by
    simp only [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage, (V i).target_eq]
    simp only [vshear, Homeomorph.symm, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_symm_mk,
      zero_add, box, mem_prod, mem_Ioo]
    have a2 := gprof_nonneg (V i).corner (V i).ε ⟨zero_le_one, le_rfl⟩ u
    have a3 := gprof_le (V i).corner (V i).ε_pos ⟨zero_le_one, le_rfl⟩ u
    rw [gprof_one] at a2 a3
    have h3 : (V i).ε = (V i).ρ / 2 := rfl
    have hρ := (V i).ρ_pos
    constructor
    · exact fun h ↦ h.1
    · intro h
      have := abs_lt.2 h
      exact ⟨h, by linarith, by linarith⟩

end RoundedCurve

/-- A vertex chart is also one for any set agreeing with the curve on its neighbourhood. -/
def VertexChart.congrSet {A B : Set S} {y : S} {O : Set S} (W : VertexChart A y O)
    (hAB : ∀ z ∈ O, z ∈ B ↔ z ∈ A) : VertexChart B y O :=
  { W with mem_iff := fun z hz ↦ by rw [hAB z (W.source_subset hz)]; exact W.mem_iff z hz }

section RoundedCharts

variable {c : C(Circle, S)} {ι : Type*} [Finite ι] {p : ι → S} {U : ι → Set S}
  {V : ∀ i, VertexChart (range c) (p i) (U i)}

/-- The rounded curve has a straight chart at each of its points. -/
theorem exists_straightChart [T2Space S] [IsManifold (𝓡 2) ∞ S] (hc : IsEmbedding c)
    (hdisj : Pairwise fun i j ↦ Disjoint (V i).φ.source (V j).φ.source)
    {κ : Type*} {γ : κ → C(I, S)} (hemb : ∀ k, IsEmbedding (γ k))
    (hcover : range c = ⋃ k, range (γ k)) (hends : ∀ k, γ k 0 ∈ range p ∧ γ k 1 ∈ range p)
    (hreg : ∀ k, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (edgeInteriorMap (γ k)))
    (himm : ∀ k t, Injective (mfderiv 𝓘(ℝ) (𝓡 2) (edgeInteriorMap (γ k)) t))
    {y : S} (hy : y ∈ range (fun w ↦ rmap V 1 (c w))) :
    Nonempty (StraightChart (range (fun w ↦ rmap V 1 (c w))) y) := by
  by_cases h : ∃ i, y ∈ (V i).φ.source
  · obtain ⟨i, hi⟩ := h
    exact ⟨roundedChart hdisj i hi⟩
  push Not at h
  have hcore : ∀ i, y ∉ (V i).core := fun i hi ↦ h i ((V i).core_subset hi)
  have hyK : y ∈ range c := (mem_rounded_iff_of_notMem_core hdisj hcore).1 hy
  rw [hcover, mem_iUnion] at hyK
  obtain ⟨k, s, rfl⟩ := hyK
  have hp : ∀ i, p i ∈ (V i).φ.source := fun i ↦ (V i).mem_source
  have hs0 : (s : ℝ) ≠ 0 := fun h0 ↦ by
    obtain ⟨i, hi⟩ := (hends k).1
    have : s = 0 := Subtype.ext h0
    exact h i (this ▸ hi ▸ hp i)
  have hs1 : (s : ℝ) ≠ 1 := fun h1 ↦ by
    obtain ⟨i, hi⟩ := (hends k).2
    have : s = 1 := Subtype.ext h1
    exact h i (this ▸ hi ▸ hp i)
  let t : edgeInterior := ⟨s, lt_of_le_of_ne s.property.1 (Ne.symm hs0),
    lt_of_le_of_ne s.property.2 hs1⟩
  have hts : edgeInteriorMap (γ k) t = γ k s := rfl
  set O := (⋃ i, (V i).core)ᶜ
  have hO : IsOpen O :=
    (isClosed_iUnion_of_finite fun i ↦ (V i).isCompact_core.isClosed).isOpen_compl
  have hyO : edgeInteriorMap (γ k) t ∈ O := by
    rw [hts]; simp only [O, mem_compl_iff, mem_iUnion, not_exists]; exact hcore
  have hγK : range (γ k) ⊆ range c := hcover ▸ subset_iUnion (fun k ↦ range (γ k)) k
  obtain ⟨W, hW⟩ := exists_edgeChart hc (hemb k) hγK (hreg k) (himm k) t hO hyO
  exact ⟨(W.congrSet (B := range (fun w ↦ rmap V 1 (c w))) fun z hz ↦ by
    simp only [O, mem_compl_iff, mem_iUnion, not_exists] at hz
    exact mem_rounded_iff_of_notMem_core hdisj hz).toStraight hW⟩

end RoundedCharts

/-- Negating the first coordinate. -/
def negFst : (ℝ × ℝ) ≃ₜ ℝ × ℝ := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)

/-- The straight chart with reversed first coordinate. -/
def StraightChart.flip {A : Set S} {y : S} (sc : StraightChart A y) : StraightChart A y where
  ψ := sc.ψ.transHomeomorph negFst
  r := sc.r
  mem_source := sc.mem_source
  smooth z hz := by
    have hsh : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ (-q.1, q.2) := contDiff_fst.neg.prodMk contDiff_snd
    exact hsh.contMDiff.contMDiffAt.comp z (sc.smooth z hz)
  smooth_symm z hz := by
    have hsh : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ (-q.1, q.2) := contDiff_fst.neg.prodMk contDiff_snd
    exact (sc.smooth_symm _ hz).comp z hsh.contMDiff.contMDiffAt
  mem_iff z hz := by rw [sc.mem_iff z hz]; rfl
  slice_iff u := by
    simp only [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage]
    change ((-u, (0 : ℝ)) ∈ sc.ψ.target) ↔ _
    rw [sc.slice_iff, mem_Ioo, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The action of the flipped chart. -/
theorem StraightChart.flip_apply {A : Set S} {y : S} (sc : StraightChart A y) (z : S) :
    sc.flip.ψ z = (-(sc.ψ z).1, (sc.ψ z).2) := rfl

section Orient

variable {h : Circle → S}

/-- The first coordinate of a chart along the parametrized curve, near `w`. -/
def chartAlong (ψ : OpenPartialHomeomorph S (ℝ × ℝ)) (h : Circle → S) (w : Circle) (τ : ℝ) :
    ℝ := (ψ (h (w * Circle.exp τ))).1

/-- A chart is increasing along the parametrized curve. -/
def IsIncr (ψ : OpenPartialHomeomorph S (ℝ × ℝ)) (h : Circle → S) : Prop :=
  ∀ w, h w ∈ ψ.source → ∃ δ > 0, StrictMonoOn (chartAlong ψ h w) (Ioo (-δ) δ)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- Moving the base point along the circle shifts the parameter. -/
theorem chartAlong_shift (ψ : OpenPartialHomeomorph S (ℝ × ℝ)) (w : Circle) (τ₀ τ : ℝ) :
    chartAlong ψ h (w * Circle.exp τ₀) τ = chartAlong ψ h w (τ₀ + τ) := by
  simp [chartAlong, Circle.exp_add, mul_assoc]

/-- The first coordinate of a straight chart is injective on the curve. -/
theorem StraightChart.injOn_fst {y : S} (sc : StraightChart (range h) y) :
    InjOn (fun z ↦ (sc.ψ z).1) (sc.ψ.source ∩ range h) := by
  intro z hz z' hz' he
  apply sc.ψ.injOn hz.1 hz'.1
  rw [← Prod.mk.eta (p := sc.ψ z), ← Prod.mk.eta (p := sc.ψ z'), (sc.mem_iff z hz.1).1 hz.2,
    (sc.mem_iff z' hz'.1).1 hz'.2]
  exact congrArg (·, (0 : ℝ)) he

/-- Near each parameter a straight chart is strictly monotone along the curve. -/
theorem StraightChart.exists_dir (hh : IsEmbedding h) {y : S} (sc : StraightChart (range h) y)
    {w : Circle} (hw : h w ∈ sc.ψ.source) : ∃ δ > 0,
      StrictMonoOn (chartAlong sc.ψ h w) (Ioo (-δ) δ) ∨
        StrictAntiOn (chartAlong sc.ψ h w) (Ioo (-δ) δ) := by
  have hγc : Continuous fun τ : ℝ ↦ h (w * Circle.exp τ) :=
    hh.continuous.comp (continuous_const.mul Circle.exp.continuous)
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 (sc.ψ.open_source.preimage hγc) 0
    (by simpa using hw)
  set δ := min (ε / 2) (Real.pi / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith [Real.pi_pos])
  have hδπ : δ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hmem : ∀ τ ∈ Icc (-δ) δ, h (w * Circle.exp τ) ∈ sc.ψ.source := fun τ hτ ↦ hεW (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have : δ ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith [hτ.1, hτ.2])
  have hcont : ContinuousOn (chartAlong sc.ψ h w) (Icc (-δ) δ) :=
    continuous_fst.comp_continuousOn (sc.ψ.continuousOn.comp hγc.continuousOn hmem)
  have hinj : InjOn (chartAlong sc.ψ h w) (Icc (-δ) δ) := fun τ hτ τ' hτ' he ↦
    circle_exp_injOn hδπ w hτ hτ' (hh.injective (sc.injOn_fst ⟨hmem τ hτ, _, rfl⟩
      ⟨hmem τ' hτ', _, rfl⟩ he))
  refine ⟨δ, hδ, ?_⟩
  rcases hcont.strictMonoOn_of_injOn_Icc' (by linarith) hinj with hm | hm
  · exact Or.inl (hm.mono Ioo_subset_Icc_self)
  · exact Or.inr (hm.mono Ioo_subset_Icc_self)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- The parameters near which a chart has a given local behaviour form an open set. -/
theorem isOpen_dir {P : (ℝ → ℝ) → Set ℝ → Prop}
    (hP : ∀ {f : ℝ → ℝ} {s t : Set ℝ}, P f t → s ⊆ t → P f s)
    (hshift : ∀ {f : ℝ → ℝ} {a b : ℝ} (τ₀ : ℝ), P f (Ioo a b) →
      P (fun τ ↦ f (τ₀ + τ)) (Ioo (a - τ₀) (b - τ₀)))
    (ψ : OpenPartialHomeomorph S (ℝ × ℝ)) :
    IsOpen {w : Circle | ∃ δ > 0, P (chartAlong ψ h w) (Ioo (-δ) δ)} := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨δ, hδ, hw⟩
  have hopen : IsOpen ((fun τ ↦ w * Circle.exp τ) '' Ioo (-(δ / 2)) (δ / 2)) := by
    have := ((Homeomorph.mulLeft w).isOpenMap.comp isLocalHomeomorph_circleExp.isOpenMap) _
      (isOpen_Ioo (a := -(δ / 2)) (b := δ / 2))
    simpa [Function.comp_def] using this
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨0, ⟨by linarith, by linarith⟩, by simp⟩) ?_
  rintro _ ⟨τ₀, hτ₀, rfl⟩
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have := hshift τ₀ hw
  have hf : chartAlong ψ h (w * Circle.exp τ₀) = fun τ ↦ chartAlong ψ h w (τ₀ + τ) :=
    funext (chartAlong_shift ψ w τ₀)
  rw [hf]
  exact hP this fun τ hτ ↦ ⟨by linarith [hτ.1, hτ₀.1], by linarith [hτ.2, hτ₀.2]⟩

/-- The parameters of the curve inside a straight chart form a preconnected set. -/
theorem StraightChart.isPreconnected_param (hh : IsEmbedding h) {y : S}
    (sc : StraightChart (range h) y) : IsPreconnected {w | h w ∈ sc.ψ.source} := by
  let E := hh.toHomeomorph
  have hmem : ∀ u : Ioo (-sc.r) sc.r, ((u : ℝ), (0 : ℝ)) ∈ sc.ψ.target :=
    fun u ↦ (sc.slice_iff u).2 u.property
  have hK : ∀ u : Ioo (-sc.r) sc.r, sc.ψ.symm ((u : ℝ), 0) ∈ range h := fun u ↦
    (sc.mem_iff _ (sc.ψ.map_target (hmem u))).2 (by rw [sc.ψ.right_inv (hmem u)])
  let j : Ioo (-sc.r) sc.r → range h := fun u ↦ ⟨sc.ψ.symm ((u : ℝ), 0), hK u⟩
  have hj : Continuous j := by
    refine Continuous.subtype_mk ?_ _
    exact sc.ψ.continuousOn_symm.comp_continuous
      ((continuous_subtypeVal).prodMk continuous_const) hmem
  have hrange : E.symm '' range j = {w | h w ∈ sc.ψ.source} := by
    ext w
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      change h (E.symm (j u)) ∈ sc.ψ.source
      have : h (E.symm (j u)) = (j u : S) := congrArg Subtype.val (E.apply_symm_apply (j u))
      rw [this]
      exact sc.ψ.map_target (hmem u)
    · intro hw
      have h2 := (sc.mem_iff _ hw).1 ⟨w, rfl⟩
      have ht : ((sc.ψ (h w)).1, (0 : ℝ)) ∈ sc.ψ.target := by
        rw [← h2, Prod.mk.eta]; exact sc.ψ.map_source hw
      refine ⟨j ⟨_, (sc.slice_iff _).1 ht⟩, ⟨_, rfl⟩, ?_⟩
      apply E.injective
      rw [E.apply_symm_apply]
      apply Subtype.ext
      change sc.ψ.symm ((sc.ψ (h w)).1, 0) = h w
      rw [← h2, Prod.mk.eta, sc.ψ.left_inv hw]
  rw [← hrange]
  have : PreconnectedSpace (Ioo (-sc.r) sc.r) := Subtype.preconnectedSpace isPreconnected_Ioo
  exact (isPreconnected_range hj).image _ E.symm.continuous.continuousOn

/-- Every straight chart can be chosen increasing along the curve. -/
theorem StraightChart.exists_incr (hh : IsEmbedding h) {y : S} (sc : StraightChart (range h) y) :
    ∃ sc' : StraightChart (range h) y, IsIncr sc'.ψ h := by
  set Pos := {w : Circle | ∃ δ > 0, StrictMonoOn (chartAlong sc.ψ h w) (Ioo (-δ) δ)}
  set Neg := {w : Circle | ∃ δ > 0, StrictAntiOn (chartAlong sc.ψ h w) (Ioo (-δ) δ)}
  have hshiftM : ∀ {f : ℝ → ℝ} {a b : ℝ} (τ₀ : ℝ), StrictMonoOn f (Ioo a b) →
      StrictMonoOn (fun τ ↦ f (τ₀ + τ)) (Ioo (a - τ₀) (b - τ₀)) := by
    intro f a b τ₀ hf x hx y hy hxy
    exact hf ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)
  have hshiftA : ∀ {f : ℝ → ℝ} {a b : ℝ} (τ₀ : ℝ), StrictAntiOn f (Ioo a b) →
      StrictAntiOn (fun τ ↦ f (τ₀ + τ)) (Ioo (a - τ₀) (b - τ₀)) := by
    intro f a b τ₀ hf x hx y hy hxy
    exact hf ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)
  have hPos : IsOpen Pos := isOpen_dir (fun hf hst ↦ hf.mono hst) hshiftM sc.ψ
  have hNeg : IsOpen Neg := isOpen_dir (fun hf hst ↦ hf.mono hst) hshiftA sc.ψ
  have hdisj : Disjoint Pos Neg := by
    rw [Set.disjoint_left]
    rintro w ⟨δ, hδ, hm⟩ ⟨δ', hδ', ha⟩
    set m := min δ δ'
    have hm0 : 0 < m := lt_min hδ hδ'
    have h1 : -(m / 2) ∈ Ioo (-δ) δ := ⟨by linarith [min_le_left δ δ'], by linarith⟩
    have h2 : m / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith [min_le_left δ δ']⟩
    have h1' : -(m / 2) ∈ Ioo (-δ') δ' := ⟨by linarith [min_le_right δ δ'], by linarith⟩
    have h2' : m / 2 ∈ Ioo (-δ') δ' := ⟨by linarith, by linarith [min_le_right δ δ']⟩
    have := hm h1 h2 (by linarith)
    have := ha h1' h2' (by linarith)
    linarith
  have hcov : {w | h w ∈ sc.ψ.source} ⊆ Pos ∪ Neg := by
    intro w hw
    obtain ⟨δ, hδ, hm | ha⟩ := sc.exists_dir hh hw
    · exact Or.inl ⟨δ, hδ, hm⟩
    · exact Or.inr ⟨δ, hδ, ha⟩
  rcases (sc.isPreconnected_param hh).subset_or_subset hPos hNeg hdisj hcov with hP | hN
  · exact ⟨sc, fun w hw ↦ hP hw⟩
  · refine ⟨sc.flip, fun w hw ↦ ?_⟩
    obtain ⟨δ, hδ, ha⟩ := hN (show h w ∈ sc.ψ.source from hw)
    refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
    have := ha hx hy hxy
    simp only [chartAlong, StraightChart.flip_apply] at this ⊢
    linarith

/-- A straight chart inverts its first coordinate along the curve. -/
theorem StraightChart.chartAlong_eq {y : S} (sc : StraightChart (range h) y) {w : Circle} {τ : ℝ}
    (hτ : h (w * Circle.exp τ) ∈ sc.ψ.source) :
    sc.ψ.symm (chartAlong sc.ψ h w τ, 0) = h (w * Circle.exp τ) := by
  have h2 := (sc.mem_iff _ hτ).1 ⟨_, rfl⟩
  rw [chartAlong, ← h2, Prod.mk.eta, sc.ψ.left_inv hτ]

/-- The transition between two increasing straight charts is strictly increasing near every
point of its domain. -/
theorem exists_strictMonoOn_transition (hh : IsEmbedding h) {y₁ y₂ : S}
    (sc₁ : StraightChart (range h) y₁) (sc₂ : StraightChart (range h) y₂)
    (hi₁ : IsIncr sc₁.ψ h) (hi₂ : IsIncr sc₂.ψ h) {v : ℝ} (hv : (v, (0 : ℝ)) ∈ sc₁.ψ.target)
    (hv' : sc₁.ψ.symm (v, 0) ∈ sc₂.ψ.source) :
    ∃ a b, v ∈ Ioo a b ∧ StrictMonoOn (fun u ↦ (sc₂.ψ (sc₁.ψ.symm (u, 0))).1) (Ioo a b) := by
  have hz₁ : sc₁.ψ.symm (v, 0) ∈ sc₁.ψ.source := sc₁.ψ.map_target hv
  obtain ⟨w, hw⟩ : sc₁.ψ.symm (v, 0) ∈ range h :=
    (sc₁.mem_iff _ hz₁).2 (by rw [sc₁.ψ.right_inv hv])
  obtain ⟨δ₁, hδ₁, hm₁⟩ := hi₁ w (hw ▸ hz₁)
  obtain ⟨δ₂, hδ₂, hm₂⟩ := hi₂ w (hw ▸ hv')
  have hγc : Continuous fun τ : ℝ ↦ h (w * Circle.exp τ) :=
    hh.continuous.comp (continuous_const.mul Circle.exp.continuous)
  obtain ⟨δ₃, hδ₃, hδ₃W⟩ := Metric.isOpen_iff.1
    ((sc₁.ψ.open_source.inter sc₂.ψ.open_source).preimage hγc) 0
    (by simp only [mem_preimage, Circle.exp_zero, mul_one]; exact ⟨hw ▸ hz₁, hw ▸ hv'⟩)
  set δ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  have hle₁ : δ ≤ δ₁ := min_le_left _ _
  have hle₂ : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hle₃ : δ ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hin : ∀ τ ∈ Icc (-(δ / 2)) (δ / 2), h (w * Circle.exp τ) ∈ sc₁.ψ.source ∩ sc₂.ψ.source :=
    fun τ hτ ↦ hδ₃W (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hτ.1, hτ.2])
  have hI₁ : Icc (-(δ / 2)) (δ / 2) ⊆ Ioo (-δ₁) δ₁ := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hI₂ : Icc (-(δ / 2)) (δ / 2) ⊆ Ioo (-δ₂) δ₂ := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  set f₁ := chartAlong sc₁.ψ h w
  set f₂ := chartAlong sc₂.ψ h w
  have hT : ∀ τ ∈ Icc (-(δ / 2)) (δ / 2), (sc₂.ψ (sc₁.ψ.symm (f₁ τ, 0))).1 = f₂ τ :=
    fun τ hτ ↦ by rw [sc₁.chartAlong_eq (hin τ hτ).1]; rfl
  have hf₁0 : f₁ 0 = v := by
    change (sc₁.ψ (h (w * Circle.exp 0))).1 = v
    rw [Circle.exp_zero, mul_one, hw, sc₁.ψ.right_inv hv]
  have hc₁ : ContinuousOn f₁ (Icc (-(δ / 2)) (δ / 2)) :=
    continuous_fst.comp_continuousOn (sc₁.ψ.continuousOn.comp hγc.continuousOn
      fun τ hτ ↦ (hin τ hτ).1)
  have h0 : (0 : ℝ) ∈ Icc (-(δ / 2)) (δ / 2) := ⟨by linarith, by linarith⟩
  have hl : -(δ / 2) ∈ Icc (-(δ / 2)) (δ / 2) := ⟨le_rfl, by linarith⟩
  have hr : δ / 2 ∈ Icc (-(δ / 2)) (δ / 2) := ⟨by linarith, le_rfl⟩
  refine ⟨f₁ (-(δ / 2)), f₁ (δ / 2), ⟨?_, ?_⟩, ?_⟩
  · rw [← hf₁0]; exact hm₁ (hI₁ hl) (hI₁ h0) (by linarith)
  · rw [← hf₁0]; exact hm₁ (hI₁ h0) (hI₁ hr) (by linarith)
  · have hsurj : ∀ u ∈ Ioo (f₁ (-(δ / 2))) (f₁ (δ / 2)), ∃ τ ∈ Icc (-(δ / 2)) (δ / 2),
        f₁ τ = u := fun u hu ↦
      intermediate_value_Icc (by linarith) hc₁ (Ioo_subset_Icc_self hu)
    intro u₁ hu₁ u₂ hu₂ hlt
    obtain ⟨τ₁, hτ₁, rfl⟩ := hsurj u₁ hu₁
    obtain ⟨τ₂, hτ₂, rfl⟩ := hsurj u₂ hu₂
    have hτ : τ₁ < τ₂ := by
      by_contra hge
      push Not at hge
      exact absurd hlt (not_lt.2 (hm₁.monotoneOn (hI₁ hτ₂) (hI₁ hτ₁) hge))
    simp only
    rw [hT τ₁ hτ₁, hT τ₂ hτ₂]
    exact hm₂ (hI₂ hτ₁) (hI₂ hτ₂) hτ

/-- A strictly increasing map with a differentiable local left inverse has positive derivative. -/
theorem deriv_pos_of_strictMonoOn {T Tinv : ℝ → ℝ} {a b v : ℝ} (hv : v ∈ Ioo a b)
    (hm : StrictMonoOn T (Ioo a b)) (hT : DifferentiableAt ℝ T v)
    (hTi : DifferentiableAt ℝ Tinv (T v)) (hleft : ∀ᶠ u in 𝓝 v, Tinv (T u) = u) :
    0 < deriv T v := by
  have h0 : 0 ≤ deriv T v := by
    rw [← derivWithin_of_isOpen isOpen_Ioo hv]
    exact hm.monotoneOn.derivWithin_nonneg
  have h1 : deriv Tinv (T v) * deriv T v = 1 := by
    have h2 := hTi.hasDerivAt.comp v hT.hasDerivAt
    have h3 : HasDerivAt (Tinv ∘ T) 1 v :=
      (hasDerivAt_id v).congr_of_eventuallyEq (hleft.mono fun u hu ↦ hu)
    exact h2.unique h3
  refine lt_of_le_of_ne h0 fun h ↦ ?_
  rw [← h, mul_zero] at h1
  exact zero_ne_one h1

end Orient

section CurveManifold

variable {h : Circle → S} (sc : ∀ x : range h, StraightChart (range h) x)

/-- A straight chart is a slice chart onto the first axis. -/
theorem StraightChart.isSliceChart {y : S} (c : StraightChart (range h) y) :
    TauCeti.IsSliceChart c.ψ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) (range h) :=
  TauCeti.isSliceChart_iff.2 fun z hz ↦ by
    rw [c.mem_iff z hz]; simp [mem_prod]

/-- The slice charts of a family of straight charts. -/
abbrev sliceChart (x : range h) : OpenPartialHomeomorph (range h) ℝ :=
  TauCeti.linearSliceChart (fun x ↦ (sc x).ψ) (fun x ↦ (sc x).isSliceChart) x

/-- Transitions between slice charts of increasing straight charts preserve orientation. -/
theorem orientationPreservingOn_transition (hh : IsEmbedding h)
    (hinc : ∀ x, IsIncr (sc x).ψ h) (x y : range h) :
    TauCeti.OrientationPreservingOn 𝓘(ℝ, ℝ) ((sliceChart sc x).symm ≫ₕ sliceChart sc y)
      ((sliceChart sc x).symm ≫ₕ sliceChart sc y).source := by
  have hcd : ∀ x y : range h, ContDiffOn ℝ ∞ ((sliceChart sc x).symm ≫ₕ sliceChart sc y)
      ((sliceChart sc x).symm ≫ₕ sliceChart sc y).source := fun x y ↦
    TauCeti.contDiffOn_linearSliceChart_transition (fun x ↦ (sc x).ψ)
      (fun x ↦ (sc x).isSliceChart) (fun x ↦ (sc x).smooth) (fun x ↦ (sc x).smooth_symm) x y
  rw [TauCeti.orientationPreservingOn_iff]
  intro v hv
  set T := (sliceChart sc x).symm ≫ₕ sliceChart sc y with hTdef
  have hdiff : DifferentiableAt ℝ T v :=
    ((hcd x y).differentiableOn (by simp)).differentiableAt (T.open_source.mem_nhds hv)
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    Function.comp_id, Function.id_comp, fderivWithin_univ, id]
  refine ⟨hdiff.differentiableWithinAt, ?_⟩
  rw [LinearMap.det_ring]
  change 0 < fderiv ℝ T v 1
  rw [fderiv_apply_one_eq_deriv]
  -- the transition in ambient terms
  have hsrc : ∀ u ∈ T.source, (u, (0 : ℝ)) ∈ (sc x).ψ.target ∧
      (sc x).ψ.symm (u, 0) ∈ (sc y).ψ.source ∧ T u = ((sc y).ψ ((sc x).ψ.symm (u, 0))).1 := by
    intro u hu
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hu
    have hut : (u, (0 : ℝ)) ∈ (sc x).ψ.target := by
      simpa only [TauCeti.linearSliceChart_target, mem_preimage] using hu.1
    have key : (((sliceChart sc x).symm u : range h) : S) = (sc x).ψ.symm (u, 0) :=
      TauCeti.coe_linearSliceChart_symm_apply (fun x ↦ (sc x).ψ) (fun x ↦ (sc x).isSliceChart)
        x hut
    have hs := hu.2
    simp only [mem_preimage, TauCeti.linearSliceChart_source] at hs
    rw [key] at hs
    refine ⟨hut, hs, ?_⟩
    simp only [hTdef, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      TauCeti.linearSliceChart_apply]
    rw [key]
  obtain ⟨hv1, hv2, -⟩ := hsrc v hv
  obtain ⟨a, b, hab, hm⟩ := exists_strictMonoOn_transition hh (sc x) (sc y) (hinc x) (hinc y)
    hv1 hv2
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.inter T.open_source) v ⟨hab, hv⟩
  have hball : Metric.ball v r = Ioo (v - r) (v + r) := Real.ball_eq_Ioo v r
  have hmT : StrictMonoOn T (Ioo (v - r) (v + r)) := by
    rw [← hball]
    intro u₁ hu₁ u₂ hu₂ hlt
    rw [(hsrc u₁ (hrsub hu₁).2).2.2, (hsrc u₂ (hrsub hu₂).2).2.2]
    exact hm (hrsub hu₁).1 (hrsub hu₂).1 hlt
  have hTs : T.symm = (sliceChart sc y).symm ≫ₕ sliceChart sc x := by
    rw [hTdef, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  have hTi : DifferentiableAt ℝ T.symm (T v) := by
    have hTv : T v ∈ T.symm.source := T.map_source hv
    rw [hTs] at hTv ⊢
    exact ((hcd y x).differentiableOn (by simp)).differentiableAt
      (OpenPartialHomeomorph.open_source _ |>.mem_nhds hTv)
  refine deriv_pos_of_strictMonoOn ⟨by linarith, by linarith⟩ hmT hdiff hTi ?_
  filter_upwards [T.open_source.mem_nhds hv] with u hu
  exact T.left_inv hu

end CurveManifold

section Main

open TauCeti

/-- Inversion of the circle, as a diffeomorphism. -/
def circleInv : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv := Equiv.inv Circle
  contMDiff_toFun := contMDiff_inv (𝓡 1) ∞
  contMDiff_invFun := contMDiff_inv (𝓡 1) ∞

/-- A linear identification of `ℝ × ℝ` with the Euclidean plane. -/
def slicePlaneEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm).trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- **Rounding the corners of a curve.** An embedded circle made of regular smooth arcs, with a
crossing chart at each vertex, is homotopic through embeddings, fixed outside given disjoint
neighbourhoods of the vertices, to a smooth embedding with injective derivative. -/
theorem exists_round [T2Space S] [IsManifold (𝓡 2) ∞ S] (c : C(Circle, S))
    (hc : IsEmbedding c) {ι : Type*} [Finite ι] (v : ι → S) (hvertices : range v ⊆ range c)
    {κ : Type*} (γ : κ → C(I, S))
    (hemb : ∀ k, IsEmbedding (γ k)) (hcover : range c = ⋃ k, range (γ k))
    (hends : ∀ k, γ k 0 ∈ range v ∧ γ k 1 ∈ range v)
    (hreg : ∀ k, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (edgeInteriorMap (γ k)))
    (himm : ∀ k t, Injective (mfderiv 𝓘(ℝ) (𝓡 2) (edgeInteriorMap (γ k)) t))
    (hcross : ∀ i, ∃ f : S → Circle × Circle,
      IsLocalDiffeomorphAt (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ f (v i) ∧
      ∀ᶠ q in 𝓝[range c] (v i), (f q).1 = (f (v i)).1 ∨ (f q).2 = (f (v i)).2)
    (U : ι → TopologicalSpace.Opens S) (hU : ∀ i, v i ∈ U i)
    (hdisj : Pairwise fun i j ↦ Disjoint (U i : Set S) (U j)) :
    ∃ d : C(Circle, S), IsEmbedding d ∧ ContMDiff (𝓡 1) (𝓡 2) ∞ d ∧
      (∀ z, Injective (mfderiv (𝓡 1) (𝓡 2) d z)) ∧
      ∃ H : c.Homotopy d, ∀ t : I, IsEmbedding (fun z ↦ H (t, z)) ∧
        range (fun z ↦ H (t, z)) \ (⋃ i, (U i : Set S)) = range c \ (⋃ i, (U i : Set S)) := by
  -- vertex charts
  have hV : ∀ i, Nonempty (VertexChart (range c) (v i) (U i)) := fun i ↦ by
    obtain ⟨f, hf, hK⟩ := hcross i
    exact exists_vertexChart_of_cross hc (hvertices ⟨i, rfl⟩) hf hK (U i).isOpen (hU i)
  let V : ∀ i, VertexChart (range c) (v i) (U i) := fun i ↦ (hV i).some
  have hdV : Pairwise fun i j ↦ Disjoint (V i).φ.source (V j).φ.source := fun i j hij ↦
    (hdisj hij).mono (V i).source_subset (V j).source_subset
  -- the rounded curve
  set h : Circle → S := fun w ↦ rmap V 1 (c w) with hdef
  have hh : IsEmbedding h := isEmbedding_rhom hc hdV 1
  have hsc : ∀ x : range h, ∃ s : StraightChart (range h) x, IsIncr s.ψ h := fun x ↦
    (exists_straightChart hc hdV hemb hcover hends hreg himm x.property).some.exists_incr hh
  let sc : ∀ x : range h, StraightChart (range h) x := fun x ↦ (hsc x).choose
  have hinc : ∀ x, IsIncr (sc x).ψ h := fun x ↦ (hsc x).choose_spec
  let e : range h → OpenPartialHomeomorph S (ℝ × ℝ) := fun x ↦ (sc x).ψ
  have he : ∀ x, IsSliceChart (e x) ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) (range h) :=
    fun x ↦ (sc x).isSliceChart
  have hcov : ∀ x : range h, (x : S) ∈ (e x).source := fun x ↦ (sc x).mem_source
  let : ChartedSpace ℝ (range h) := linearSliceChartedSpace e he hcov
  have : IsManifold 𝓘(ℝ) ∞ (range h) :=
    isManifold_linearSliceChartedSpace e he (fun x ↦ (sc x).smooth) (fun x ↦ (sc x).smooth_symm)
      hcov
  have : HasGroupoid (range h) (orientationPreservingGroupoid 𝓘(ℝ, ℝ)) := by
    refine ⟨fun {f f'} hf hf' ↦ ?_⟩
    rw [linearSliceChartedSpace_atlas] at hf hf'
    obtain ⟨x, rfl⟩ := hf
    obtain ⟨y, rfl⟩ := hf'
    rw [mem_orientationPreservingGroupoid_iff]
    refine ⟨orientationPreservingOn_transition sc hh hinc x y, ?_⟩
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    exact orientationPreservingOn_transition sc hh hinc y x
  have hA := isOrientedAtlas_atlas 𝓘(ℝ, ℝ) ∞ (range h)
  let o : Manifold.Orientation 𝓘(ℝ, ℝ) (range h) (Fin 1) :=
    hA.orientation (Module.Basis.singleton (Fin 1) ℝ).orientation (by simp)
  have : CompactSpace (range h) := isCompact_iff_compactSpace.1 (isCompact_range hh.continuous)
  have : PreconnectedSpace (range h) :=
    Subtype.preconnectedSpace (isPreconnected_range hh.continuous)
  obtain ⟨e₀, -, -⟩ := exists_diffeomorph_circle_apply_one_eq_and_isOrientationPreservingAt o
    ⟨h 1, 1, rfl⟩
  -- fix the degree
  let E := hh.toHomeomorph
  have hdeg : ∃ e₁ : Circle ≃ₘ^∞⟮𝓡 1, 𝓘(ℝ)⟯ range h,
      (e₁.toHomeomorph.trans E.symm).toContinuousMap.circleDegree = 1 := by
    rcases (e₀.toHomeomorph.trans E.symm).circleDegree_eq_one_or_eq_neg_one with h1 | h1
    · exact ⟨e₀, h1⟩
    · refine ⟨circleInv.trans e₀, ?_⟩
      have : ((circleInv.trans e₀).toHomeomorph.trans E.symm).toContinuousMap =
          (e₀.toHomeomorph.trans E.symm).toContinuousMap.comp
            (Homeomorph.inv Circle).toContinuousMap := rfl
      rw [this, ContinuousMap.circleDegree_comp, h1]
      have h2 := congrArg (fun u : ℤˣ ↦ (u : ℤ)) Circle.homeomorphDegree_homeomorphInv
      simp only [Circle.coe_homeomorphDegree] at h2
      rw [h2]; norm_num
  obtain ⟨e₁, he₁⟩ := hdeg
  set sg := e₁.toHomeomorph.trans E.symm with hsgdef
  obtain ⟨Φ, hΦ⟩ := mem_ambientIsotopicToIdSubgroup.1
    (Circle.mem_ambientIsotopicToIdSubgroup_of_circleDegree_eq_one sg he₁)
  have hsg : ∀ z, h (sg z) = (e₁ z : S) := fun z ↦
    congrArg Subtype.val (E.apply_symm_apply (e₁ z))
  let d : C(Circle, S) := ⟨fun z ↦ (e₁ z : S), continuous_subtypeVal.comp e₁.continuous⟩
  have hval : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (Subtype.val : range h → S) :=
    contMDiff_subtypeVal_linearSliceChartedSpace e he (fun x ↦ (sc x).smooth_symm) hcov
  have hemb' : Manifold.IsSmoothEmbedding 𝓘(ℝ) (𝓡 2) ∞ (Subtype.val : range h → S) :=
    isSmoothEmbedding_subtypeVal_linearSliceChartedSpace e he (fun _ ↦ slicePlaneEquiv)
      (fun x z hz ↦ ((sc x).smooth z hz).contMDiffWithinAt)
      (fun x z hz ↦ ((sc x).smooth_symm z hz).contMDiffWithinAt) hcov
  refine ⟨d, IsEmbedding.subtypeVal.comp e₁.toHomeomorph.isEmbedding,
    hval.comp e₁.contMDiff, fun z ↦ ?_, ?_⟩
  · have h1 : Injective (mfderiv 𝓘(ℝ) (𝓡 2) (Subtype.val : range h → S) (e₁ z)) :=
      (hemb'.isImmersion.isImmersionAt (e₁ z)).mfderiv_injective (by simp)
    have h2 : Injective (mfderiv (𝓡 1) 𝓘(ℝ) e₁ z) := by
      rw [← e₁.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (e₁.mfderivToContinuousLinearEquiv (by simp) z).injective
    have hcomp : mfderiv (𝓡 1) (𝓡 2) d z =
        (mfderiv 𝓘(ℝ) (𝓡 2) (Subtype.val : range h → S) (e₁ z)).comp
          (mfderiv (𝓡 1) 𝓘(ℝ) e₁ z) :=
      mfderiv_comp z ((hval (e₁ z)).mdifferentiableAt (by simp))
        ((e₁.contMDiff z).mdifferentiableAt (by simp))
    rw [hcomp, ContinuousLinearMap.coe_comp]
    exact h1.comp h2
  · let h' : C(Circle, S) := ⟨h, hh.continuous⟩
    let H₁ : c.Homotopy h' :=
      { toFun := fun q ↦ rmap V (q.1 : ℝ) (c q.2)
        continuous_toFun := continuous_rhom hdV
        map_zero_left := fun w ↦ rmap_zero hdV w
        map_one_left := fun w ↦ rfl }
    let H₂ : h'.Homotopy d :=
      { toFun := fun q ↦ h (Φ.toContinuousMap q)
        continuous_toFun := hh.continuous.comp Φ.toContinuousMap.continuous
        map_zero_left := fun w ↦ by
          change h (Φ.toContinuousMap (0, w)) = h w
          rw [show Φ.toContinuousMap (0, w) = w from Φ.map_zero_left' w]
        map_one_left := fun w ↦ by
          change h (Φ.toContinuousMap (1, w)) = (e₁ w : S)
          rw [← hsg w, ← hΦ, AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] }
    refine ⟨H₁.trans H₂, fun t ↦ ?_⟩
    have hrange1 := range_rhom_diff (U := fun i ↦ (U i : Set S)) hdV
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · have hfun : (fun z ↦ (H₁.trans H₂) (t, z)) =
          fun z ↦ rmap V (2 * (t : ℝ)) (c z) := by
        funext z
        rw [ContinuousMap.Homotopy.trans_apply, dite_eq_left ht]
        rfl
      rw [hfun]
      have ht' : 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t.property.1], by linarith⟩
      exact ⟨isEmbedding_rhom hc hdV ⟨_, ht'⟩, range_rhom_diff hdV ht'⟩
    · have ht' : 2 * (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith, by linarith [t.property.2]⟩
      have hfun : (fun z ↦ (H₁.trans H₂) (t, z)) =
          fun z ↦ h (Φ.homeomorph ⟨_, ht'⟩ z) := by
        funext z
        rw [ContinuousMap.Homotopy.trans_apply, dite_eq_right ht,
          AmbientIsotopy.homeomorph_apply]
        rfl
      rw [hfun]
      refine ⟨hh.comp (Φ.homeomorph _).isEmbedding, ?_⟩
      rw [show (fun z ↦ h (Φ.homeomorph ⟨_, ht'⟩ z)) = h ∘ (Φ.homeomorph ⟨_, ht'⟩) from rfl,
        range_comp, (Φ.homeomorph _).range_coe, image_univ]
      exact hrange1

end Main

end Manifold

end ExoticS4.CurveRound

