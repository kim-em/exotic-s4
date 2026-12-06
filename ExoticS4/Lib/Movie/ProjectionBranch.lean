/-
Singular-diagonal control in a Whitney branch chart (GM.3, F l.587-601).
-/
module

public import ExoticS4.Lib.Movie.ProjectionDiagonal

/-!
# The singular diagonal in an explicit branch chart

The projection `(u,v) ↦ (u,v²,uv)` is the Whitney branch model. Movie time
is retained as a passive parameter. We analyze the actual off-diagonal incidence,
its closure, and the finite fibers of the projection-height flag. These are
local-model theorems, not a construction of generic charts or `FlagGeneric`.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie.ProjectionBranch

open Set Function Filter Topology
open scoped ContDiff

/-- The Whitney branch projection; the missing ambient coordinate is `v`. -/
def projection (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (p.1, p.2 ^ 2, p.1 * p.2)

/-- Its embedded lift into four-space, before projection forgets the last coordinate. -/
def lift (p : ℝ × ℝ) : (ℝ × (ℝ × ℝ)) × ℝ := (projection p, p.2)

/-- Ordered source-pair configurations, retaining the family parameter. -/
abbrev Configuration := ℝ × ((ℝ × ℝ) × (ℝ × ℝ))

/-- Actual distinct-source double-point configurations. -/
def doublePoints : Set Configuration :=
  {z | z.2.1 ≠ z.2.2 ∧ projection z.2.1 = projection z.2.2}

/-- The resolved branch sheet. The added locus `v=0` is the source diagonal. -/
def resolve (z : ℝ × ℝ) : Configuration := (z.1, ((0, z.2), (0, -z.2)))

/-- Read the two resolved coordinates from a configuration. -/
def coordinates (z : Configuration) : ℝ × ℝ := (z.1, z.2.1.2)

/-- A height regular on the source at the branch point. On the double curve it
is `v²`, the local geometry of a Reidemeister-I branch event. Matching an
actual framed movie template remains a separate obligation. -/
def height (p : ℝ × ℝ) : ℝ := p.1 + p.2 ^ 2

/-- The branch projection is genuinely smooth. -/
theorem smooth_projection : ContDiff ℝ ∞ projection := by
  fun_prop [projection]

/-- The ambient lift is injective, including across the two projected sheets. -/
theorem injective_lift : Injective lift := by
  exact fun p q h => Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z : (ℝ × (ℝ × ℝ)) × ℝ => z.2) h)

/-- Equality of projected points is either equality in the source or the
opposite pair on the branch double curve. -/
theorem projection_eq_iff (p q : ℝ × ℝ) :
    projection p = projection q ↔
      p = q ∨ p.1 = 0 ∧ q.1 = 0 ∧ p.2 = -q.2 := by
  grind [projection, Prod.ext_iff, sq_eq_sq_iff_eq_or_eq_neg]

/-- Every actual off-diagonal incidence belongs to exactly the opposite-source
branch sheet. The family parameter is unrestricted. -/
theorem mem_doublePoints_iff (z : Configuration) :
    z ∈ doublePoints ↔ z = resolve (coordinates z) ∧ z.2.1.2 ≠ 0 := by
  grind [doublePoints, projection_eq_iff, resolve, coordinates, Prod.ext_iff]

/-- The branch resolution is jointly smooth in family parameter and branch coordinate. -/
theorem smooth_resolve : ContDiff ℝ ∞ resolve := by
  fun_prop [resolve]

/-- Resolution coordinates are recovered exactly, even on the diagonal. -/
theorem coordinates_resolve : LeftInverse coordinates resolve := fun _ => rfl

/-- The inverse coordinate reading is continuous on the entire configuration space. -/
theorem continuous_coordinates : Continuous coordinates :=
  continuous_fst.prodMk continuous_snd.fst.snd

/-- The resolved incidence surface is an embedded copy of parameter-coordinate space. -/
theorem isEmbedding_resolve : Topology.IsEmbedding resolve :=
  coordinates_resolve.isEmbedding continuous_coordinates smooth_resolve.continuous

/-- The resolved image is the equalizer of a continuous retraction and identity. -/
theorem range_resolve : range resolve = {z | resolve (coordinates z) = z} := by
  grind [coordinates_resolve]

/-- The added diagonal makes the incidence surface closed. -/
theorem isClosed_range_resolve : IsClosed (range resolve) :=
  range_resolve.symm ▸ isClosed_eq
    (smooth_resolve.continuous.comp continuous_coordinates) continuous_id

/-- The resolution is a closed embedding, so compact chart cores have compact images. -/
theorem isClosedEmbedding_resolve : Topology.IsClosedEmbedding resolve :=
  ⟨isEmbedding_resolve, isClosed_range_resolve⟩

/-- The punctured resolved surface is exactly the actual double-point locus. -/
theorem image_resolve_ne_zero :
    resolve '' {z : ℝ × ℝ | z.2 ≠ 0} = doublePoints := by
  ext z; simp only [mem_image, mem_ofPred_eq, mem_doublePoints_iff]; grind [resolve, coordinates]

/-- The puncture does not remove any limit points of the resolved surface. -/
theorem dense_ne_zero : Dense {z : ℝ × ℝ | z.2 ≠ 0} := by
  convert (dense_univ : Dense (univ : Set ℝ)).prod (dense_compl_singleton (0 : ℝ)) using 1
  simp [Set.ext_iff]

/-- The entire singular-diagonal compactification is exactly one closed branch
sheet; in particular it has no additional accumulating local sheets. -/
theorem closure_doublePoints : closure doublePoints = range resolve := by
  rw [← image_resolve_ne_zero, isClosedEmbedding_resolve.closure_image_eq,
    dense_ne_zero.closure_eq, image_univ]

/-- Singular-diagonal accumulation occurs exactly at the branch point, for
every family parameter. The ordinary distinct-source locus omits this point. -/
theorem diagonal_mem_closure_iff (s : ℝ) (p : ℝ × ℝ) :
    (s, (p, p)) ∈ closure doublePoints ↔ p = (0, 0) := by
  simp [closure_doublePoints, resolve, Prod.ext_iff]
  grind

/-- In a branch chart three distinct points can never share a projection. -/
theorem no_triple (p q r : ℝ × ℝ) (hpq : p ≠ q)
    (hq : projection p = projection q) (hr : projection p = projection r) :
    r = p ∨ r = q := by
  grind [projection_eq_iff, Prod.ext_iff]

/-- A configuration belongs to the compactified branch sheet exactly when its
resolved coordinates reconstruct it. -/
theorem mem_closure_iff (z : Configuration) :
    z ∈ closure doublePoints ↔ z = resolve (coordinates z) := by
  simp only [closure_doublePoints, range_resolve, mem_ofPred_eq, eq_comm]

/-- For the actual projection-height flag, each nonnegative height has at most
two ordered configurations, with no accumulation of extra branches at zero. -/
theorem slice_at_square (s a : ℝ) (z : Configuration) :
    z ∈ closure doublePoints ∧ z.1 = s ∧ height z.2.1 = a ^ 2 ↔
      z = resolve (s, a) ∨ z = resolve (s, -a) := by
  grind [mem_closure_iff, resolve, coordinates, height, Prod.ext_iff,
    sq_eq_sq_iff_eq_or_eq_neg]

/-- All height fibers of the compactified incidence lie in an explicit pair. -/
theorem slice_subset_pair (s t : ℝ) :
    {z : Configuration | z ∈ closure doublePoints ∧ z.1 = s ∧ height z.2.1 = t} ⊆
      {resolve (s, Real.sqrt t), resolve (s, -Real.sqrt t)} := by
  rintro z ⟨hz, hs, ht⟩
  have htz : z.2.1.2 ^ 2 = t := by grind [mem_closure_iff, height, resolve, coordinates]
  simpa only [mem_insert_iff, mem_singleton_iff] using
    (slice_at_square s (Real.sqrt t) z).mp
      ⟨hz, hs, ht.trans (Real.sq_sqrt (htz ▸ sq_nonneg z.2.1.2)).symm⟩

/-- Finiteness here follows from the explicit two-sheet calculation, including
the singular height, rather than from isolation in a noncompact configuration space. -/
theorem finite_slice (s t : ℝ) :
    {z : Configuration | z ∈ closure doublePoints ∧ z.1 = s ∧ height z.2.1 = t}.Finite :=
  ((finite_singleton (resolve (s, -Real.sqrt t))).insert (resolve (s, Real.sqrt t))).subset
    (slice_subset_pair s t)

/-- Compact family intervals and compact branch-coordinate cores give genuinely
compact resolved configurations, including their added diagonal. -/
theorem compact_resolved_core {J K : Set ℝ} (hJ : IsCompact J) (hK : IsCompact K) :
    IsCompact (resolve '' (J ×ˢ K)) :=
  (hJ.prod hK).image smooth_resolve.continuous

/-- The compactification inside any compact configuration core is compact. -/
theorem compact_closure_core {C : Set Configuration} (hC : IsCompact C) :
    IsCompact (C ∩ closure doublePoints) := hC.inter_right isClosed_closure

/-- The explicit differential of the branch projection. -/
def differential (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The differential is computed from the actual projection, without a rank hypothesis. -/
theorem hasFDerivAt_projection (p : ℝ × ℝ) : HasFDerivAt projection (differential p) p := by
  convert (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).prodMk
    (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2).prodMk
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).mul
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)))) using 1
  · rfl
  · simp [differential, add_comm]

/-- The branch differential drops rank exactly at the origin. -/
theorem injective_differential_iff (p : ℝ × ℝ) :
    Injective (differential p) ↔ p ≠ (0, 0) := by
  change Injective (fun v : ℝ × ℝ =>
    (v.1, (2 * p.2) * v.2, p.2 * v.1 + p.1 * v.2)) ↔ p ≠ (0, 0)
  constructor
  · intro hi hp
    have hv : ((0, 0) : ℝ × ℝ) = (0, 1) := hi (by simp [hp])
    norm_num at hv
  · intro hp v w h
    grind [Prod.ext_iff, mul_eq_mul_left_iff]

/-- In this branch model the added diagonal is exactly the rank-drop track.
This complements the immersion exclusion in `ProjectionDiagonal.lean`. -/
theorem diagonal_mem_closure_iff_rank_drop (s : ℝ) (p : ℝ × ℝ) :
    (s, (p, p)) ∈ closure doublePoints ↔ ¬ Injective (fderiv ℝ projection p) := by
  simpa only [(hasFDerivAt_projection p).fderiv, injective_differential_iff, not_not]
    using diagonal_mem_closure_iff s p

section Chart

variable {M Y : Type*} [TopologicalSpace M]

/-- The source chart on actual ordered-pair configurations. `M` may be an open
chart neighborhood in a surface, so closure is taken relative to that neighborhood. -/
def configurationChart (c : M ≃ₜ ℝ × ℝ) :
    (ℝ × (M × M)) ≃ₜ Configuration :=
  (Homeomorph.refl ℝ).prodCongr (c.prodCongr c)

/-- Actual family double points in the source chart, including the time coordinate. -/
def familyDoublePoints (P : ℝ → M → Y) : Set (ℝ × (M × M)) :=
  {z | z.2.1 ≠ z.2.2 ∧ P z.1 z.2.1 = P z.1 z.2.2}

/-- A coordinate equivalence transports distinct-source incidence. Target
coordinate changes may vary with the family parameter; only injectivity is needed. -/
theorem familyDoublePoints_eq (c : M ≃ₜ ℝ × ℝ)
    (B : ℝ → (ℝ × (ℝ × ℝ)) → Y) (hB : ∀ s, Injective (B s)) :
    familyDoublePoints (fun s p => B s (projection (c p))) =
      configurationChart c ⁻¹' doublePoints := by
  ext z
  simp [familyDoublePoints, configurationChart, doublePoints, (hB z.1).eq_iff]

/-- Local branch normal coordinates give the full relative configuration closure.
This assumes the displayed model identity, not a generic-chart existence theorem. -/
theorem closure_familyDoublePoints (c : M ≃ₜ ℝ × ℝ)
    (B : ℝ → (ℝ × (ℝ × ℝ)) → Y) (hB : ∀ s, Injective (B s)) :
    closure (familyDoublePoints (fun s p => B s (projection (c p)))) =
      configurationChart c ⁻¹' range resolve := by
  rw [familyDoublePoints_eq c B hB, ← (configurationChart c).preimage_closure,
    closure_doublePoints]

/-- Resolve actual source configurations through the source coordinate chart. -/
def chartResolve (c : M ≃ₜ ℝ × ℝ) : (ℝ × ℝ) → ℝ × (M × M) :=
  (configurationChart c).symm ∘ resolve

/-- The singular-diagonal compactification remains a closed embedded sheet in
source-chart coordinates. -/
theorem isClosedEmbedding_chartResolve (c : M ≃ₜ ℝ × ℝ) :
    Topology.IsClosedEmbedding (chartResolve c) :=
  (configurationChart c).symm.isClosedEmbedding.comp isClosedEmbedding_resolve

/-- No extra local branches appear after source and parameter-dependent target
coordinate changes: the entire closure is one explicitly parametrized sheet. -/
theorem range_chartResolve (c : M ≃ₜ ℝ × ℝ)
    (B : ℝ → (ℝ × (ℝ × ℝ)) → Y) (hB : ∀ s, Injective (B s)) :
    range (chartResolve c) =
      closure (familyDoublePoints (fun s p => B s (projection (c p)))) := by
  rw [chartResolve, range_comp, (configurationChart c).image_symm,
    closure_familyDoublePoints c B hB]

end Chart

namespace HeightGraph

/-- A branch projection whose double-curve height is the even function `q`.
This includes S8's MM7 and its flat oscillatory negative control. -/
def projection (q : ℝ × ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) :=
  ((p.1 - q (s, p.2)) * p.2, p.2 ^ 2, p.1)

/-- The actual four-dimensional lift, retaining the source height and depth. -/
def lift (q : ℝ × ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) : (ℝ × (ℝ × ℝ)) × ℝ :=
  (projection q s p, p.2)

/-- The entire lifted family is jointly smooth whenever its branch height is. -/
theorem smooth_lift {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => lift q z.1 z.2) := by
  fun_prop [lift, projection]

/-- Every lifted slice retains both source coordinates and is injective. -/
theorem injective_lift (q : ℝ × ℝ → ℝ) (s : ℝ) : Injective (lift q s) :=
  fun _p _r h => Prod.ext (congrArg (fun z => z.1.2.2) h)
    (congrArg (fun z : (ℝ × (ℝ × ℝ)) × ℝ => z.2) h)

/-- Linear coordinate reading recovers source height and depth from the lift. -/
def liftCoordinates (z : (ℝ × (ℝ × ℝ)) × ℝ) : ℝ × ℝ := (z.1.2.2, z.2)

/-- The source-coordinate reader is smooth on the full ambient space. -/
theorem smooth_liftCoordinates : ContDiff ℝ ∞ liftCoordinates :=
  contDiff_fst.snd.snd.prodMk contDiff_snd

/-- The graph lift has an actual smooth ambient left inverse. -/
theorem liftCoordinates_lift (q : ℝ × ℝ → ℝ) (s : ℝ) :
    LeftInverse liftCoordinates (lift q s) := fun _ => rfl

/-- Slice smoothness of the embedded lift. -/
theorem smooth_lift_slice {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (s : ℝ) :
    ContDiff ℝ ∞ (lift q s) :=
  (smooth_lift hq).comp (contDiff_const.prodMk contDiff_id)

/-- Each lifted slice is a topological embedding, including at the projected branch. -/
theorem isEmbedding_lift {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (s : ℝ) :
    Topology.IsEmbedding (lift q s) :=
  (liftCoordinates_lift q s).isEmbedding smooth_liftCoordinates.continuous
    (smooth_lift_slice hq s).continuous

/-- The actual lift differential is injective, as follows by differentiating
its constructed smooth left inverse. -/
theorem injective_fderiv_lift {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (s : ℝ) (p : ℝ × ℝ) : Injective (fderiv ℝ (lift q s) p) := by
  have hc := ((smooth_liftCoordinates.differentiable (by simp) (lift q s p)).hasFDerivAt.comp p
    ((smooth_lift_slice hq s).differentiable (by simp) p).hasFDerivAt).unique
      (hasFDerivAt_id p)
  exact (show LeftInverse (fderiv ℝ liftCoordinates (lift q s p))
    (fderiv ℝ (lift q s) p) from fun v => congrArg (fun L => L v) hc).injective

/-- Actual double points of this embedded graph projection. The fourth ambient
coordinate is `p.2`, so projecting does not forget over/under separation. -/
def doublePoints (q : ℝ × ℝ → ℝ) : Set Configuration :=
  {z | z.2.1 ≠ z.2.2 ∧ projection q z.1 z.2.1 = projection q z.1 z.2.2}

/-- A resolution retaining the double-curve height and the signed half-secant. -/
def resolve (q : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : Configuration :=
  (z.1, ((q z, z.2), (q z, -z.2)))

/-- The exact off-diagonal branch equation. Evenness retains the sheet-swap symmetry. -/
theorem mem_doublePoints_iff (q : ℝ × ℝ → ℝ)
    (hq : ∀ s y, q (s, -y) = q (s, y)) (z : Configuration) :
    z ∈ doublePoints q ↔ z = resolve q (coordinates z) ∧ z.2.1.2 ≠ 0 := by
  grind [doublePoints, projection, resolve, coordinates, Prod.ext_iff,
    sq_eq_sq_iff_eq_or_eq_neg, mul_eq_mul_left_iff]

/-- Coordinate reading is a left inverse even on the added diagonal. -/
theorem coordinates_resolve (q : ℝ × ℝ → ℝ) : LeftInverse coordinates (resolve q) :=
  fun _ => rfl

/-- Continuous branch heights yield a continuous resolution. -/
theorem continuous_resolve {q : ℝ × ℝ → ℝ} (hq : Continuous q) :
    Continuous (resolve q) :=
  continuous_fst.prodMk ((hq.prodMk continuous_snd).prodMk (hq.prodMk continuous_snd.neg))

/-- Smooth branch heights give a jointly smooth resolution. -/
theorem smooth_resolve {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (resolve q) :=
  contDiff_fst.prodMk ((hq.prodMk contDiff_snd).prodMk (hq.prodMk contDiff_snd.neg))

/-- This incidence compactification is embedded even in the oscillatory case;
embeddedness alone therefore cannot imply finite movie bifurcations. -/
theorem isEmbedding_resolve {q : ℝ × ℝ → ℝ} (hq : Continuous q) :
    Topology.IsEmbedding (resolve q) :=
  (coordinates_resolve q).isEmbedding continuous_coordinates (continuous_resolve hq)

/-- The image is the equalizer of its retraction and identity. -/
theorem range_resolve (q : ℝ × ℝ → ℝ) :
    range (resolve q) = {z | resolve q (coordinates z) = z} := by
  grind [coordinates_resolve]

/-- The full branch incidence, including the diagonal, is a closed embedded surface. -/
theorem isClosedEmbedding_resolve {q : ℝ × ℝ → ℝ} (hq : Continuous q) :
    Topology.IsClosedEmbedding (resolve q) :=
  ⟨isEmbedding_resolve hq, (range_resolve q).symm ▸ isClosed_eq
    ((continuous_resolve hq).comp continuous_coordinates) continuous_id⟩

/-- The distinct-source locus is the punctured resolution. -/
theorem image_resolve_ne_zero (q : ℝ × ℝ → ℝ)
    (hq : ∀ s y, q (s, -y) = q (s, y)) :
    resolve q '' {z : ℝ × ℝ | z.2 ≠ 0} = doublePoints q := by
  ext z
  simp only [mem_image, mem_ofPred_eq, mem_doublePoints_iff q hq]
  grind [resolve, coordinates]

/-- A single closed branch sheet compactifies all distinct-source incidences.
No finite-event conclusion is drawn for an arbitrary even smooth height. -/
theorem closure_doublePoints {q : ℝ × ℝ → ℝ} (hq : Continuous q)
    (heven : ∀ s y, q (s, -y) = q (s, y)) :
    closure (doublePoints q) = range (resolve q) := by
  rw [← image_resolve_ne_zero q heven, (isClosedEmbedding_resolve hq).closure_image_eq,
    dense_ne_zero.closure_eq, image_univ]

end HeightGraph

namespace MM7

/-- S8 §2.3: the double-curve height in the MM7 branch chart. -/
def height (z : ℝ × ℝ) : ℝ := z.2 ^ 4 - z.1 * z.2 ^ 2

/-- The MM7 incidence is a genuine smooth family, rather than supplied value paths. -/
theorem smooth_height : ContDiff ℝ ∞ height :=
  (contDiff_snd.pow 4).sub (contDiff_fst.mul (contDiff_snd.pow 2))

/-- Interchanging the two source points preserves the MM7 height. -/
theorem even_height (s y : ℝ) : height (s, -y) = height (s, y) := by
  simp [height]
  ring

/-- The singular-diagonal closure is one closed embedded sheet in S8's MM7 model. -/
theorem closure_doublePoints :
    closure (HeightGraph.doublePoints height) = range (HeightGraph.resolve height) :=
  HeightGraph.closure_doublePoints smooth_height.continuous even_height

/-- Height on the unordered resolution, with boundary coordinate `ξ=y²`. -/
def reducedHeight (z : ℝ × ℝ) : ℝ := z.2 ^ 2 - z.1 * z.2

/-- The reduced Jacobian of `(s,ξ) ↦ (s,h(s,ξ))`. -/
def reducedJacobian (z : ℝ × ℝ) : ℝ := 2 * z.2 - z.1

/-- The quotient height agrees exactly with the actual projected double-curve height. -/
theorem reducedHeight_sq (s y : ℝ) : reducedHeight (s, y ^ 2) = height (s, y) := by
  simp [height, reducedHeight, ← pow_mul]

/-- Compute the reduced Jacobian from the actual quotient height. -/
theorem hasDerivAt_reducedHeight (s ξ : ℝ) :
    HasDerivAt (fun η => reducedHeight (s, η)) (reducedJacobian (s, ξ)) ξ := by
  convert ((hasDerivAt_id ξ).pow 2).sub ((hasDerivAt_id ξ).const_mul s) using 1
  · rfl
  · simp [reducedJacobian]

/-- The MM7 reduced Jacobian has a uniformly nonzero inward derivative. -/
theorem hasDerivAt_reducedJacobian (s ξ : ℝ) :
    HasDerivAt (fun η => reducedJacobian (s, η)) 2 ξ := by
  convert ((hasDerivAt_id ξ).const_mul (2 : ℝ)).sub_const s using 1
  · rfl
  · norm_num

/-- The off-diagonal R2 curve is exactly the single graph `ξ=s/2`, for `s>0`. -/
theorem r2_iff (s ξ : ℝ) :
    0 < ξ ∧ reducedJacobian (s, ξ) = 0 ↔ 0 < s ∧ ξ = s / 2 := by
  grind [reducedJacobian]

/-- No interior R2 cusp can occur or accumulate toward the branch point in this
model: the second quotient-height derivative is the nonzero constant two. -/
theorem no_r2_cusp (s ξ : ℝ) :
    ¬ (reducedJacobian (s, ξ) = 0 ∧
      deriv (fun η => reducedJacobian (s, η)) ξ = 0) := by
  simp only [(hasDerivAt_reducedJacobian s ξ).deriv, OfNat.ofNat_ne_zero, and_false, not_false_eq_true]

/-- The boundary exceptional locus contains exactly the MM7 germ at the origin. -/
theorem boundary_exceptional_eq_singleton :
    {z : ℝ × ℝ | z.2 = 0 ∧ reducedJacobian z = 0} = {(0, 0)} := by
  ext z
  grind [reducedJacobian, Prod.ext_iff]

/-- The boundary exceptional set is finite by an explicit singleton calculation. -/
theorem finite_boundary_exceptional :
    {z : ℝ × ℝ | z.2 = 0 ∧ reducedJacobian z = 0}.Finite :=
  boundary_exceptional_eq_singleton.symm ▸ finite_singleton (0, 0)

/-- Exact source separation of an ordered opposite pair; the ambient depth
separation is the same nonzero quantity when `y ≠ 0`. -/
theorem source_separation (t y : ℝ) :
    dist (t, y) (t, -y) = 2 * |y| := by
  simp [Prod.dist_eq, Real.dist_eq, ← two_mul, abs_mul]

/-- Every fixed-radius diagonal tube contains a genuine MM7 R2 point. Excision
must retain the quotient boundary, rather than discard a uniform source tube. -/
theorem r2_arbitrarily_close {ε : ℝ} (hε : 0 < ε) :
    ∃ s y : ℝ, 0 < s ∧ y ≠ 0 ∧ reducedJacobian (s, y ^ 2) = 0 ∧
      (s, ((height (s, y), y), (height (s, y), -y))) ∈ HeightGraph.doublePoints height ∧
      dist (height (s, y), y) (height (s, y), -y) < ε := by
  have hy : 0 < ε / 4 := div_pos hε (by norm_num)
  refine ⟨2 * (ε / 4) ^ 2, ε / 4,
    mul_pos (by norm_num) (sq_pos_of_pos hy), hy.ne', ?_,
    (HeightGraph.mem_doublePoints_iff height even_height _).2 ⟨rfl, hy.ne'⟩, ?_⟩
  · simp [reducedJacobian]
  · rw [source_separation, abs_of_pos hy]
    linarith

end MM7

end ExoticS4.Movie.ProjectionBranch
