module

public import ExoticS4.Lib.Gl2.Matching
public import ExoticS4.Lib.Gl2.Blanchet.RadialProductCollar
public import TauCeti.Geometry.Manifold.SmoothEmbedding.EqLine
public import TauCeti.Geometry.Manifold.Immersion.ModelChange
public import TauCeti.Geometry.Manifold.Instances.Icc
public import TauCeti.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Convex.StrictConvexSpace

/-!
# Smooth chord realizations of noncrossing matchings

The blue matchings used as disk webs in BHPW l.597–620 and F l.1203–1219
are realized by disjoint smooth chords. The endpoints are fixed independently
of the matching. This is an object construction, not the cup-foam basis of
BHPW l.584–591, 1007–1067.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet

open Set Function Topology
open scoped Manifold ContDiff

namespace MatchingChord

/-- Rational parametrization of the unit circle, omitting one point;
used to fix the ordered endpoints (BHPW l.597–600; F l.1203–1206). -/
def point (s : ℝ) : DiskPlane :=
  !₂[(1 - s ^ 2) / (1 + s ^ 2), (2 * s) / (1 + s ^ 2)]

/-- The denominator of the fixed endpoint coordinates is positive
(BHPW l.597–600; F l.1203–1206). -/
theorem denominator_pos (s : ℝ) : 0 < 1 + s ^ 2 := by
  positivity

/-- The prescribed endpoints are on the unit circle
(BHPW l.597–600; F l.1203–1206). -/
theorem norm_point (s : ℝ) : ‖point s‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp only [EuclideanSpace.real_norm_sq_eq, point, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
  field_simp [(denominator_pos s).ne']
  ring

/-- The circle parameter is recovered from its two coordinates
(BHPW l.597–600; F l.1203–1206). -/
theorem recover_point (s : ℝ) : (point s) 1 / (1 + (point s) 0) = s := by
  dsimp [point]
  field_simp [(denominator_pos s).ne']
  ring

/-- Distinct parameters specify distinct endpoints
(BHPW l.597–600; F l.1203–1206). -/
theorem injective_point : Injective point :=
  (show LeftInverse (fun x : DiskPlane => x 1 / (1 + x 0)) point from recover_point).injective

/-- An affine functional vanishing on the chord with parameters `a`, `b`
(BHPW l.597–600; F l.1203–1206). -/
def side (a b : ℝ) (x : DiskPlane) : ℝ :=
  (1 - a * b) * x 0 + (a + b) * x 1 - (1 + a * b)

/-- The sign of the chord functional detects the interval between its
parameters (BHPW l.597–600; F l.1203–1206). -/
theorem side_point (a b s : ℝ) :
    side a b (point s) = -2 * (s - a) * (s - b) / (1 + s ^ 2) := by
  dsimp [side, point]
  field_simp [(denominator_pos s).ne']
  ring

/-- A parametrized straight segment in the plane
(BHPW l.597–600; F l.1203–1206). -/
def segmentPoint (x y : DiskPlane) (t : ℝ) : DiskPlane := (1 - t) • x + t • y

/-- The same segment extends to an affine line
(BHPW l.597–600; F l.1203–1206). -/
theorem segmentPoint_eq_line (x y : DiskPlane) (t : ℝ) :
    segmentPoint x y t = x + t • (y - x) := by
  simp only [segmentPoint, sub_smul, one_smul, smul_sub]
  abel

/-- A chord functional is affine on every segment
(BHPW l.597–600; F l.1203–1206). -/
theorem side_segmentPoint (a b : ℝ) (x y : DiskPlane) (t : ℝ) :
    side a b (segmentPoint x y t) = (1 - t) * side a b x + t * side a b y := by
  change (1 - a * b) * ((1 - t) * x 0 + t * y 0) +
    (a + b) * ((1 - t) * x 1 + t * y 1) - (1 + a * b) = _
  dsimp [side]
  ring

/-- Distinct endpoints give a genuine smooth embedded affine line
(BHPW l.597–600; F l.1203–1206). -/
theorem isSmoothEmbedding_segmentPoint {x y : DiskPlane} (h : x ≠ y) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, DiskPlane) ∞ (segmentPoint x y) := by
  refine TauCeti.isSmoothEmbedding_of_eq_line (by norm_num)
    ((contDiff_const.sub contDiff_id).smul contDiff_const |>.add
      (contDiff_id.smul contDiff_const)) ?_ ?_ ?_
    (f' := fun _ => y - x) (p := x) (e := y - x) (sub_ne_zero.mpr h.symm) (R := 0)
    (fun t _ => segmentPoint_eq_line x y t)
  · exact fun s t hst => smul_left_injective ℝ (sub_ne_zero.mpr h.symm)
      (add_left_cancel ((segmentPoint_eq_line x y s).symm.trans
        (hst.trans (segmentPoint_eq_line x y t))))
  · intro s
    simpa only [one_smul] using
      (((hasDerivAt_id s).smul_const (y - x)).const_add x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (segmentPoint_eq_line x y))
  · exact fun _ => sub_ne_zero.mpr h.symm

/-- The inclusion of the compact parameter interval in an ambient product
is smooth also at its endpoints (BHPW l.597–600; F l.1203–1206). -/
theorem isSmoothEmbedding_intervalAxis (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    Manifold.IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, ℝ × G) ∞
      (fun t : unitInterval => ((t : ℝ), (0 : G))) := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := G) ?_, ?_⟩
  · refine fun t =>
      let h := isImmersionOfComplement_subtypeVal_Icc (n := ∞) t
      let e := (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 1)) Unit).symm.trans
        h.equiv
      Manifold.IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop)
        (e.prodCongr (ContinuousLinearEquiv.refl ℝ G)) h.domChart
        (h.codChart.prod (OpenPartialHomeomorph.refl G))
        h.mem_domChart_source ?_ h.domChart_mem_maximalAtlas ?_ ?_
    · exact ⟨h.mem_codChart_source, mem_univ _⟩
    · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      · exact contMDiffOn_iff_contDiffOn.mpr
          ((contMDiffOn_iff_contDiffOn.mp
            (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)).prodMap
              contDiffOn_id)
      · exact contMDiffOn_iff_contDiffOn.mpr
          ((contMDiffOn_iff_contDiffOn.mp
            (contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)).prodMap
              contDiffOn_id)
    · intro u hu
      exact Prod.ext (h.writtenInCharts hu) rfl
  · exact (isEmbedding_prodMkLeft (0 : G)).comp IsEmbedding.subtypeVal

/-- An injective linear map of the interval is smooth through its endpoints
(BHPW l.597–600; F l.1203–1206). -/
theorem isSmoothEmbedding_intervalLinear (L : ℝ →L[ℝ] DiskPlane) (hL : Injective L) :
    Manifold.IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, DiskPlane) ∞
      (fun t : unitInterval => L (t : ℝ)) := by
  let h := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hL
  let e := L.coprodSubtypeLEquivOfIsCompl h.isCompl_complement (LinearMap.ker_eq_bot.mpr hL)
  have he (t : ℝ) : e (t, 0) = L t := by
    change (e : ℝ × h.complement →L[ℝ] DiskPlane) (t, 0) = L t
    simp [e, ContinuousLinearMap.coe_coprodSubtypeLEquivOfIsCompl]
  suffices hs : Manifold.IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, DiskPlane) ∞
      (fun t : unitInterval => e ((t : ℝ), 0)) by simpa only [he] using hs
  refine ⟨TauCeti.isImmersion_iff_forall_isImmersionAt.mpr ?_,
    e.toHomeomorph.isEmbedding.comp (isSmoothEmbedding_intervalAxis h.complement).isEmbedding⟩
  exact fun t => TauCeti.isImmersionAt_diffeomorph_comp_of_image_range_eq e
    (by simp) e.toDiffeomorph (by simp)
    ((isSmoothEmbedding_intervalAxis h.complement).isImmersion.isImmersionAt t)

/-- The compact chord is smooth up to both boundary endpoints
(BHPW l.597–600; F l.1203–1206). -/
def segmentEmbedding (x y : DiskPlane) (h : x ≠ y) :
    TauCeti.SmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, DiskPlane) ∞ unitInterval DiskPlane := by
  let shift : DiskPlane ≃ₘ^∞⟮𝓘(ℝ, DiskPlane), 𝓘(ℝ, DiskPlane)⟯ DiskPlane :=
    { toEquiv := (Homeomorph.addLeft x).toEquiv
      contMDiff_toFun := contMDiff_const.add contMDiff_id
      contMDiff_invFun := contMDiff_const.neg.add contMDiff_id }
  exact TauCeti.SmoothEmbedding.ofIsSmoothEmbedding
    (shift ∘ fun t : unitInterval => (1 : ℝ →L[ℝ] ℝ).smulRight (y - x) (t : ℝ))
    (TauCeti.isSmoothEmbedding_diffeomorph_comp
      (isSmoothEmbedding_intervalLinear ((1 : ℝ →L[ℝ] ℝ).smulRight (y - x))
        (smul_left_injective ℝ (sub_ne_zero.mpr h.symm))) shift)

/-- The actual parametrization of the compact chord
(BHPW l.597–600; F l.1203–1206). -/
@[simp] theorem segmentEmbedding_apply (x y : DiskPlane) (h : x ≠ y) (t : unitInterval) :
    segmentEmbedding x y h t = segmentPoint x y t := by
  simp only [segmentEmbedding, TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply,
    comp_apply]
  exact (segmentPoint_eq_line x y t).symm

/-- The interior of a chord between distinct circle points lies in the
open disk (BHPW l.597–600; F l.1203–1206). -/
theorem norm_segmentPoint_lt {a b t : ℝ} (hab : a ≠ b) (ht0 : 0 < t) (ht1 : t < 1) :
    ‖segmentPoint (point a) (point b) t‖ < 1 :=
  norm_combo_lt_of_ne (norm_point a).le (norm_point b).le
    (injective_point.ne hab) (sub_pos.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- The functional vanishes on the whole chord that defines it
(BHPW l.597–600; F l.1203–1206). -/
theorem side_own_segment (a b t : ℝ) :
    side a b (segmentPoint (point a) (point b) t) = 0 := by
  simp [side_segmentPoint, side_point]

/-- Points with parameters strictly between the ends lie on the same
open side of the chord (BHPW l.597–600; F l.1203–1206). -/
theorem side_point_pos {a b s : ℝ} (has : a < s) (hsb : s < b) :
    0 < side a b (point s) := by
  rw [side_point, show -2 * (s - a) * (s - b) = 2 * (s - a) * (b - s) by ring]
  exact div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr has))
    (sub_pos.mpr hsb)) (denominator_pos s)

/-- Points after both ends lie on the opposite open side of the chord
(BHPW l.597–600; F l.1203–1206). -/
theorem side_point_neg {a b s : ℝ} (has : a < s) (hbs : b < s) :
    side a b (point s) < 0 := by
  rw [side_point]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr has))
      (sub_pos.mpr hbs)) (denominator_pos s)

/-- A segment whose endpoints lie on one open side remains strictly on
that side (BHPW l.597–600; F l.1203–1206). -/
theorem side_segment_ne_zero {a b c d : ℝ}
    (h : (0 < side a b (point c) ∧ 0 < side a b (point d)) ∨
      (side a b (point c) < 0 ∧ side a b (point d) < 0)) (t : unitInterval) :
    side a b (segmentPoint (point c) (point d) t) ≠ 0 := by
  rw [side_segmentPoint]
  exact h.elim
    (fun h => ((convex_Ioi (0 : ℝ)) h.1 h.2
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))).ne')
    (fun h => ((convex_Iio (0 : ℝ)) h.1 h.2
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))).ne)

/-- Separation by an affine functional excludes intersections of the
entire compact chords (BHPW l.597–600; F l.1203–1206). -/
theorem disjoint_segments_of_side {a b c d : ℝ}
    (h : (0 < side a b (point c) ∧ 0 < side a b (point d)) ∨
      (side a b (point c) < 0 ∧ side a b (point d) < 0)) :
    Disjoint (range (fun t : unitInterval => segmentPoint (point a) (point b) t))
      (range (fun t : unitInterval => segmentPoint (point c) (point d) t)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
  exact side_segment_ne_zero h u
    ((congrArg (side a b) hu).trans (side_own_segment a b t))

/-- Each pair is represented by its smaller endpoint
(BHPW l.597–600; F l.1203–1206). -/
abbrev Lower {m : ℕ} (a : Matching m) := {i : Fin (2 * m) // i < a.σ i}

/-- The smaller endpoints index exactly `m` pairs
(BHPW l.597–600; F l.1203–1206). -/
theorem card_lower {m : ℕ} (a : Matching m) : Fintype.card (Lower a) = m := by
  let e : Lower a ≃ {i : Fin (2 * m) // ¬i < a.σ i} :=
    { toFun := fun i => ⟨a.σ i, by simpa only [a.invol] using not_lt.mpr i.property.le⟩
      invFun := fun i => ⟨a.σ i, by simpa only [a.invol] using
          (lt_of_le_of_ne (not_lt.mp i.property) (a.noFix i))⟩
      left_inv := fun i => Subtype.ext (a.invol i)
      right_inv := fun i => Subtype.ext (a.invol i) }
  have hsum := Fintype.card_subtype_compl (fun i : Fin (2 * m) => i < a.σ i)
  simp only [Fintype.card_fin, ← Fintype.card_congr e] at hsum
  change Fintype.card (Lower a) = 2 * m - Fintype.card (Lower a) at hsum
  omega

/-- Arc labels for the embedded realization of a matching
(BHPW l.597–600; F l.1203–1206). -/
def lowerEquivFin {m : ℕ} (a : Matching m) : Lower a ≃ Fin m :=
  Fintype.equivFinOfCardEq (card_lower a)

/-- Two distinct matching pairs, ordered by their smaller endpoints,
are either separated or nested (BHPW l.597–600; F l.1203–1206). -/
theorem separated_or_nested {m : ℕ} (a : Matching m) (i j : Lower a)
    (hij : (i : Fin (2 * m)) < j) :
    a.σ i < j ∨ (i.val < j ∧ j.val < a.σ i ∧ a.σ j < a.σ i) := by
  rcases lt_trichotomy (a.σ i) j.val with h | h | h
  · exact Or.inl h
  · exact ((not_lt_of_ge hij.le)
      (by simpa only [← h, a.invol] using j.property)).elim
  · exact Or.inr ⟨hij, h, (a.noncrossing i j hij h).2⟩

/-- The entire compact chord on a specified matching pair
(BHPW l.597–600; F l.1203–1206). -/
def chord {m : ℕ} (a : Matching m) (i : Lower a) (t : unitInterval) : DiskPlane :=
  segmentPoint (point (i.val.val : ℝ)) (point ((a.σ i).val : ℝ)) t

/-- The noncrossing condition separates the actual compact chords,
including their endpoints (BHPW l.597–600; F l.1203–1206). -/
theorem disjoint_chord_of_lt {m : ℕ} (a : Matching m) (i j : Lower a)
    (hij : (i : Fin (2 * m)) < j) : Disjoint (range (chord a i)) (range (chord a j)) := by
  rcases separated_or_nested a i j hij with h | ⟨hij, hj, hs⟩
  · exact disjoint_segments_of_side (Or.inr
      ⟨side_point_neg (by exact_mod_cast hij) (by exact_mod_cast h),
        side_point_neg (by exact_mod_cast hij.trans j.property)
          (by exact_mod_cast h.trans j.property)⟩)
  · exact disjoint_segments_of_side (Or.inl
      ⟨side_point_pos (by exact_mod_cast hij) (by exact_mod_cast hj),
        side_point_pos (by exact_mod_cast hij.trans j.property) (by exact_mod_cast hs)⟩)

/-- Distinct matching pairs have disjoint compact images
(BHPW l.597–600; F l.1203–1206). -/
theorem pairwise_disjoint_chord {m : ℕ} (a : Matching m) :
    Pairwise (fun i j : Lower a => Disjoint (range (chord a i)) (range (chord a j))) := by
  intro i j h
  exact (lt_or_gt_of_ne (show i.val ≠ j.val from fun hv => h (Subtype.ext hv))).elim
    (disjoint_chord_of_lt a i j) (fun hj => (disjoint_chord_of_lt a j i hj).symm)

/-- The smaller endpoint of the arc with a specified finite label
(BHPW l.597–600; F l.1203–1206). -/
def lower {m : ℕ} (a : Matching m) (i : Fin m) : Lower a := (lowerEquivFin a).symm i

/-- The endpoint parameters of each arc are distinct
(BHPW l.597–600; F l.1203–1206). -/
theorem lower_parameter_ne {m : ℕ} (a : Matching m) (i : Fin m) :
    ((lower a i).val.val : ℝ) ≠ ((a.σ (lower a i)).val : ℝ) := by
  exact ne_of_lt (by exact_mod_cast (lower a i).property)

/-- The smoothly embedded arc representing a matching pair
(BHPW l.597–600; F l.1203–1206). -/
def arc {m : ℕ} (a : Matching m) (i : Fin m) :
    TauCeti.SmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, DiskPlane) ∞ unitInterval DiskPlane :=
  segmentEmbedding (point ((lower a i).val.val : ℝ))
    (point ((a.σ (lower a i)).val : ℝ)) (injective_point.ne (lower_parameter_ne a i))

/-- The compact embedded arc has the prescribed chord parametrization
(BHPW l.597–600; F l.1203–1206). -/
@[simp] theorem arc_apply {m : ℕ} (a : Matching m) (i : Fin m) (t : unitInterval) :
    arc a i t = chord a (lower a i) t := segmentEmbedding_apply _ _ _ _

/-- The entire arc map agrees with its chord, including both ends
(BHPW l.597–600; F l.1203–1206). -/
@[simp] theorem coe_arc {m : ℕ} (a : Matching m) (i : Fin m) :
    ⇑(arc a i) = chord a (lower a i) := funext (arc_apply a i)

/-- Simultaneous smooth realization of every pair of a noncrossing
matching in the fixed closed disk. There are no circle components
(BHPW l.597–600; F l.1203–1219). -/
def realization {m : ℕ} (a : Matching m) : EmbeddedBlueTangle m 0 where
  arc := arc a
  circles := TauCeti.SmoothLinkEmbedding.empty
  arc_disjoint := fun i j hij => by
    simpa only [coe_arc] using pairwise_disjoint_chord a
      (show lower a i ≠ lower a j from ((lowerEquivFin a).symm.injective.ne hij))
  arc_circle_disjoint := fun _ j => Fin.elim0 j
  arc_interior := fun i t ht0 ht1 => by
    simpa only [arc_apply, chord] using norm_segmentPoint_lt (lower_parameter_ne a i) ht0 ht1
  arc_boundary := fun i => by
    simp [arc_apply, chord, segmentPoint, norm_point]
  circle_interior := fun j => Fin.elim0 j

/-- The original boundary label of an endpoint of the realized tangle
(BHPW l.597–600; F l.1203–1206). -/
def endpointIndex {m : ℕ} (a : Matching m) (z : Fin m × Bool) : Fin (2 * m) :=
  if z.2 then a.σ (lower a z.1) else lower a z.1

/-- Both ends of every realized arc have precisely the prescribed fixed
circle coordinates (BHPW l.597–600; F l.1203–1206). -/
theorem endpoint_realization {m : ℕ} (a : Matching m) (z : Fin m × Bool) :
    (realization a).endpoint z = point ((endpointIndex a z).val : ℝ) := by
  rcases z with ⟨i, b⟩
  cases b <;> simp [realization, EmbeddedBlueTangle.endpoint, endpointIndex, chord, segmentPoint]

/-- The original labels exhaust the endpoints of the realized matching
(BHPW l.597–600; F l.1203–1206). -/
theorem surjective_endpointIndex {m : ℕ} (a : Matching m) : Surjective (endpointIndex a) := by
  intro j
  by_cases hj : j < a.σ j
  · exact ⟨((lowerEquivFin a) ⟨j, hj⟩, false), by simp [endpointIndex, lower]⟩
  · exact ⟨((lowerEquivFin a) ⟨a.σ j, by simpa only [a.invol] using
        (lt_of_le_of_ne (not_lt.mp hj) (a.noFix j))⟩, true),
      by simp [endpointIndex, lower, a.invol]⟩

/-- The labels of the actual distinct endpoints are faithful
(BHPW l.597–600; F l.1203–1206). -/
theorem injective_endpointIndex {m : ℕ} (a : Matching m) : Injective (endpointIndex a) := by
  intro x y h
  exact (realization a).injective_endpoint
    ((endpoint_realization a x).trans
      ((congrArg (fun i : Fin (2 * m) => point (i.val : ℝ)) h).trans
        (endpoint_realization a y).symm))

/-- The actual oriented arc ends are in bijection with the fixed boundary
labels (BHPW l.597–600; F l.1203–1206). -/
def endpointEquiv {m : ℕ} (a : Matching m) : (Fin m × Bool) ≃ Fin (2 * m) :=
  Equiv.ofBijective (endpointIndex a) ⟨injective_endpointIndex a, surjective_endpointIndex a⟩

/-- Exchanging the ends of one embedded arc realizes exactly the original
matching involution (BHPW l.597–600; F l.1203–1206). -/
theorem endpointIndex_flip {m : ℕ} (a : Matching m) (z : Fin m × Bool) :
    endpointIndex a (z.1, !z.2) = a.σ (endpointIndex a z) := by
  rcases z with ⟨i, b⟩
  cases b <;> simp [endpointIndex, a.invol]

/-- All matching realizations have the same entire prescribed endpoint
set, independently of the pairing (BHPW l.597–600; F l.1203–1206). -/
theorem range_endpoint {m : ℕ} (a : Matching m) :
    range (realization a).endpoint = range (fun i : Fin (2 * m) => point (i.val : ℝ)) := by
  rw [show (realization a).endpoint =
    (fun i : Fin (2 * m) => point (i.val : ℝ)) ∘ endpointIndex a from
      funext (endpoint_realization a), range_comp,
    (surjective_endpointIndex a).range_eq, image_univ]

/-- Any two matching realizations have exactly the same endpoints
(BHPW l.597–600; F l.1203–1206). -/
theorem range_endpoint_eq {m : ℕ} (a b : Matching m) :
    range (realization a).endpoint = range (realization b).endpoint :=
  (range_endpoint a).trans (range_endpoint b).symm

/-- Their specified inward radial intervals agree, although straight
chords are not asserted to have radial ends (BHPW l.597–620; F l.1213–1219). -/
theorem radialRange_eq {m : ℕ} (a b : Matching m) (ε : ℝ) :
    range ((realization a).radialParametrization ε) =
      range ((realization b).radialParametrization ε) :=
  (realization a).radialRange_eq_of_endpoints (realization b) (range_endpoint_eq a b) ε

/-- The squared radius along an affine segment retains its entire chord
length (BHPW l.597–600; F l.1203–1219). -/
theorem norm_segmentPoint_sq (x y : DiskPlane) (t : ℝ) :
    ‖segmentPoint x y t‖ ^ 2 = (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 -
      t * (1 - t) * ‖y - x‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, segmentPoint,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The squared radius of a circle chord is an explicit quadratic
(BHPW l.597–600; F l.1203–1219). -/
theorem norm_circle_segment_sq (a b t : ℝ) :
    ‖segmentPoint (point a) (point b) t‖ ^ 2 =
      1 - t * (1 - t) * ‖point b - point a‖ ^ 2 := by
  simp [norm_segmentPoint_sq, norm_point]

/-- The derivative of squared radius along a circle chord determines
its endpoint transversality (BHPW l.597–600; F l.1203–1219). -/
theorem hasDerivAt_radius_sq (a b t : ℝ) :
    HasDerivAt (fun s => ‖segmentPoint (point a) (point b) s‖ ^ 2)
      ((2 * t - 1) * ‖point b - point a‖ ^ 2) t := by
  simp only [norm_circle_segment_sq]
  exact ((hasDerivAt_const t (1 : ℝ)).sub
    (((hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub
      (hasDerivAt_id t))).mul_const (‖point b - point a‖ ^ 2))).congr_deriv (by
        dsimp
        ring)

/-- Distinct endpoints give a strictly negative inward derivative of
squared radius at the first end (BHPW l.597–600; F l.1203–1219). -/
theorem radius_derivative_neg {a b : ℝ} (hab : a ≠ b) :
    -‖point b - point a‖ ^ 2 < 0 := by
  exact neg_neg_of_pos (sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (injective_point.ne hab.symm))))

/-- The matching arc extensions meet the boundary circle transversely
at both ends, with the inward direction specified at each end
(BHPW l.597–600; F l.1203–1219). -/
theorem radius_endpoint_derivatives {m : ℕ} (a : Matching m) (i : Fin m) :
    ∃ d : ℝ, d < 0 ∧
      HasDerivAt (fun t => ‖segmentPoint (point ((lower a i).val.val : ℝ))
        (point ((a.σ (lower a i)).val : ℝ)) t‖ ^ 2) d 0 ∧
      HasDerivAt (fun t => ‖segmentPoint (point ((lower a i).val.val : ℝ))
        (point ((a.σ (lower a i)).val : ℝ)) t‖ ^ 2) (-d) 1 := by
  refine ⟨-‖point ((a.σ (lower a i)).val : ℝ) - point ((lower a i).val.val : ℝ)‖ ^ 2,
    radius_derivative_neg (lower_parameter_ne a i), ?_, ?_⟩
  · simpa using hasDerivAt_radius_sq ((lower a i).val.val : ℝ)
      ((a.σ (lower a i)).val : ℝ) 0
  · simpa only [show (2 : ℝ) * 1 - 1 = 1 by norm_num, one_mul, neg_neg] using
      hasDerivAt_radius_sq ((lower a i).val.val : ℝ) ((a.σ (lower a i)).val : ℝ) 1

/-- The product filling of any matching has exactly the same fixed
vertical side boundary (BHPW l.597–620; F l.1213–1219). -/
theorem productTrace_inter_side {m : ℕ} (a : Matching m) :
    range (realization a).productParametrization ∩
      (Metric.sphere 0 1 ×ˢ Icc 0 1) =
        range (fun i : Fin (2 * m) => point (i.val : ℝ)) ×ˢ Icc 0 1 := by
  rw [(realization a).productTrace_inter_side, range_endpoint]

/-- Reversing the compact interval preserves smoothness at its endpoints
(BHPW l.597–600; F l.1203–1219). -/
def intervalReversal : unitInterval ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval where
  toEquiv := unitInterval.symmHomeomorph.toEquiv
  contMDiff_toFun := unitInterval.contMDiff_symm
  contMDiff_invFun := unitInterval.contMDiff_symm

/-- Reverse an arc when its smaller endpoint has the outgoing parity
(BHPW l.597–600; F l.1203–1219). -/
def orientedArc {m : ℕ} (a : Matching m) (i : Fin m) :
    TauCeti.SmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, DiskPlane) ∞ unitInterval DiskPlane :=
  if Even (lower a i).val.val then arc a i else
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (arc a i ∘ unitInterval.symm)
      (TauCeti.isSmoothEmbedding_comp_diffeomorph intervalReversal (arc a i).isSmoothEmbedding)

/-- Parametrizing an arc from its even endpoint to its odd endpoint
(BHPW l.597–600; F l.1203–1219). -/
theorem orientedArc_apply {m : ℕ} (a : Matching m) (i : Fin m) (t : unitInterval) :
    orientedArc a i t = arc a i (if Even (lower a i).val.val then t else unitInterval.symm t) := by
  by_cases h : Even (lower a i).val.val
  all_goals simp [orientedArc, h, TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply]

/-- Reorienting the arcs preserves their whole compact images
(BHPW l.597–600; F l.1203–1219). -/
theorem range_orientedArc {m : ℕ} (a : Matching m) (i : Fin m) :
    range (orientedArc a i) = range (arc a i) := by
  by_cases h : Even (lower a i).val.val
  · simp [orientedArc, h]
  · simpa [orientedArc, h, TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding] using
      unitInterval.symm_bijective.surjective.range_comp (arc a i)

/-- An actual matching tangle whose incoming endpoints have even labels
and whose outgoing endpoints have odd labels
(BHPW l.597–600; F l.1203–1219). -/
def orientedRealization {m : ℕ} (a : Matching m) : EmbeddedBlueTangle m 0 where
  arc := orientedArc a
  circles := TauCeti.SmoothLinkEmbedding.empty
  arc_disjoint := fun i j hij => by
    simpa only [range_orientedArc, coe_arc] using pairwise_disjoint_chord a
      (show lower a i ≠ lower a j from ((lowerEquivFin a).symm.injective.ne hij))
  arc_circle_disjoint := fun _ j => Fin.elim0 j
  arc_interior := fun i t ht0 ht1 => by
    rw [orientedArc_apply]
    split_ifs
    · simpa only [arc_apply, chord] using norm_segmentPoint_lt (lower_parameter_ne a i) ht0 ht1
    · simpa only [arc_apply, chord, unitInterval.coe_symm_eq] using
        norm_segmentPoint_lt (lower_parameter_ne a i) (sub_pos.mpr ht1) (sub_lt_self 1 ht0)
  arc_boundary := fun i => by
    by_cases h : Even (lower a i).val.val <;>
      simp [orientedArc_apply, h, arc_apply, chord, segmentPoint, norm_point]
  circle_interior := fun j => Fin.elim0 j

/-- The original boundary labels of the reoriented arc ends
(BHPW l.597–600; F l.1203–1219). -/
def orientedEndpointIndex {m : ℕ} (a : Matching m) (z : Fin m × Bool) : Fin (2 * m) :=
  endpointIndex a (z.1, if Even (lower a z.1).val.val then z.2 else !z.2)

/-- Reorientation changes the endpoint labels by exactly their reversal
(BHPW l.597–600; F l.1203–1219). -/
theorem oriented_endpoint_realization {m : ℕ} (a : Matching m) (z : Fin m × Bool) :
    (orientedRealization a).endpoint z = point ((orientedEndpointIndex a z).val : ℝ) := by
  rcases z with ⟨i, b⟩
  cases b <;> by_cases h : Even (lower a i).val.val <;>
    simp [orientedRealization, EmbeddedBlueTangle.endpoint, orientedArc_apply,
      orientedEndpointIndex, endpointIndex, h, chord, segmentPoint]

/-- The incoming endpoints have even labels and the outgoing endpoints
have odd labels, independently of the matching
(BHPW l.597–600; F l.1203–1219). -/
theorem even_orientedEndpointIndex {m : ℕ} (a : Matching m) (i : Fin m) (b : Bool) :
    Even (orientedEndpointIndex a (i, b)).val ↔ b = false := by
  cases b <;> by_cases h : Even (lower a i).val.val <;>
    simp [orientedEndpointIndex, endpointIndex, a.even_apply_iff, h]

/-- Reorientation retains exactly the given matching involution
(BHPW l.597–600; F l.1203–1219). -/
theorem orientedEndpointIndex_flip {m : ℕ} (a : Matching m) (z : Fin m × Bool) :
    orientedEndpointIndex a (z.1, !z.2) = a.σ (orientedEndpointIndex a z) := by
  rcases z with ⟨i, b⟩
  cases b <;> by_cases h : Even (lower a i).val.val <;>
    simp [orientedEndpointIndex, endpointIndex, h, a.invol]

/-- Reorientation still exhausts the entire fixed boundary label set
(BHPW l.597–600; F l.1203–1219). -/
theorem surjective_orientedEndpointIndex {m : ℕ} (a : Matching m) :
    Surjective (orientedEndpointIndex a) := by
  intro j
  obtain ⟨⟨i, b⟩, rfl⟩ := surjective_endpointIndex a j
  by_cases h : Even (lower a i).val.val
  · exact ⟨(i, b), by simp [orientedEndpointIndex, h]⟩
  · exact ⟨(i, !b), by simp [orientedEndpointIndex, h]⟩

/-- The incoming and outgoing labels faithfully describe the actual ends
(BHPW l.597–600; F l.1203–1219). -/
theorem injective_orientedEndpointIndex {m : ℕ} (a : Matching m) :
    Injective (orientedEndpointIndex a) := by
  intro x y h
  exact (orientedRealization a).injective_endpoint
    ((oriented_endpoint_realization a x).trans
      ((congrArg (fun i : Fin (2 * m) => point (i.val : ℝ)) h).trans
        (oriented_endpoint_realization a y).symm))

/-- The fixed boundary labels, with their prescribed incoming/outgoing
parities, identify all arc ends (BHPW l.597–600; F l.1203–1219). -/
def orientedEndpointEquiv {m : ℕ} (a : Matching m) : (Fin m × Bool) ≃ Fin (2 * m) :=
  Equiv.ofBijective (orientedEndpointIndex a)
    ⟨injective_orientedEndpointIndex a, surjective_orientedEndpointIndex a⟩

/-- Every admissibly oriented matching has precisely the same endpoint
positions as the original chord realization
(BHPW l.597–600; F l.1203–1219). -/
theorem range_oriented_endpoint {m : ℕ} (a : Matching m) :
    range (orientedRealization a).endpoint =
      range (fun i : Fin (2 * m) => point (i.val : ℝ)) := by
  rw [show (orientedRealization a).endpoint =
    (fun i : Fin (2 * m) => point (i.val : ℝ)) ∘ orientedEndpointIndex a from
      funext (oriented_endpoint_realization a), range_comp,
    (surjective_orientedEndpointIndex a).range_eq, image_univ]

/-- The incoming and outgoing endpoint subsets are fixed separately,
with the admissible alternating boundary orientation
(BHPW l.597–600; F l.1203–1219). -/
theorem range_oriented_endpoint_at {m : ℕ} (a : Matching m) (b : Bool) :
    range (fun i : Fin m => (orientedRealization a).endpoint (i, b)) =
      range (fun j : {j : Fin (2 * m) // Even j.val ↔ b = false} => point (j.val.val : ℝ)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i, rfl⟩
    exact ⟨⟨orientedEndpointIndex a (i, b), even_orientedEndpointIndex a i b⟩,
      (oriented_endpoint_realization a (i, b)).symm⟩
  · rintro _ ⟨⟨j, hj⟩, rfl⟩
    obtain ⟨⟨i, c⟩, hc⟩ := surjective_orientedEndpointIndex a j
    have hp : c = false ↔ b = false :=
      (show Even j.val ↔ c = false from hc ▸ even_orientedEndpointIndex a i c).symm.trans hj
    have hcb : c = b := by
      cases b <;> cases c <;> simp_all only [Bool.true_eq_false, iff_false,
        iff_true, not_true_eq_false]
    exact ⟨i, (oriented_endpoint_realization a (i, b)).trans
      (congrArg (fun k : Fin (2 * m) => point (k.val : ℝ)) (hcb ▸ hc))⟩

/-- Both signed endpoint subsets are independent of the matching
(BHPW l.597–600; F l.1203–1219). -/
theorem range_oriented_endpoint_at_eq {m : ℕ} (a a' : Matching m) (b : Bool) :
    range (fun i : Fin m => (orientedRealization a).endpoint (i, b)) =
      range (fun i : Fin m => (orientedRealization a').endpoint (i, b)) :=
  (range_oriented_endpoint_at a b).trans (range_oriented_endpoint_at a' b).symm

end MatchingChord
end ExoticS4.Gl2.Blanchet
