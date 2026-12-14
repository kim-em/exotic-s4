module

public import ExoticS4.Lib.Gl2.Blanchet.RadialChord

/-!
# Radially collared realizations of noncrossing matchings

The fixed blue disk webs used in BHPW l.597–620 and F l.1213–1219
admit simultaneous disjoint smooth realizations with exact radial ends.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet

open Set Function Topology
open scoped Manifold ContDiff

namespace EmbeddedBlueTangle

/-- Compact disjoint arc components have a common positive separation,
including their endpoints (BHPW l.597–600). -/
theorem exists_arc_separation {m n : ℕ} (W : EmbeddedBlueTangle m n) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j : Fin m, i ≠ j → ∀ s t : unitInterval,
      c ≤ dist (W.arc i s) (W.arc j t) := by
  let P := {ij : Fin m × Fin m // ij.1 ≠ ij.2}
  let f : P × (unitInterval × unitInterval) → ℝ := fun q =>
    dist (W.arc q.1.val.1 q.2.1) (W.arc q.1.val.2 q.2.2)
  have hf : Continuous f := continuous_prod_of_discrete_left.mpr (fun ij =>
    ((W.arc ij.val.1).isEmbedding.continuous.comp continuous_fst).dist
      ((W.arc ij.val.2).isEmbedding.continuous.comp continuous_snd))
  by_cases hP : Nonempty P
  · have : Nonempty P := hP
    obtain ⟨q, _, hq⟩ := (isCompact_univ : IsCompact (univ : Set (P ×
      (unitInterval × unitInterval)))).exists_isMinOn univ_nonempty hf.continuousOn
    refine ⟨f q, ?_, ?_⟩
    · change 0 < dist (W.arc q.1.val.1 q.2.1) (W.arc q.1.val.2 q.2.2)
      exact dist_pos.mpr (fun he => Set.disjoint_left.mp (W.arc_disjoint q.1.property)
        (mem_range_self q.2.1) ⟨q.2.2, he.symm⟩)
    · intro i j hij s t
      exact (isMinOn_iff.mp hq) ((⟨(i, j), hij⟩ : P), (s, t)) (mem_univ _)
  · exact ⟨1, zero_lt_one, fun i j hij => (hP ⟨⟨(i, j), hij⟩⟩).elim⟩

/-- Unit-speed radial parametrizations give a positive collar of the
entire tangle. Compactness excludes every middle arc portion and circle
component from the collar (BHPW l.597–620; F l.1213–1219). -/
theorem exists_hasRadialEnds_unitSpeed {m n : ℕ} (W : EmbeddedBlueTangle m n)
    {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2)
    (h : ∀ (i : Fin m) (b : Bool) (t : unitInterval), (t : ℝ) ≤ a →
      W.arc i (if b then unitInterval.symm t else t) = radialPoint (W.endpoint (i, b)) t) :
    ∃ ε : ℝ, W.HasRadialEnds ε := by
  obtain ⟨c, hc1, hc⟩ := W.exists_radialCore_bound ha0
  let ε := min a ((1 - c) / 2)
  have hεa : ε ≤ a := min_le_left _ _
  have hεc : c < 1 - ε := by
    linarith [show ε ≤ (1 - c) / 2 from min_le_right _ _]
  have hε1 : ε < 1 := lt_of_le_of_lt (hεa.trans ha) (by norm_num)
  have hend (i : Fin m) (b : Bool) (t : unitInterval) (ht : (t : ℝ) ≤ a)
      (hn : 1 - ε ≤ ‖W.arc i (if b then unitInterval.symm t else t)‖) :
      W.arc i (if b then unitInterval.symm t else t) ∈ range (W.radialParametrization ε) := by
    rw [h i b t ht, W.norm_radialPoint_endpoint i b t.property.2] at hn
    exact ⟨((i, b), ⟨t, t.property.1, by linarith⟩), (h i b t ht).symm⟩
  refine ⟨ε, lt_min ha0 (by linarith), hε1, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hxc : x ∉ W.radialCore a := fun hxc =>
      (hεc.trans_le hx.2.1).not_ge (hc x hxc)
    obtain ⟨z | z, rfl⟩ := hx.1
    · by_cases ht : (z.2 : ℝ) ≤ a
      · exact hend z.1 false z.2 ht hx.2.1
      · have ht1 : (unitInterval.symm z.2 : ℝ) ≤ a := by
          by_contra! hh
          exact hxc (Or.inl (mem_iUnion.mpr ⟨z.1, z.2,
            ⟨(not_le.mp ht).le, by
              simpa only [unitInterval.coe_symm_eq, le_sub_comm] using hh.le⟩, rfl⟩))
        simpa only [Bool.true_eq, ↓reduceIte, unitInterval.symm_symm,
            parametrization, Sum.elim_inl] using
          hend z.1 true (unitInterval.symm z.2) ht1 (by
            simpa only [Bool.true_eq, ↓reduceIte, unitInterval.symm_symm,
            parametrization, Sum.elim_inl] using hx.2.1)
    · exact (hxc (Or.inr (mem_iUnion.mpr ⟨z.1, mem_range_self z.2⟩))).elim
  · rintro _ ⟨⟨⟨i, b⟩, r⟩, rfl⟩
    let t : unitInterval := ⟨r, r.property.1, r.property.2.trans hε1.le⟩
    exact ⟨(show radialPoint (W.endpoint (i, b)) (t : ℝ) ∈ W.carrier from
      (h i b t (r.property.2.trans hεa)) ▸
        W.arc_mem_carrier i (if b then unitInterval.symm t else t)),
      by simp only [radialBand, mem_ofPred_eq, W.norm_radialParametrization hε1];
         constructor <;> linarith [r.property.1, r.property.2]⟩

end EmbeddedBlueTangle
namespace RadialMatching

/-- The radial modification of each matching chord (BHPW l.597–620). -/
def arc {m : ℕ} (a : Matching m) {δ : ℝ} (hδ : 0 < δ) (hδ1 : 4 * δ < 1) (i : Fin m) :
    TauCeti.SmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, DiskPlane) ∞ unitInterval DiskPlane :=
  RadialChord.embedding hδ hδ1
    (MatchingChord.point ((MatchingChord.lower a i).val.val : ℝ))
    (MatchingChord.point ((a.σ (MatchingChord.lower a i)).val : ℝ))
    (RadialChord.determinant_point_pos (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (by exact_mod_cast (MatchingChord.lower a i).property)).ne'

/-- The modified matching arc has the explicit smooth formula
(BHPW l.597–620). -/
@[simp] theorem arc_apply {m : ℕ} (a : Matching m) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : 4 * δ < 1) (i : Fin m) (t : unitInterval) :
    arc a hδ hδ1 i t = RadialChord.curve δ
      (MatchingChord.point ((MatchingChord.lower a i).val.val : ℝ))
      (MatchingChord.point ((a.σ (MatchingChord.lower a i)).val : ℝ)) t :=
  RadialChord.embedding_apply _ _ _ _ _ _

/-- Uniform displacement estimate for every actual matching arc
(BHPW l.597–620). -/
theorem dist_arc_le {m : ℕ} (a : Matching m) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : 4 * δ < 1) (i : Fin m) (t : unitInterval) :
    dist (arc a hδ hδ1 i t) ((MatchingChord.realization a).arc i t) ≤ 4 * δ := by
  simpa only [arc_apply, MatchingChord.realization, MatchingChord.arc_apply,
    MatchingChord.chord, dist_eq_norm] using RadialChord.norm_curve_sub_segment_le hδ
      (MatchingChord.norm_point _) (MatchingChord.norm_point _) t

/-- A modification narrower than the separation bound retains
disjointness of all compact matching arcs (BHPW l.597–620). -/
theorem pairwise_disjoint_arc {m : ℕ} (a : Matching m) {δ c : ℝ}
    (hδ : 0 < δ) (hδ1 : 4 * δ < 1)
    (hc : ∀ i j : Fin m, i ≠ j → ∀ s t : unitInterval,
      c ≤ dist ((MatchingChord.realization a).arc i s) ((MatchingChord.realization a).arc j t))
    (hδc : 8 * δ < c) :
    Pairwise (fun i j => Disjoint (range (arc a hδ hδ1 i)) (range (arc a hδ hδ1 j))) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  have htri := dist_triangle ((MatchingChord.realization a).arc i s)
    (arc a hδ hδ1 i s) ((MatchingChord.realization a).arc j t)
  linarith [hc i j hij s t,
    (dist_comm ((MatchingChord.realization a).arc i s) (arc a hδ hδ1 i s)).trans_le
      (dist_arc_le a hδ hδ1 i s),
    (show dist (arc a hδ hδ1 i s) ((MatchingChord.realization a).arc j t) ≤ 4 * δ from
      ht ▸ dist_arc_le a hδ hδ1 j t)]

/-- A radially modified matching with a specified separation bound,
constructed from genuine smooth compact arcs (BHPW l.597–620). -/
def realizationWithWidth {m : ℕ} (a : Matching m) {δ c : ℝ}
    (hδ : 0 < δ) (hδ1 : 4 * δ < 1)
    (hc : ∀ i j : Fin m, i ≠ j → ∀ s t : unitInterval,
      c ≤ dist ((MatchingChord.realization a).arc i s) ((MatchingChord.realization a).arc j t))
    (hδc : 8 * δ < c) : EmbeddedBlueTangle m 0 where
  arc := arc a hδ hδ1
  circles := TauCeti.SmoothLinkEmbedding.empty
  arc_disjoint := pairwise_disjoint_arc a hδ hδ1 hc hδc
  arc_circle_disjoint := fun _ j => Fin.elim0 j
  arc_interior := fun i t ht0 ht1 => by
    simpa only [arc_apply] using RadialChord.norm_curve_lt hδ
      (MatchingChord.norm_point _) (MatchingChord.norm_point _)
      (MatchingChord.injective_point.ne (MatchingChord.lower_parameter_ne a i)) ht0 ht1
  arc_boundary := fun i => by
    simp only [arc_apply, RadialChord.curve_initial hδ (show 3 * δ ≤ 1 by linarith)
      (show (0 : ℝ) ≤ δ from hδ.le),
      RadialChord.curve_final hδ (show 3 * δ ≤ 1 by linarith)
        (show 1 - δ ≤ (1 : ℝ) by linarith),
      Icc.coe_zero, Icc.coe_one, radialPoint, sub_zero, sub_self, one_smul,
      MatchingChord.norm_point, and_self]
  circle_interior := fun j => Fin.elim0 j

/-- A chosen positive lower bound for the distances between the original
compact matching arcs (BHPW l.597–620). -/
def separation {m : ℕ} (a : Matching m) : ℝ :=
  (MatchingChord.realization a).exists_arc_separation.choose

/-- The chosen separation is strictly positive (BHPW l.597–620). -/
theorem separation_pos {m : ℕ} (a : Matching m) : 0 < separation a :=
  (MatchingChord.realization a).exists_arc_separation.choose_spec.1

/-- The chosen bound applies to every pair of original compact arcs
(BHPW l.597–620). -/
theorem separation_le {m : ℕ} (a : Matching m) (i j : Fin m) (hij : i ≠ j)
    (s t : unitInterval) :
    separation a ≤ dist ((MatchingChord.realization a).arc i s)
      ((MatchingChord.realization a).arc j t) :=
  (MatchingChord.realization a).exists_arc_separation.choose_spec.2 i j hij s t

/-- Width of the smooth endpoint modification, chosen from actual
compact separation rather than assumed (BHPW l.597–620). -/
def width {m : ℕ} (a : Matching m) : ℝ := min (1 / 8) (separation a / 16)

/-- The modification has positive width (BHPW l.597–620). -/
theorem width_pos {m : ℕ} (a : Matching m) : 0 < width a :=
  lt_min (by norm_num) (div_pos (separation_pos a) (by norm_num))

/-- The two endpoint modification intervals are disjoint
(BHPW l.597–620). -/
theorem width_small {m : ℕ} (a : Matching m) : 4 * width a < 1 := by
  linarith [show width a ≤ 1 / 8 from min_le_left _ _]

/-- The modifications are smaller than the distances between distinct
original arcs (BHPW l.597–620). -/
theorem width_separation {m : ℕ} (a : Matching m) : 8 * width a < separation a := by
  linarith [show width a ≤ separation a / 16 from min_le_right _ _, separation_pos a]

/-- Every noncrossing matching has a simultaneous disjoint smooth
realization with radial endpoint parametrizations (BHPW l.597–620;
F l.1213–1219). -/
def realization {m : ℕ} (a : Matching m) : EmbeddedBlueTangle m 0 :=
  realizationWithWidth a (width_pos a) (width_small a) (separation_le a) (width_separation a)

/-- The actual endpoints remain exactly those of the original chords
(BHPW l.597–600). -/
theorem endpoint_realization {m : ℕ} (a : Matching m) (z : Fin m × Bool) :
    (realization a).endpoint z = (MatchingChord.realization a).endpoint z := by
  rcases z with ⟨i, b⟩
  cases b
  all_goals simp only [EmbeddedBlueTangle.endpoint, Bool.false_eq_true,
    ↓reduceIte, realization, realizationWithWidth, arc_apply, Icc.coe_zero, Icc.coe_one,
    RadialChord.curve, RadialChord.coefficient, zero_mul, zero_smul, zero_add, add_zero,
    Real.smoothTransition.one_of_one_le (show 1 ≤ 1 / width a - 1 from
      (le_sub_iff_add_le).mpr ((le_div_iff₀ (width_pos a)).mpr (by linarith [width_small a]))),
    one_mul, one_smul, sub_zero, sub_self, MatchingChord.realization,
    MatchingChord.arc_apply, MatchingChord.chord, MatchingChord.segmentPoint]

/-- The modified arc is radial near its incoming endpoint
(BHPW l.597–620). -/
theorem arc_initial {m : ℕ} (a : Matching m) (i : Fin m) (t : unitInterval)
    (ht : (t : ℝ) ≤ width a) :
    (realization a).arc i t = radialPoint ((realization a).endpoint (i, false)) t := by
  rw [endpoint_realization]
  simpa only [realization, realizationWithWidth, arc_apply,
    MatchingChord.realization, EmbeddedBlueTangle.endpoint, Bool.false_eq_true, ↓reduceIte,
    MatchingChord.arc_apply, MatchingChord.chord, MatchingChord.segmentPoint,
    Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero] using
      RadialChord.curve_initial (width_pos a) (show 3 * width a ≤ 1 by
        linarith [width_small a]) ht
        (MatchingChord.point ((MatchingChord.lower a i).val.val : ℝ))
        (MatchingChord.point ((a.σ (MatchingChord.lower a i)).val : ℝ))

/-- The modified arc is radial near its outgoing endpoint
(BHPW l.597–620). -/
theorem arc_final {m : ℕ} (a : Matching m) (i : Fin m) (t : unitInterval)
    (ht : (t : ℝ) ≤ width a) :
    (realization a).arc i (unitInterval.symm t) =
      radialPoint ((realization a).endpoint (i, true)) t := by
  rw [endpoint_realization]
  simpa only [realization, realizationWithWidth, arc_apply,
    MatchingChord.realization, EmbeddedBlueTangle.endpoint, ↓reduceIte,
    MatchingChord.arc_apply, MatchingChord.chord, MatchingChord.segmentPoint,
    Icc.coe_one, sub_self, one_smul, zero_smul, zero_add,
    unitInterval.coe_symm_eq, sub_sub_cancel] using
      RadialChord.curve_final (width_pos a) (show 3 * width a ≤ 1 by
        linarith [width_small a]) (show 1 - width a ≤ 1 - (t : ℝ) by linarith)
        (MatchingChord.point ((MatchingChord.lower a i).val.val : ℝ))
        (MatchingChord.point ((a.σ (MatchingChord.lower a i)).val : ℝ))

/-- The whole realized matching has a positive exact radial collar,
including exclusion of every other part of every arc (BHPW l.597–620;
F l.1213–1219). -/
theorem exists_hasRadialEnds {m : ℕ} (a : Matching m) :
    ∃ ε : ℝ, (realization a).HasRadialEnds ε := by
  refine (realization a).exists_hasRadialEnds_unitSpeed (width_pos a)
    (show width a ≤ 1 / 2 by linarith [width_small a]) ?_
  exact fun i b t ht => Bool.rec (arc_initial a i t ht) (arc_final a i t ht) b

/-- The product matching filling has the actual radial side rectangles
of #2171 (BHPW l.597–620; F l.1213–1219). -/
theorem exists_hasRadialSide {m : ℕ} (a : Matching m) :
    ∃ ε : ℝ, (realization a).HasRadialSide
      (range (realization a).productParametrization) ε :=
  (exists_hasRadialEnds a).imp (fun _ h => h.productTrace _)

/-- Radial modification retains the entire fixed boundary endpoint set
(BHPW l.597–600). -/
theorem range_endpoint {m : ℕ} (a : Matching m) :
    range (realization a).endpoint =
      range (fun i : Fin (2 * m) => MatchingChord.point (i.val : ℝ)) := by
  simpa only [funext (endpoint_realization a)] using MatchingChord.range_endpoint a

end RadialMatching
end ExoticS4.Gl2.Blanchet
