module

public import ExoticS4.Lib.Movie.FoamSaddleFacet

/-!
# Blue cut pieces and the red region of a collared zip

Cut the constructed saddle along the plane `x=y` and adjoin the bounded
red region in that plane on the upper chronological half. Its intersection
with the blue surface is exactly the binding. The chronological collars
are stationary and the red region misses the entire radial side collar
(BHPW Figure 1, l.458–487, l.597–627, l.1555–1563).

This constructs geometric subsets and their exact incidences. Smooth
binding parametrizations, bicolored end markings, ordered cut-facet disk
identifications and the zip/unzip prefoam comparison remain separate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamZipModel

open ExoticS4.Gl2.Blanchet FoamSaddleModel Set Function Topology
open scoped Manifold ContDiff

/-- The first blue cut piece of the same actual saddle
(BHPW Figure 1, l.458–487). -/
def bluePositive : Set (DiskPlane × ℝ) := {z | z ∈ saddle ∧ z.1 1 ≤ z.1 0}

/-- The second blue cut piece (BHPW Figure 1, l.458–487). -/
def blueNegative : Set (DiskPlane × ℝ) := {z | z ∈ saddle ∧ z.1 0 ≤ z.1 1}

/-- The actual proposed binding curve in the diagonal plane
(BHPW Figure 1, l.458–487). -/
def binding : Set (DiskPlane × ℝ) := {z | z ∈ saddle ∧ z.1 0 = z.1 1}

/-- The whole bounded red region in that plane, including the binding
and its outgoing red edge (BHPW l.458–487, 1555–1563). -/
def red : Set (DiskPlane × ℝ) :=
  {z | z.1 0 = z.1 1 ∧
    z.1 0 * z.1 1 ≤ timeCoefficient z.2 * cutoff (‖z.1‖ ^ 2)} ∩
      DiskPlacement.cylinder webDisk (1 / 2) 1

/-- The two blue pieces cover the entire original saddle
(BHPW Figure 1, l.458–487). -/
theorem blue_union : bluePositive ∪ blueNegative = saddle := by
  ext z
  simp only [bluePositive, blueNegative, mem_union, mem_ofPred_eq]
  grind

/-- The cut blue pieces meet exactly on the specified binding
(BHPW Figure 1, l.458–487). -/
theorem blue_inter : bluePositive ∩ blueNegative = binding := by
  ext z
  simp only [bluePositive, blueNegative, binding, mem_inter_iff, mem_ofPred_eq]
  grind

/-- The entire binding lies in the upper chronological half
(BHPW l.458–487, 1555–1563). -/
theorem binding_height {z : DiskPlane × ℝ} (hz : z ∈ binding) : 1 / 2 ≤ z.2 := by
  by_contra ht
  have h0 : z ∈ patch false false := ⟨hz.1, by dsimp [endSign]; linarith,
    by simp [branchSign, endSign, hz.2]⟩
  have h1 : z ∈ patch false true := ⟨hz.1, by dsimp [endSign]; linarith,
    by simp [branchSign, endSign, hz.2]⟩
  exact ht (middle_of_both_branches h0 h1 ▸ le_rfl)

/-- The whole red region is compact, including its binding and outgoing
boundary (BHPW l.458–487, 597–620). -/
theorem isCompact_red : IsCompact red := by
  exact ((ProperSpace.isCompact_closedBall (0 : DiskPlane) 1).prod isCompact_Icc).inter_left
    ((isClosed_eq (by fun_prop : Continuous (fun z : DiskPlane × ℝ => z.1 0))
      (by fun_prop : Continuous (fun z : DiskPlane × ℝ => z.1 1))).inter
        (isClosed_le (by fun_prop : Continuous (fun z : DiskPlane × ℝ => z.1 0 * z.1 1))
          ((contDiff_timeCoefficient.continuous.comp continuous_snd).mul
            (contDiff_cutoff.continuous.comp ((continuous_norm.comp continuous_fst).pow 2)))))

/-- The red region meets the entire blue surface exactly along the
specified binding, with no additional intersection (BHPW l.458–487). -/
theorem red_inter_saddle : red ∩ saddle = binding := by
  apply Set.Subset.antisymm
  · exact fun _ hz => ⟨hz.2, hz.1.1.1⟩
  · exact fun _ hz => ⟨⟨⟨hz.2, (sub_eq_zero.mp hz.1.1).le⟩,
      hz.1.2.1, binding_height hz, hz.1.2.2.2⟩, hz.1⟩

/-- Every red point stays strictly within the inner radial disk
(BHPW l.597–620). -/
theorem red_radius {z : DiskPlane × ℝ} (hz : z ∈ red) : ‖z.1‖ ^ 2 < 1 / 2 := by
  by_contra hn
  have he := hz.1.2
  rw [cutoff_outer (le_of_not_gt hn), mul_zero, hz.1.1] at he
  have hr := norm_sq_coordinates z.1
  rw [hz.1.1] at hr
  nlinarith

/-- The entire red region misses the prescribed radial side annulus
(BHPW l.597–620). -/
theorem red_inter_radialBand : red ∩ (radialBand (1 / 8) ×ˢ univ) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨hz, hp, _⟩
  have hr := red_radius hz
  change 1 - 1 / 8 ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 1 at hp
  nlinarith [hp.1, norm_nonneg z.1]

/-- The fixed outgoing red edge as an actual planar subset
(BHPW l.597–620, 1555–1563). -/
def redEnd : Set DiskPlane :=
  {p | p ∈ webDisk ∧ p 0 = p 1 ∧ p 0 * p 1 ≤ (1 / 2) * cutoff (‖p‖ ^ 2)}

/-- Every incoming section before the binding birth has no red point
(BHPW l.597–620). -/
theorem sectionAt_red_empty {t : ℝ} (ht : t < 1 / 2) :
    DiskPlacement.sectionAt red t = ∅ := by
  exact Set.eq_empty_iff_forall_notMem.mpr (fun _ hz => (not_le_of_gt ht) hz.2.2.1)

/-- The whole outgoing red edge is stationary on the chronological
product collar (BHPW l.597–620). -/
theorem sectionAt_red_upper {t : ℝ} (ht : t ∈ Icc (3 / 4 : ℝ) 1) :
    DiskPlacement.sectionAt red t = redEnd := by
  ext p
  simp only [DiskPlacement.sectionAt, red, redEnd, DiskPlacement.cylinder,
    mem_inter_iff, mem_ofPred_eq, mem_prod, timeCoefficient_upper ht.1,
    show t ∈ Icc (1 / 2 : ℝ) 1 from ⟨by linarith [ht.1], ht.2⟩, and_true]
  grind

/-- The red region has fixed empty incoming and complete outgoing
product ends, with the same collar width as the blue saddle
(BHPW l.597–620). -/
theorem hasProductEnds_red : DiskPlacement.HasProductEnds red ∅ redEnd (1 / 4) := by
  exact ⟨by norm_num, fun _ ht => sectionAt_red_empty (by linarith [ht.2]),
    fun _ ht => sectionAt_red_upper ⟨by linarith [ht.1], ht.2⟩⟩

/-- The outgoing red edge is exactly the diagonal interval bounded by
the two saddle-arc midpoints (BHPW l.597–620, 1555–1563). -/
theorem redEnd_iff (p : DiskPlane) :
    p ∈ redEnd ↔ p 0 = p 1 ∧ ‖p‖ ^ 2 ≤ arcRadiusSq 0 := by
  have hr : radiusChange (arcRadiusSq 0) = 0 := by
    simpa only [radiusChange, zero_pow (by decide : 2 ≠ 0)] using arcRadiusSq_equation 0
  constructor
  · intro hp
    refine ⟨hp.2.1, strictMono_radiusChange.le_iff_le.mp ?_⟩
    rw [hr]
    have hn := norm_sq_coordinates p
    rw [hp.2.1] at hn
    dsimp [radiusChange]
    have hi := hp.2.2
    rw [hp.2.1] at hi
    nlinarith
  · rintro ⟨hp, hn⟩
    have hi : radiusChange (‖p‖ ^ 2) ≤ 0 := hr ▸ strictMono_radiusChange.monotone hn
    refine ⟨?_, hp, ?_⟩
    · simpa only [webDisk, Metric.mem_closedBall, dist_zero_right] using
        (show ‖p‖ ≤ 1 by nlinarith [arcRadiusSq_le_one (u := 0) (by norm_num), norm_nonneg p])
    · have hs := norm_sq_coordinates p
      rw [hp] at hs ⊢
      dsimp [radiusChange] at hi
      nlinarith

/-- A smooth parametrized red edge between the two upper saddle-arc
midpoints (BHPW l.597–620, 1555–1563). -/
def redEdge : TauCeti.SmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, DiskPlane) ∞ unitInterval DiskPlane :=
  MatchingChord.segmentEmbedding (-endArc true false 0) (endArc true false 0) (by
    intro h
    have hx := congrArg (fun p : DiskPlane => p 0) h
    simp [endArc, branchSign, endSign] at hx
    linarith [arcSum_pos 0])

/-- The edge has its prescribed affine parametrization in the actual
plane (BHPW l.597–620). -/
theorem redEdge_apply (s : unitInterval) :
    redEdge s = (2 * (s : ℝ) - 1) • endArc true false 0 := by
  rw [redEdge, MatchingChord.segmentEmbedding_apply]
  ext i
  fin_cases i <;> simp [MatchingChord.segmentPoint, endArc, branchSign, endSign] <;> ring

/-- The red-edge radius retains the solved upper saddle radius
(BHPW l.597–620). -/
theorem norm_sq_redEdge (s : unitInterval) :
    ‖redEdge s‖ ^ 2 = (2 * (s : ℝ) - 1) ^ 2 * arcRadiusSq 0 := by
  simp only [redEdge_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_endArc]

/-- Every point of the parametrized edge lies in the actual outgoing
red section (BHPW l.597–620). -/
theorem redEdge_mem (s : unitInterval) : redEdge s ∈ redEnd := by
  rw [redEnd_iff]
  constructor
  · simp only [redEdge_apply, endArc, branchSign, endSign, Bool.false_eq_true,
      ↓reduceIte, one_mul, add_zero, sub_zero, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · rw [norm_sq_redEdge]
    exact mul_le_of_le_one_left (arcRadiusSq_pos 0).le (by nlinarith [s.property.1, s.property.2])

/-- The smooth red marking covers the entire outgoing red edge
(BHPW l.597–620, 1555–1563). -/
theorem range_redEdge : range redEdge = redEnd := by
  refine Set.Subset.antisymm (by rintro _ ⟨s, rfl⟩; exact redEdge_mem s) ?_
  intro p hp
  have hc := (redEnd_iff p).mp hp
  have hb : -(arcSum 0 / 2) ≤ p 0 ∧ p 0 ≤ arcSum 0 / 2 := by
    have hn := norm_sq_coordinates p
    rw [← hc.1] at hn
    constructor <;> nlinarith [arcSum_sq 0, arcSum_pos 0, hc.2]
  have hd : -(1 / 2 : ℝ) ≤ p 0 / arcSum 0 ∧ p 0 / arcSum 0 ≤ 1 / 2 :=
    ⟨(le_div_iff₀ (arcSum_pos 0)).mpr (by linarith [hb.1]),
      (div_le_iff₀ (arcSum_pos 0)).mpr (by linarith [hb.2])⟩
  let s : unitInterval := ⟨p 0 / arcSum 0 + 1 / 2, by constructor <;> linarith [hd.1, hd.2]⟩
  refine ⟨s, ?_⟩
  rw [redEdge_apply]
  ext i
  fin_cases i <;> simp [s, endArc, branchSign, endSign, ← hc.1]
  all_goals field_simp [(arcSum_pos 0).ne']
  all_goals ring

/-- The red endpoints are the two specified midpoint vertices of the
upper blue arcs (BHPW l.597–620, 1555–1563). -/
theorem redEdge_endpoints :
    redEdge 0 = endArc true true 0 ∧ redEdge 1 = endArc true false 0 := by
  constructor <;> rw [redEdge_apply] <;> ext i <;> fin_cases i <;>
    simp [endArc, branchSign, endSign] <;> ring

/-- The entire candidate zip carrier, retaining its red region
(BHPW l.458–487, 1555–1563). -/
def carrier : Set (DiskPlane × ℝ) := saddle ∪ red

/-- The three cut pieces recover exactly that entire carrier
(BHPW Figure 1, l.458–487). -/
theorem blue_red_union : bluePositive ∪ blueNegative ∪ red = carrier := by
  rw [blue_union]
  rfl

/-- The entire candidate carrier is compact (BHPW l.597–620). -/
theorem isCompact_carrier : IsCompact carrier := isCompact_saddle.union isCompact_red

/-- No red point or blue point leaves the specified thickened disk
(BHPW l.597–620). -/
theorem carrier_subset : carrier ⊆ DiskPlacement.cylinder webDisk 0 1 := by
  rintro z (hz | hz)
  · exact saddle_subset hz
  · exact ⟨hz.2.1, (by linarith [hz.2.2.1]), hz.2.2.2⟩

/-- Disjoint planar input disks give disjoint entire candidate zip
carriers, including the red regions (BHPW l.597–620). -/
theorem disjoint_placedCarriers {p q : DiskPlacement}
    (h : Disjoint (p '' webDisk) (q '' webDisk)) :
    Disjoint (p.place carrier) (q.place carrier) :=
  DiskPlacement.disjoint_placed h (fun _ hz => (carrier_subset hz).1)
    (fun _ hz => (carrier_subset hz).1)

/-- The unzip red region is the actual chronological reflection
(BHPW (2.20), l.621–627, l.1578–1581). -/
def unzipRed : Set (DiskPlane × ℝ) := DiskPlacement.reflect '' red

/-- The unzip carrier is the reflection of the same whole candidate
zip (BHPW (2.20), l.621–627, l.1578–1581). -/
def unzipCarrier : Set (DiskPlane × ℝ) := DiskPlacement.reflect '' carrier

/-- Reflection exchanges the whole red product ends
(BHPW (2.20), l.621–627). -/
theorem hasProductEnds_unzipRed :
    DiskPlacement.HasProductEnds unzipRed redEnd ∅ (1 / 4) := hasProductEnds_red.reflect

/-- Planar placement retains the whole fixed red collar
(BHPW l.597–620). -/
theorem hasProductEnds_placedRed (p : DiskPlacement) :
    DiskPlacement.HasProductEnds (p.place red) ∅ (p '' redEnd) (1 / 4) := by
  simpa only [image_empty] using hasProductEnds_red.place p

/-- Sections retain both the blue saddle and the entire red region
(BHPW l.597–620). -/
theorem sectionAt_carrier (t : ℝ) :
    DiskPlacement.sectionAt carrier t =
      DiskPlacement.sectionAt saddle t ∪ DiskPlacement.sectionAt red t := rfl

/-- The entire candidate zip has the marked incoming blue web and the
whole outgoing blue web and red edge as exact product ends
(BHPW l.597–620, 1555–1563). -/
theorem hasProductEnds_carrier :
    DiskPlacement.HasProductEnds carrier (endTangle false).carrier
      ((endTangle true).carrier ∪ range redEdge) (1 / 4) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro t ht
    rw [sectionAt_carrier, sectionAt_lower ht, sectionAt_red_empty (by linarith [ht.2]),
      union_empty, endTangle_carrier]
  · intro t ht
    have ht' : t ∈ Icc (3 / 4 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    rw [sectionAt_carrier, sectionAt_upper ht', sectionAt_red_upper ht',
      endTangle_carrier, range_redEdge]

/-- Every smaller side collar also misses the complete red region
(BHPW l.597–620). -/
theorem red_inter_smaller_radialBand {ε : ℝ} (hε : ε ≤ 1 / 8) :
    red ∩ (radialBand ε ×ˢ univ) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨hz, hp, _⟩
  have hr := red_radius hz
  change 1 - ε ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 1 at hp
  nlinarith [hp.1, norm_nonneg z.1]

/-- Adding the red region leaves the entire radial side collar equal
to the already marked blue saddle collar (BHPW l.597–620). -/
theorem carrier_inter_radialBand {ε : ℝ} (hε : ε ≤ 1 / 8) :
    carrier ∩ (radialBand ε ×ˢ univ) = saddle ∩ (radialBand ε ×ˢ univ) := by
  rw [carrier, union_inter_distrib_right, red_inter_smaller_radialBand hε, union_empty]

/-- Both blue end markings give a common positive radial side collar
for the whole candidate zip, including its red region
(BHPW l.597–620). -/
theorem exists_hasRadialSide_carrier :
    ∃ ε : ℝ, (endTangle false).HasRadialSide carrier ε ∧
      (endTangle true).HasRadialSide carrier ε := by
  obtain ⟨ε, h0, h1⟩ := exists_hasRadialSide_saddle
  let r := min ε (1 / 8 : ℝ)
  have hr : 0 < r := lt_min h0.1 (by norm_num)
  have h0' := h0.mono (endTangle false) hr (min_le_left _ _)
  have h1' := h1.mono (endTangle true) hr (min_le_left _ _)
  exact ⟨r, ⟨h0'.1, h0'.2.1,
    (carrier_inter_radialBand (min_le_right _ _)).trans h0'.2.2⟩,
      ⟨h1'.1, h1'.2.1, (carrier_inter_radialBand (min_le_right _ _)).trans h1'.2.2⟩⟩

/-- The entire reflected carrier has the exchanged fixed chronological
ends (BHPW (2.20), l.621–627, l.1578–1581). -/
theorem hasProductEnds_unzipCarrier :
    DiskPlacement.HasProductEnds unzipCarrier ((endTangle true).carrier ∪ range redEdge)
      (endTangle false).carrier (1 / 4) := hasProductEnds_carrier.reflect

end ExoticS4.Movie.FoamZipModel
