module

public import ExoticS4.Lib.Movie.BallMovieAtlas
public import ExoticS4.Lib.Movie.FramedCutTemplates

/-!
# Recutting actual Design B product patches

F l.589–601 and 692–700. A shared product patch of a reading context gives
a literal stationary trace in the height-first chart. Cut restrictions
from different representatives in that context therefore paste with the
same full normal map. The finite product templates apply in these coordinates.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.BallProductPatch

open Set Filter
open scoped Topology

/-- Reassemble spatial coordinates and height in the fixed Design B
reading flag (F l.589–598). -/
def slabPoint (p : SlabSpace FlagProjectionSpace) : E4 :=
  WithLp.toLp 2 ![p.2.1, p.2.2.1, p.1, p.2.2.2]

/-- This reassembly uses the height coordinate of the chosen flag
(F l.589–598). -/
@[simp] theorem slabPoint_height (p : SlabSpace FlagProjectionSpace) :
    slabPoint p 2 = p.1 := rfl

/-- This reassembly retains all three spatial coordinates of the chosen
flag, including omitted depth (F l.589–598). -/
@[simp] theorem slabPoint_spatial (p : SlabSpace FlagProjectionSpace) :
    ballSpatialCoordinates (slabPoint p) = p.2 := rfl

/-- The ambient tube in height-first coordinates is the open product
used in the subdivision argument (F l.589–598). -/
@[simp] theorem slabPoint_mem_tube (P : BallProductPatch) (p : SlabSpace FlagProjectionSpace) :
    slabPoint p ∈ P.tube ↔
      p ∈ Ioo P.lower P.upper ×ˢ (P.spatial : Set FlagProjectionSpace) := by
  change (slabPoint p 2 ∈ Ioo P.lower P.upper ∧
    ballSpatialCoordinates (slabPoint p) ∈ P.spatial) ↔ _
  simp only [slabPoint_height, slabPoint_spatial, mem_prod, SetLike.mem_coe]

private theorem continuous_slabPoint : Continuous slabPoint := by
  unfold slabPoint
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)

private theorem slabPoint_height_spatial (z : E4) :
    slabPoint (z 2, ballSpatialCoordinates z) = z := by
  ext i
  fin_cases i <;> rfl

/-- A product patch can be restricted to an arbitrarily small open product
neighbourhood of a retained point, with the same spatial carrier and full
normal map (F l.589–598). -/
theorem exists_subpatch (P : BallProductPatch) {z : E4} (hz : z ∈ P.tube)
    {U : Set E4} (hU : U ∈ 𝓝 z) :
    ∃ Q : BallProductPatch, Q.profile = P.profile ∧ z ∈ Q.tube ∧
      (Q.tube : Set E4) ⊆ U ∩ P.tube := by
  have hn : slabPoint ⁻¹' (U ∩ P.tube) ∈ 𝓝 (z 2, ballSpatialCoordinates z) :=
    continuous_slabPoint.continuousAt.preimage_mem_nhds (by
      rw [slabPoint_height_spatial]
      exact inter_mem hU (P.tube.isOpen.mem_nhds hz))
  obtain ⟨a, ha, b, hb, hab⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨ε, hε, hεa⟩ := Metric.mem_nhds_iff.mp ha
  obtain ⟨V, hVb, hVopen, hzV⟩ := mem_nhds_iff.mp hb
  let Q : BallProductPatch := ⟨z 2 - ε, z 2 + ε, ⟨V, hVopen⟩, P.profile⟩
  refine ⟨Q, rfl, ⟨⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩, hzV⟩, fun y hy => ?_⟩
  have hya : y 2 ∈ a := hεa ((Real.ball_eq_Ioo (z 2) ε).symm ▸ hy.1)
  have hyn := hab (show (y 2, ballSpatialCoordinates y) ∈ a ×ˢ b from ⟨hya, hVb hy.2⟩)
  simpa only [mem_preimage, slabPoint_height_spatial] using hyn

variable {X : ClosedSmooth4}

/-- The actual trace in the part of the ambient chart specified by a Design B
patch. The pulled-back normal equation is defined on the ambient chart,
including at points outside the carrier (F l.589–598). -/
def actualTrace (P : BallProductPatch) (β : E4 → X) (S : SurfaceData X) :
    SurfaceData (SlabSpace FlagProjectionSpace) :=
  ⟨(Ioo P.lower P.upper ×ˢ P.spatial) ∩ (β ∘ slabPoint) ⁻¹' S.carrier,
    S.f ∘ β ∘ slabPoint⟩

/-- Any subband inside the padded product patch has exactly the stationary
spatial carrier and its full ordered germ. The collar is open in the
ambient chart, including at the cuts (F l.589–598 and 692–700). -/
theorem sameGerm_traceOn_actualTrace {P : BallProductPatch} {β : E4 → X} {S : SurfaceData X}
    (h : P.Agrees β S) {levels : Set ℝ} (hle : levels ⊆ Ioo P.lower P.upper) :
    (traceOn (P.actualTrace β S) levels).SameGerm
      (productTrace (P.profile.restrictRegion P.spatial) levels) := by
  let U := Ioo P.lower P.upper ×ˢ (P.spatial : Set FlagProjectionSpace)
  have hopen : IsOpen U := isOpen_Ioo.prod P.spatial.isOpen
  have hnear : ∀ᶠ p in 𝓝ˢ (traceOn (P.actualTrace β S) levels).carrier, p ∈ U :=
    hopen.mem_nhdsSet.mpr fun _ hp => hp.1.1
  refine ⟨?_, hnear.mono (fun p hp => (h (slabPoint p) ((P.slabPoint_mem_tube p).2 hp)).2)⟩
  ext p
  change (p ∈ U ∧ β (slabPoint p) ∈ S.carrier) ∧ p.1 ∈ levels ↔
    p.1 ∈ levels ∧ p.2 ∈ P.profile.carrier ∧ p.2 ∈ P.spatial
  refine ⟨fun ⟨⟨hp, hS⟩, hl⟩ => ⟨hl, ?_, hp.2⟩, fun ⟨hl, hP, hs⟩ => ?_⟩
  · simpa only [slabPoint_spatial] using
      (h (slabPoint p) ((P.slabPoint_mem_tube p).2 hp)).1.mp hS
  · have hp : p ∈ U := ⟨hle hl, hs⟩
    exact ⟨⟨hp, (h (slabPoint p) ((P.slabPoint_mem_tube p).2 hp)).1.mpr
      (by simpa only [slabPoint_spatial] using hP)⟩, hl⟩

/-- The left and right readings on the same padded patch paste into the
whole chart restriction with identical full germs at the cut. Each side
can come from a different filling agreeing with the chosen product
profile (F l.589–598, 692–700). -/
theorem recut_shared {P : BallProductPatch} {β : E4 → X} {S L R : SurfaceData X}
    (hS : P.Agrees β S) (hL : P.Agrees β L) (hR : P.Agrees β R)
    {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hband : Icc a b ⊆ Ioo P.lower P.upper) :
    let whole := traceOn (P.actualTrace β S) (Icc a b)
    let left := traceOn (P.actualTrace β L) (Icc a m)
    let right := traceOn (P.actualTrace β R) (Icc m b)
    SurfaceData.Pastes whole left right ∧ (traceOn left {m}).SameGerm (traceOn right {m}) := by
  let whole := traceOn (P.actualTrace β S) (Icc a b)
  have hminus : Icc a m ⊆ Icc a b := Icc_subset_Icc le_rfl hmb
  have hplus : Icc m b ⊆ Icc a b := Icc_subset_Icc ham le_rfl
  have hwhole := sameGerm_traceOn_actualTrace hS hband
  have hleft := traceOn_sameGerm hwhole (Icc a m)
  have hright := traceOn_sameGerm hwhole (Icc m b)
  rw [traceOn_productTrace_of_subset _ hminus] at hleft
  rw [traceOn_productTrace_of_subset _ hplus] at hright
  exact pastes_of_traceOn ham hmb (fun _ hp => hp.2)
    (hleft.trans (sameGerm_traceOn_actualTrace hL (hminus.trans hband)).symm)
    (hright.trans (sameGerm_traceOn_actualTrace hR (hplus.trans hband)).symm)

/-- For a supplied common decorated diagram, any two finite product
partitions on the actual chart patch retain its full ordered defining
germ and compare by structural cut templates (F l.589–601 and 692–700). -/
theorem compare_stationary_partitions {P : BallProductPatch} {β : E4 → X}
    {S : SurfaceData X} (h : P.Agrees β S) {a b : ℝ} (hband : Icc a b ⊆ Ioo P.lower P.upper)
    {R : Type*} [CommRing R] {pigments : Gl2.Pigments R} {k Label : Type*} {C : Type}
    {T : LocalTemplates pigments k Label} {B : DiagramBoundary C} (D : FramedDiagram pigments k B)
    (p q : FramedMovie.ProductCuts a b) :
    let profile := P.profile.restrictRegion P.spatial
    let actual := traceOn (P.actualTrace β S) (Icc a b)
    actual.SameGerm (p.trace profile) ∧ actual.SameGerm (q.trace profile) ∧
      Relation.EqvGen FramedMovie.CutTemplate (p.movie (T := T) D) (q.movie (T := T) D) :=
  let profile := P.profile.restrictRegion P.spatial
  let hprofile := sameGerm_traceOn_actualTrace h hband
  ⟨(p.trace_eq profile).symm ▸ hprofile, (q.trace_eq profile).symm ▸ hprofile,
    (p.compare_partitions profile D q).2⟩

end ExoticS4.Movie.BallProductPatch

namespace ExoticS4.Movie.BallReadingContext

open Set Filter
open scoped Topology

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax (Filling H X o c)}

/-- At any protected carrier contact of an admitted filling, the same
Design B patch gives actual left and right pieces from any two fillings
with the prescribed product collars. There is room for a cut on each
side of the contact, and both pieces retain the full seam germ
(F l.589–598 and 692–700). -/
theorem exists_protected_cut_pasting (b : BallReadingContext S) {F G K : Filling H X o c}
    (hF : b.HasProductCollars F) (hG : b.HasProductCollars G) (hK : b.HasProductCollars K)
    {z : E4} (hz : z ∈ Metric.closedBall 0 1) (hc : b.chart.val z ∈ closure (b.collars : Set X))
    (hFz : b.chart.val z ∈ F.surface.carrier) :
    ∃ (P : BallProductPatch) (a d : ℝ), P ∈ b.productPatches ∧ z ∈ P.tube ∧
      a < z 2 ∧ z 2 < d ∧
      let whole := traceOn (P.actualTrace b.chart.val F.surface) (Icc a d)
      let left := traceOn (P.actualTrace b.chart.val G.surface) (Icc a (z 2))
      let right := traceOn (P.actualTrace b.chart.val K.surface) (Icc (z 2) d)
      SurfaceData.Pastes whole left right ∧
        (traceOn left {z 2}).SameGerm (traceOn right {z 2}) := by
  obtain ⟨P, hP, hzP⟩ := hF.1 z hz hc hFz
  have hm : z 2 ∈ Ioo P.lower P.upper := hzP.1
  let a := (P.lower + z 2) / 2
  let d := (z 2 + P.upper) / 2
  have ham : a < z 2 := by dsimp [a]; linarith [hm.1]
  have hmd : z 2 < d := by dsimp [d]; linarith [hm.2]
  have hband : Icc a d ⊆ Ioo P.lower P.upper := by
    intro x hx
    exact ⟨lt_of_lt_of_le (by dsimp [a]; linarith [hm.1]) hx.1,
      lt_of_le_of_lt hx.2 (by dsimp [d]; linarith [hm.2])⟩
  exact ⟨P, a, d, hP, hzP, ham, hmd,
    BallProductPatch.recut_shared (hF.2 P hP) (hG.2 P hP) (hK.2 P hP) ham.le hmd.le hband⟩

private theorem mem_carrier_iff_of_protected {β : E4 → X} {C : Set X}
    {F G : Filling H X o c} (h : RelativeBallIsotopic β C F G) {x : X}
    (hx : x ∈ closure C) : x ∈ G.surface.carrier ↔ x ∈ F.surface.carrier := by
  let fixed := (β '' Metric.ball (0 : E4) 1)ᶜ ∪ closure C
  have hfix : x ∈ fixed := Or.inr hx
  have heq : G.surface.carrier ∩ fixed = F.surface.carrier ∩ fixed :=
    h.carrier_inter_protected
  exact ⟨fun hG => (show x ∈ F.surface.carrier ∩ fixed from heq ▸ ⟨hG, hfix⟩).1,
    fun hF => (show x ∈ G.surface.carrier ∩ fixed from heq.symm ▸ ⟨hF, hfix⟩).1⟩

/-- Given one admitted endpoint and an open fixed neighbourhood of the closed
protected region, restrict the product patches so that both endpoints use
the same profiles and the same ordinary representative (F l.587–601).
The retained motion still fixes the original collars and transports the full
defining germ and all dependent labels. -/
theorem exists_common_admission_refining_patches (b : BallReadingContext S)
    {F G : Filling H X o c} {W : Set X} (hW : IsOpen W)
    (hWc : closure (b.collars : Set X) ⊆ W)
    (hFG : RelativeBallIsotopic b.chart.val W F G)
    (hF : b.admissible F) (hG : b.compatible G) :
    ∃ patches : Set BallProductPatch,
      ∃ href : ∀ Q ∈ patches, ∃ P ∈ b.productPatches,
          Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube,
      let B := b.refinePatches patches href
      B.admissible F ∧ B.admissible G ∧
        RelativeBallIsotopic B.chart.val B.collars F G := by
  obtain ⟨hFc, hFp, R, hFR, hRp, hord⟩ := hF
  have hFG' : RelativeBallIsotopic b.chart.val b.collars F G :=
    hFG.of_ball_subset Subset.rfl (subset_closure.trans hWc)
  have hWitness := hFG
  obtain ⟨Φ, e, hm, _, hfix⟩ := hWitness
  obtain ⟨V, hV, hFV, hnormal⟩ := eventually_nhdsSet_iff_exists.mp hm.2.2.2.2
  let patches : Set BallProductPatch := {Q |
    (∃ P ∈ b.productPatches, Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube) ∧
      Q.Agrees b.chart.val F.surface ∧ Q.Agrees b.chart.val G.surface ∧
      Q.Agrees b.chart.val R.surface}
  let B := b.refinePatches patches (fun _ hQ => hQ.1)
  have hCovers {z : E4} (hz : z ∈ Metric.closedBall 0 1)
      (hC : b.chart.val z ∈ closure (b.collars : Set X))
      (hFz : b.chart.val z ∈ F.surface.carrier) : ∃ Q ∈ patches, z ∈ Q.tube := by
    obtain ⟨P, hP, hzP⟩ := hFp.1 z hz hC hFz
    have hβ : ContinuousAt b.chart.val z := by
      obtain ⟨_, _, hBall, _, hloc⟩ := b.chart.property
      exact (hloc z (hBall hz)).1.contMDiffAt.continuousAt
    have hnear : b.chart.val ⁻¹' (V ∩ W) ∈ 𝓝 z :=
      hβ.preimage_mem_nhds ((hV.inter hW).mem_nhds ⟨hFV hFz, hWc hC⟩)
    obtain ⟨Q, hprof, hzQ, hsub⟩ := P.exists_subpatch hzP hnear
    have hSub : (Q.tube : Set E4) ⊆ P.tube := hsub.trans inter_subset_right
    have hQF : Q.Agrees b.chart.val F.surface :=
      fun y hy => hprof.symm ▸ hFp.2 P hP y (hSub hy)
    have hQR : Q.Agrees b.chart.val R.surface :=
      fun y hy => hprof.symm ▸ hRp.2 P hP y (hSub hy)
    have hQG : Q.Agrees b.chart.val G.surface := by
      intro y hy
      have hyVW : b.chart.val y ∈ V ∩ W := (hsub hy).1
      have heq : Φ.final (b.chart.val y) = b.chart.val y :=
        (Φ.final_apply _).trans (hfix 1 _ hyVW.2)
      exact ⟨(mem_carrier_iff_of_protected hFG (subset_closure hyVW.2)).trans (hQF y hy).1,
        (heq ▸ hnormal _ hyVW.1).trans (hQF y hy).2⟩
    exact ⟨Q, ⟨⟨P, hP, hprof, hSub⟩, hQF, hQG, hQR⟩, hzQ⟩
  have hBF : B.HasProductCollars F :=
    ⟨fun _ hz hc hFz => hCovers hz hc hFz, fun _ hQ => hQ.2.1⟩
  have hBG : B.HasProductCollars G :=
    ⟨fun _ hz hc hGz => hCovers hz hc ((mem_carrier_iff_of_protected hFG' hc).mp hGz),
      fun _ hQ => hQ.2.2.1⟩
  have hBR : B.HasProductCollars R :=
    ⟨fun _ hz hc hRz => hCovers hz hc ((mem_carrier_iff_of_protected hFR hc).mp hRz),
      fun _ hQ => hQ.2.2.2⟩
  exact ⟨patches, fun _ hQ => hQ.1, ⟨hFc, hBF, R, hFR, hBR, hord⟩,
    ⟨hG, hBG, R, hFG'.symm.trans hFR, hBR, hord⟩, hFG'⟩

end ExoticS4.Movie.BallReadingContext
