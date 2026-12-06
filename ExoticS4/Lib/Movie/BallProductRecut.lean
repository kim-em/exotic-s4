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

open Set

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

end ExoticS4.Movie.BallReadingContext
