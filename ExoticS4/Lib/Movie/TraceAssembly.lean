module

public import ExoticS4.Lib.Movie.TraceSubdivision
public import ExoticS4.Lib.Movie.CollaredPasting
public import ExoticS4.Lib.Movie.BallMovieAtlas

/-!
# Placement and pasting of framed movie traces

F l.582–598 and 698–713. The reference section, local models, placement
charts and cut heights are data of the reading. A leaf supplies an extension
through its end levels. At an internal cut the two extensions must agree on
an open padding before pasting yields the two original full germs.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Gl2.Tangle
open scoped ContDiff Manifold Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- F l.584–586. A placement in ambient slab coordinates with a supplied
unchanged exterior. The two domains extend across their common side collar. -/
structure TraceExterior (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The chosen height-preserving placement of the inner model. -/
  placement : (SlabSpace V) ≃ₘ⟮slabModel V, slabModel V⟯ (SlabSpace V)
  height_eq : ∀ p, (placement p).1 = p.1
  /-- Open domain of the core in its placed position. -/
  innerDomain : TopologicalSpace.Opens (SlabSpace V)
  /-- Open domain of the unchanged exterior. -/
  outerDomain : TopologicalSpace.Opens (SlabSpace V)
  /-- The exterior carrier and defining map on its open domain. -/
  exterior : SurfaceData (SlabSpace V)

namespace TraceExterior

/-- Put the core into the actual ambient coordinates with its full normal
map, then attach the exterior using the prescribed overlap (F l.584–586). -/
def attach (E : TraceExterior V) (S : SurfaceData (SlabSpace V)) :
    SurfaceData (SlabSpace V) :=
  pasteSurface (S.map E.placement.toHomeomorph.toEquiv) E.exterior E.innerDomain E.outerDomain

/-- F l.584–586. Agreement on the open collar implies that the attached
trace has the chosen exterior's carrier and defining equation there. -/
theorem attach_agrees_exterior (E : TraceExterior V) (S : SurfaceData (SlabSpace V))
    (h : AgreeOn (S.map E.placement.toHomeomorph.toEquiv) E.exterior
      (E.innerDomain ∩ E.outerDomain)) : AgreeOn (E.attach S) E.exterior E.outerDomain :=
  pasteSurface_agree_right h

end TraceExterior

/-- Paste in the two closed halves of the ambient height chart, retaining the
normal map on the padded continuation of the selected half (F l.698–713). -/
def joinTrace (left right : SurfaceData (SlabSpace V)) (m : ℝ) : SurfaceData (SlabSpace V) :=
  pasteSurface left right (Prod.fst ⁻¹' Iic m) (Prod.fst ⁻¹' Ici m)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The extension on the left of the cut supplies the normal map there. -/
theorem joinTrace_f_left (L R : SurfaceData (SlabSpace V)) {m : ℝ} {p : SlabSpace V}
    (hp : p.1 ≤ m) : (joinTrace L R m).f p = L.f p :=
  letI : ∀ j : SlabSpace V, Decidable (j ∈ Prod.fst ⁻¹' Iic m) := Classical.decPred _
  Set.piecewise_eq_of_mem (Prod.fst ⁻¹' Iic m) L.f R.f hp

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The extension strictly above the cut supplies the normal map there. -/
theorem joinTrace_f_right (L R : SurfaceData (SlabSpace V)) {m : ℝ} {p : SlabSpace V}
    (hp : m < p.1) : (joinTrace L R m).f p = R.f p :=
  letI : ∀ j : SlabSpace V, Decidable (j ∈ Prod.fst ⁻¹' Iic m) := Classical.decPred _
  Set.piecewise_eq_of_notMem (Prod.fst ⁻¹' Iic m) L.f R.f hp.not_ge

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- F l.589–598, 698–713. Pasting preserves a common spatial product profile
throughout its padded tube, including all of the off-carrier values. -/
theorem joinTrace_agree {L R S : SurfaceData (SlabSpace V)} {U : Set (SlabSpace V)} (m : ℝ)
    (hL : AgreeOn L S U) (hR : AgreeOn R S U) : AgreeOn (joinTrace L R m) S U :=
  fun p hp => ⟨⟨fun h => h.elim (fun h => (hL p hp).1.mp h.1)
    (fun h => (hR p hp).1.mp h.1),
    fun h => (le_total p.1 m).elim (fun hl => Or.inl ⟨(hL p hp).1.mpr h, hl⟩)
      (fun hr => Or.inr ⟨(hR p hp).1.mpr h, hr⟩)⟩,
    (le_or_gt p.1 m).elim (fun hl => (joinTrace_f_left L R hl).trans (hL p hp).2)
      (fun hr => (joinTrace_f_right L R hr).trans (hR p hp).2)⟩

/-- F l.596–598, 698–713. The physical seam is a common open padding of two
placed continuations, with equality of their full defining equations. -/
structure PaddedMovieSeam (L R : SurfaceData (SlabSpace V)) (m : ℝ) where
  /-- A common open neighbourhood of both carriers at the shared height. -/
  padding : TopologicalSpace.Opens (SlabSpace V)
  covers : (L.carrier ∪ R.carrier) ∩ Prod.fst ⁻¹' ({m} : Set ℝ) ⊆
    (padding : Set (SlabSpace V))
  agrees : AgreeOn L R padding

namespace PaddedMovieSeam

variable {L R : SurfaceData (SlabSpace V)} {a m b : ℝ}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- F l.698–713. The join has the union of the two closed-band carriers. -/
theorem join_carrier (ham : a ≤ m) (hmb : m ≤ b) :
    (traceOn (joinTrace L R m) (Icc a b)).carrier =
      (traceOn L (Icc a m)).carrier ∪ (traceOn R (Icc m b)).carrier :=
  Set.ext fun _ => ⟨fun ⟨hp, ht⟩ => hp.elim (fun h => Or.inl ⟨h.1, ht.1, h.2⟩)
    (fun h => Or.inr ⟨h.1, h.2, ht.2⟩),
    fun hp => hp.elim (fun h => ⟨Or.inl ⟨h.1, h.2.2⟩, h.2.1, h.2.2.trans hmb⟩)
      (fun h => ⟨Or.inr ⟨h.1, h.2.1⟩, ham.trans h.2.1, h.2.2⟩)⟩

omit [NormedSpace ℝ V] in
/-- F l.698–713. Agreement on a physical open seam gives the full germ of
each piece in the joined trace, including at the cut itself. -/
theorem pastes (h : PaddedMovieSeam L R m) (ham : a ≤ m) (hmb : m ≤ b) :
    SurfaceData.Pastes (traceOn (joinTrace L R m) (Icc a b))
      (traceOn L (Icc a m)) (traceOn R (Icc m b)) := by
  refine ⟨join_carrier ham hmb, ?_, ?_⟩
  · exact
      let U := Prod.fst ⁻¹' Iio m ∪ (h.padding : Set (SlabSpace V))
      let hU : IsOpen U := (isOpen_Iio.preimage continuous_fst).union h.padding.isOpen
      let hL : (traceOn L (Icc a m)).carrier ⊆ U := fun _ hp =>
        (lt_or_eq_of_le hp.2.2).elim Or.inl (fun he => Or.inr (h.covers ⟨Or.inl hp.1, he⟩))
      (show ∀ᶠ p in 𝓝ˢ (traceOn L (Icc a m)).carrier, p ∈ U from hU.mem_nhdsSet.mpr hL).mono
        fun p hp => hp.elim
          (fun hl => joinTrace_f_left L R (le_of_lt hl))
          (fun hpad => (joinTrace_agree m (fun _ _ => ⟨Iff.rfl, rfl⟩)
            (fun q hq => ⟨(h.agrees q hq).1.symm, (h.agrees q hq).2.symm⟩) p hpad).2)
  · exact
      let U := Prod.fst ⁻¹' Ioi m ∪ (h.padding : Set (SlabSpace V))
      let hU : IsOpen U := (isOpen_Ioi.preimage continuous_fst).union h.padding.isOpen
      let hR : (traceOn R (Icc m b)).carrier ⊆ U := fun _ hp =>
        (lt_or_eq_of_le hp.2.1).elim Or.inl (fun he => Or.inr (h.covers ⟨Or.inr hp.1, he.symm⟩))
      (show ∀ᶠ p in 𝓝ˢ (traceOn R (Icc m b)).carrier, p ∈ U from hU.mem_nhdsSet.mpr hR).mono
        fun p hp => hp.elim (fun hr => joinTrace_f_right L R hr)
          (fun hpad => (joinTrace_agree m h.agrees (fun _ _ => ⟨Iff.rfl, rfl⟩) p hpad).2)

omit [NormedSpace ℝ V] in
/-- F l.698–713. The two extensions cut the same carrier with the same full
normal germ at their shared physical level. -/
theorem atCut (h : PaddedMovieSeam L R m) :
    (traceOn L {m}).SameGerm (traceOn R {m}) :=
  ⟨Set.ext fun p => ⟨fun hp => ⟨(h.agrees p (h.covers ⟨Or.inl hp.1, hp.2⟩)).1.mp hp.1, hp.2⟩,
    fun hp => ⟨(h.agrees p (h.covers ⟨Or.inr hp.1, hp.2⟩)).1.mpr hp.1, hp.2⟩⟩,
    (show ∀ᶠ p in 𝓝ˢ (traceOn L {m}).carrier, p ∈ h.padding from
      h.padding.isOpen.mem_nhdsSet.mpr (fun _ hp => h.covers ⟨Or.inl hp.1, hp.2⟩)).mono
      fun p hp => (h.agrees p hp).2⟩

end PaddedMovieSeam

/-- F l.589–598, 698–713. One independently placed end of a clip obtained
from a common spatial profile. It is a product through an open height band
and realizes the complete normal equation on its entire placed collar. -/
structure MovieProductEnd (S : SurfaceData (SlabSpace V)) (profile : SurfaceData V) (m : ℝ) where
  /-- Lower height of the open padding. -/
  lower : ℝ
  /-- Upper height of the open padding. -/
  upper : ℝ
  lower_lt : lower < m
  lt_upper : m < upper
  /-- The spatial placement on the reference section and its normal offsets. -/
  spatial : OpenPartialHomeomorph V V
  smooth : ContDiffOn ℝ ∞ spatial spatial.source
  smooth_inv : ContDiffOn ℝ ∞ spatial.symm spatial.target
  realizes : ∀ t ∈ Ioo lower upper, ∀ x ∈ spatial.source,
    ((t, spatial x) ∈ S.carrier ↔ x ∈ profile.carrier) ∧ S.f (t, spatial x) = profile.f x

namespace MovieProductEnd

variable {L R : SurfaceData (SlabSpace V)} {S : SurfaceData V} {m : ℝ}

/-- F l.596–598. The comparison in the independently placed collars is the
transition through the same spatial profile, at the exact original height. -/
def compare (l : MovieProductEnd L S m) (r : MovieProductEnd R S m) :
    OpenPartialHomeomorph (SlabSpace V) (SlabSpace V) :=
  (OpenPartialHomeomorph.ofSet (Ioo (max l.lower r.lower) (min l.upper r.upper)) isOpen_Ioo).prod
    (l.spatial.symm.trans r.spatial)

/-- F l.596–598. The comparison is smooth in both directions on the full
open padding. -/
theorem compare_smooth (l : MovieProductEnd L S m) (r : MovieProductEnd R S m) :
    ContDiffOn ℝ ∞ (l.compare r) (l.compare r).source ∧
      ContDiffOn ℝ ∞ (l.compare r).symm (l.compare r).target :=
  ⟨contDiffOn_fst.prodMk ((r.smooth.comp (l.smooth_inv.mono inter_subset_left)
    inter_subset_right).comp contDiffOn_snd (fun _ hp => hp.2)),
    contDiffOn_fst.prodMk ((l.smooth.comp (r.smooth_inv.mono inter_subset_left)
      inter_subset_right).comp contDiffOn_snd (fun _ hp => hp.2))⟩

/-- F l.596–598. The transition carries the full normal germ and the
carrier on its open source, retaining the exact height. -/
theorem compare_preserves (l : MovieProductEnd L S m) (r : MovieProductEnd R S m)
    {p : SlabSpace V} (hp : p ∈ (l.compare r).source) :
    (l.compare r p).1 = p.1 ∧ (p ∈ L.carrier ↔ l.compare r p ∈ R.carrier) ∧
      L.f p = R.f (l.compare r p) := by
  have hl := l.realizes p.1 ⟨(max_lt_iff.mp hp.1.1).1,
    (lt_min_iff.mp hp.1.2).1⟩ (l.spatial.symm p.2) (l.spatial.map_target hp.2.1)
  exact
    let hr := r.realizes p.1 ⟨(max_lt_iff.mp hp.1.1).2,
      (lt_min_iff.mp hp.1.2).2⟩ (l.spatial.symm p.2) hp.2.2
    let happly : l.compare r p = (p.1, r.spatial (l.spatial.symm p.2)) := rfl
    ⟨rfl, by simpa only [happly, l.spatial.right_inv hp.2.1, Prod.mk.eta] using
      (And.intro (hl.1.trans hr.1.symm) (hl.2.trans hr.2.symm))⟩

/-- F l.596–598, 698–713. Every common reference point at the cut lies in
the open comparison. Its two independent placements are identified. -/
theorem compare_at_cut (l : MovieProductEnd L S m) (r : MovieProductEnd R S m)
    {u : V} (hl : u ∈ l.spatial.source) (hr : u ∈ r.spatial.source) :
    (m, l.spatial u) ∈ (l.compare r).source ∧ l.compare r (m, l.spatial u) = (m, r.spatial u) :=
  ⟨⟨⟨max_lt l.lower_lt r.lower_lt, lt_min l.lt_upper r.lt_upper⟩,
    ⟨l.spatial.map_source hl, show l.spatial.symm (l.spatial u) ∈ r.spatial.source from
      (l.spatial.left_inv hl).symm ▸ hr⟩⟩,
    congrArg (fun v => (m, r.spatial v)) (l.spatial.left_inv hl)⟩

end MovieProductEnd

/-- F l.587–598. View a slab trace in the coordinates of the Design B ball,
using its actual height coordinate and retaining the omitted depth. -/
def traceInBallCoordinates (S : SurfaceData (SlabSpace (ℝ × ℝ × ℝ))) : SurfaceData E4 :=
  let q (z : E4) := (z 2, ballSpatialCoordinates z)
  ⟨q ⁻¹' S.carrier, S.f ∘ q⟩

namespace BallProductPatch

/-- A Design B protected patch read in the corresponding slab coordinates. -/
def AgreesTrace (P : BallProductPatch) (S : SurfaceData (SlabSpace (ℝ × ℝ × ℝ))) : Prop :=
  AgreeOn S (productTrace P.profile univ) (Ioo P.lower P.upper ×ˢ (P.spatial : Set _))

/-- F l.589–598, 698–713. A join retains the complete profile of a shared
Design B product patch, including off-carrier normal values. -/
theorem agrees_join (P : BallProductPatch) {L R : SurfaceData (SlabSpace (ℝ × ℝ × ℝ))} (m : ℝ)
    (hL : P.AgreesTrace L) (hR : P.AgreesTrace R) : P.AgreesTrace (joinTrace L R m) :=
  joinTrace_agree m hL hR

/-- F l.589–598. Transport the preserved profile back to T4b's actual ball
chart once the assembled trace is realized on its protected tube. -/
theorem agrees_of_trace {X : ClosedSmooth4} (P : BallProductPatch) {β : E4 → X}
    {F : SurfaceData X} {S : SurfaceData (SlabSpace (ℝ × ℝ × ℝ))} (hS : P.AgreesTrace S)
    (hF : AgreeOn (traceInBallCoordinates S) ⟨β ⁻¹' F.carrier, F.f ∘ β⟩ P.tube) :
    P.Agrees β F :=
  fun z hz =>
    let hs := hS (z 2, ballSpatialCoordinates z) hz
    let hf := hF z hz
    ⟨hf.1.symm.trans (hs.1.trans ⟨And.right, fun h => ⟨mem_univ _, h⟩⟩),
      hf.2.symm.trans hs.2⟩

end BallProductPatch

namespace MovieTrace

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  {T : LocalTemplates P k Label}

/-- F l.582–598. Independent geometric inputs to the trace interpreter.
Each atom is placed with its own defining map through both end levels.
The selected cut is stored separately from the frozen decorated syntax. -/
structure Templates (T : LocalTemplates P k Label) (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- Spatial section for a stationary identity strip. -/
  still : {C : Type} → {B : DiagramBoundary C} → FramedDiagram P k B → SurfaceData V
  /-- The placed Morse model for the exact decorated endpoints. -/
  morse : {C : Type} → {B : DiagramBoundary C} → {D E : FramedDiagram P k B} →
    (a b : ℝ) → (m : Morse D.diagram E.diagram) → T.morse B D E m → SurfaceData (SlabSpace V)
  /-- The placed planar, Reidemeister or labelled input model assigned to this template. -/
  additional : {C : Type} → {B : DiagramBoundary C} → {D E : FramedDiagram P k B} →
    (a b : ℝ) → (kind : AdditionalKind Label) → AdditionalTemplate T B kind D E →
      SurfaceData (SlabSpace V)
  /-- The exterior placement in ambient coordinates of this reading. -/
  exterior : {C C' : Type} → {B : DiagramBoundary C} → {B' : DiagramBoundary C'} →
    (a b : ℝ) → (H : FramedContext P k B B') → T.exterior H → TraceExterior V
  /-- Chosen shared level of two consecutive clips on this band. -/
  cut : {C : Type} → {B : DiagramBoundary C} → {D E F : FramedDiagram P k B} →
    (a b : ℝ) → FramedMovie T D E → FramedMovie T E F → ℝ

/-- F l.582–598. Evaluate the placed surface on the padded ambient continuation.
The band restriction is taken only after interpreting the geometry, so each
leaf carries its full defining map up to and across the cuts. -/
def Templates.extend (G : Templates T V) {C : Type} {B : DiagramBoundary C}
    {D E : FramedDiagram P k B} (a b : ℝ) : FramedMovie T D E → SurfaceData (SlabSpace V)
  | .identity D => productTrace (G.still D) univ
  | .morse m M => G.morse a b m M
  | .additional kind model => G.additional a b kind model
  | .inContext H exterior m => (G.exterior a b H exterior).attach (G.extend a b m)
  | .then l r =>
      let m := G.cut a b l r
      joinTrace (G.extend a m l) (G.extend m b r) m

/-- F l.582–598. The general `MovieTrace` obtained by geometric assembly in a
chosen chart. Its pasting and placement laws apply when the actual source
extensions pass the physical collar checks. -/
def ofTemplates (G : Templates T V) : MovieTrace T V where
  trace := fun {_ _} a b {_ _} m => traceOn (G.extend a b m) (Icc a b)

/-- F l.589–598. The identity reads the original ordered spatial equation
throughout the height product. -/
theorem ofTemplates_identity (G : Templates T V) {C : Type} {B : DiagramBoundary C}
    (D : FramedDiagram P k B) (a b : ℝ) :
    (ofTemplates G).trace a b (.identity D) = productTrace (G.still D) (Icc a b) :=
  traceOn_productTrace_of_subset _ (subset_univ _)

/-- F l.582–598. The placed trace is cut at the specified heights, with its
defining equation inherited unchanged from the extension. -/
theorem ofTemplates_carrier_in_band (G : Templates T V) {C : Type} {B : DiagramBoundary C}
    {D E : FramedDiagram P k B} (m : FramedMovie T D E) (a b : ℝ) :
    ((ofTemplates G).trace a b m).carrier ⊆ Prod.fst ⁻¹' Icc a b :=
  inter_subset_right

/-- F l.584–586. A placed exterior with matching open side collars retains
its original carrier and ordered normal map on the entire reading band. -/
theorem ofTemplates_exterior (G : Templates T V) {C C' : Type} {B : DiagramBoundary C}
    {B' : DiagramBoundary C'} {D E : FramedDiagram P k B} (m : FramedMovie T D E)
    (H : FramedContext P k B B') (hH : T.exterior H) (a b : ℝ)
    (h : let A := G.exterior a b H hH
      AgreeOn ((G.extend a b m).map A.placement.toHomeomorph.toEquiv) A.exterior
        (A.innerDomain ∩ A.outerDomain)) :
    AgreeOn ((ofTemplates G).trace a b (.inContext H hH m))
      (traceOn (G.exterior a b H hH).exterior (Icc a b)) (G.exterior a b H hH).outerDomain :=
  fun p hp =>
    let ha := (G.exterior a b H hH).attach_agrees_exterior (G.extend a b m) h p hp
    ⟨and_congr ha.1 Iff.rfl, ha.2⟩

/-- F l.596–598, 698–713. The recursive trace provides the actual subdivision
law used by the finite recut reader when its chosen internal cut is padded. -/
theorem ofTemplates_subdivision (G : Templates T V) {C : Type} {B : DiagramBoundary C}
    {D E F : FramedDiagram P k B} (l : FramedMovie T D E) (r : FramedMovie T E F)
    {a m b : ℝ} (hc : G.cut a b l r = m) (ham : a ≤ m) (hmb : m ≤ b)
    (h : PaddedMovieSeam (G.extend a m l) (G.extend m b r) m) :
    (ofTemplates G).Subdivision a m b (.then l r) l r := by
  refine Subdivision.of_pastes ham hmb
    (by simpa only [ofTemplates, Templates.extend, hc] using (h.pastes ham hmb))
    (ofTemplates_carrier_in_band G l a m) (ofTemplates_carrier_in_band G r m b) ?_
  simpa only [ofTemplates, traceOn_traceOn,
    inter_eq_right.mpr (singleton_subset_iff.mpr (show m ∈ Icc a m from ⟨ham, le_rfl⟩)),
    inter_eq_right.mpr (singleton_subset_iff.mpr (show m ∈ Icc m b from ⟨le_rfl, hmb⟩))]
    using h.atCut.1

end MovieTrace

end ExoticS4.Movie
