module

public import ExoticS4.Lib.Movie.MovingTraceRecut

/-!
# Recutting the ends of a decorated event clip

F l.582–601 and 692–700. If the new cut lies in a calibrated regular tail,
only that tail needs a new elementary cut rule. The retained event may
be a whole decorated movie. The old and new joins must have physical
subdivision certificates, which determine the full germs on both pieces.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Set Gl2.Tangle
open scoped Topology

variable {V : Type} [NormedAddCommGroup V]

/-- Two pastes that have the same full germs on the two underlying
pieces agree on the complete pasted carrier (F l.698–713). -/
private theorem sameGerm_of_commonPieces {S S' L L' R R' : SurfaceData (SlabSpace V)}
    (h : SurfaceData.Pastes S L R) (h' : SurfaceData.Pastes S' L' R')
    (hl : L.SameGerm L') (hr : R.SameGerm R') :
    S.SameGerm S' :=
  ⟨h.carrier.trans ((congrArg₂ (· ∪ ·) hl.1 hr.1).trans h'.carrier.symm), by
    simpa only [Filter.EventuallyEq, h.carrier, nhdsSet_union, eventually_sup] using
      And.intro (h.left_defining.trans (hl.2.trans (hl.1.symm ▸ h'.left_defining.symm)))
        (h.right_defining.trans (hr.2.trans (hr.1.symm ▸ h'.right_defining.symm)))⟩

/-- Nested restrictions along a smaller band inherit the chosen reading of
that band, including its full germ at the two new ends (F l.692–700). -/
private theorem nested_cut {S T U : SurfaceData (SlabSpace V)} {K J : Set ℝ}
    (hJK : J ⊆ K) (h : (traceOn S K).SameGerm T) (h' : (traceOn T J).SameGerm U) :
    (traceOn S J).SameGerm U :=
  (show (traceOn S J).SameGerm (traceOn T J) by
    simpa only [traceOn_traceOn, inter_eq_right.mpr hJK] using traceOn_sameGerm h J).trans h'

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  {T : LocalTemplates P k Label} {C₀ : Type} {B : DiagramBoundary C₀}
  {G : MovieTrace T V} {a m c b : ℝ} {D E F H : FramedDiagram P k B}

namespace MovieTrace.Subdivision

/-- A cut below a retained event restricts the original trace. The upper
piece is determined by its two calibrated subclips, including at their
old shared cut (F l.582–601 and 692–700). -/
theorem cut_before {whole : FramedMovie T D H} {lower : FramedMovie T D F}
    {upper : FramedMovie T F H} {prefixClip : FramedMovie T D E}
    {middle : FramedMovie T E F} {suffixClip : FramedMovie T E H}
    (old : G.Subdivision a c b whole lower upper)
    (lower_cut : G.Subdivision a m c lower prefixClip middle)
    (suffix_seam : G.Subdivision m c b suffixClip middle upper) :
    G.Subdivision a m b whole prefixClip suffixClip :=
  ⟨lower_cut.left_order, lower_cut.right_order.trans old.right_order, old.whole_band,
    nested_cut (Icc_subset_Icc le_rfl lower_cut.right_order) old.left_germ lower_cut.left_germ,
    sameGerm_of_commonPieces (pastes_traceOn _ lower_cut.right_order old.right_order)
      suffix_seam.pastes.1
      (nested_cut (Icc_subset_Icc lower_cut.left_order le_rfl) old.left_germ lower_cut.right_germ)
      old.right_germ⟩

/-- A cut above a retained event restricts the original trace. The lower
piece keeps the full normal germ of the retained event and its added
regular tail (F l.582–601 and 692–700). -/
theorem cut_after {whole : FramedMovie T D H} {lower : FramedMovie T D E}
    {upper : FramedMovie T E H} {middle : FramedMovie T E F}
    {suffixClip : FramedMovie T F H} {prefixClip : FramedMovie T D F}
    (old : G.Subdivision a c b whole lower upper)
    (upper_cut : G.Subdivision c m b upper middle suffixClip)
    (prefix_seam : G.Subdivision a c m prefixClip lower middle) :
    G.Subdivision a m b whole prefixClip suffixClip :=
  ⟨old.left_order.trans upper_cut.left_order, upper_cut.right_order, old.whole_band,
    sameGerm_of_commonPieces (pastes_traceOn _ old.left_order upper_cut.left_order)
      prefix_seam.pastes.1 old.left_germ
      (nested_cut (Icc_subset_Icc le_rfl upper_cut.right_order) old.right_germ upper_cut.left_germ),
    nested_cut (Icc_subset_Icc upper_cut.left_order le_rfl) old.right_germ upper_cut.right_germ⟩

end MovieTrace.Subdivision

namespace FramedMovie

variable
  {step : ∀ {D F : FramedDiagram P k B}, FramedMovie T D F → FramedMovie T D F → Prop}

/-- F l.582–601 and 692–700. Cut a calibrated lower tail, then change
parentheses. This derives the decorated new cut and its geometric
subdivision from the tail rule and the physical joins. -/
theorem compare_cut_before {lower : FramedMovie T D F} {upper : FramedMovie T F H}
    {prefixClip : FramedMovie T D E} {middle : FramedMovie T E F}
    (old : G.Subdivision a c b (.then lower upper) lower upper)
    (lower_cut : G.Subdivision a m c lower prefixClip middle)
    (suffix_seam : G.Subdivision m c b (.then middle upper) middle upper)
    (tail_step : step lower (.then prefixClip middle))
    (place_tail : step lower (.then prefixClip middle) →
      step (.then lower upper) (.then (.then prefixClip middle) upper))
    (structural : ∀ {u v : FramedMovie T D H}, CutTemplate u v → step u v) :
    G.Subdivision a m b (.then lower upper) prefixClip (.then middle upper) ∧
      Relation.EqvGen step (.then lower upper) (.then prefixClip (.then middle upper)) :=
  ⟨old.cut_before lower_cut suffix_seam, .trans _ _ _
    (.rel _ _ (place_tail tail_step))
    (.rel _ _ (structural (.reassociate prefixClip middle upper)))⟩

/-- F l.582–601 and 692–700. The upper-tail calculation uses the same
structural change in reverse. Every movie has the original decorated
outer endpoints and every cut uses its actual full germ. -/
theorem compare_cut_after {lower : FramedMovie T D E} {upper : FramedMovie T E H}
    {middle : FramedMovie T E F} {suffixClip : FramedMovie T F H}
    (old : G.Subdivision a c b (.then lower upper) lower upper)
    (upper_cut : G.Subdivision c m b upper middle suffixClip)
    (prefix_seam : G.Subdivision a c m (.then lower middle) lower middle)
    (tail_step : step upper (.then middle suffixClip))
    (place_tail : step upper (.then middle suffixClip) →
      step (.then lower upper) (.then lower (.then middle suffixClip)))
    (structural : ∀ {u v : FramedMovie T D H}, CutTemplate u v → step u v) :
    G.Subdivision a m b (.then lower upper) (.then lower middle) suffixClip ∧
      Relation.EqvGen step (.then lower upper) (.then (.then lower middle) suffixClip) :=
  ⟨old.cut_after upper_cut prefix_seam, .trans _ _ _
    (.rel _ _ (place_tail tail_step))
    (.symm _ _ (.rel _ _ (structural (.reassociate lower middle suffixClip))))⟩

/-- F l.582–601. Refine the two regular tails independently by any finite
choices of cuts, preserving the same decorated event between them. The
only new leaf steps are the admitted binary subdivisions of planar clips. -/
theorem compare_event_tail_cuts [NormedSpace ℝ V]
    {i j : ℝ} {K L : Set V} {motionₗ : SpatialTransport V i K}
    {motionᵣ : SpatialTransport V j L} {profileₗ profileᵣ : SurfaceData V}
    (lower : PlacedPlanarTrack G B motionₗ profileₗ)
    (upper : PlacedPlanarTrack G B motionᵣ profileᵣ)
    {d : ℝ} (event : FramedMovie T (lower.diagram c) (upper.diagram d))
    (leftCuts : ProductCuts a c) (rightCuts : ProductCuts d b)
    (split : ∀ {l m r : ℝ} {D E F : FramedDiagram P k B}
      (u : AdditionalTemplate T B .planarIsotopy D F)
      (v : AdditionalTemplate T B .planarIsotopy D E)
      (w : AdditionalTemplate T B .planarIsotopy E F),
      G.Subdivision l m r (.additional .planarIsotopy u)
        (.additional .planarIsotopy v) (.additional .planarIsotopy w) →
      step (.additional .planarIsotopy u)
        (.then (.additional .planarIsotopy v) (.additional .planarIsotopy w)))
    (thenLeft : ∀ {D E F} {u v : FramedMovie T D E} (w : FramedMovie T E F),
      step u v → step (.then u w) (.then v w))
    (thenRight : ∀ {D E F} (u : FramedMovie T D E) {v w : FramedMovie T E F},
      step v w → step (.then u v) (.then u w)) :
    Relation.EqvGen step
      (.then (lower.read leftCuts.ordered) (.then event (upper.read rightCuts.ordered)))
      (.then (lower.readCuts leftCuts) (.then event (upper.readCuts rightCuts))) :=
  let tail := event.then (upper.read rightCuts.ordered)
  let lowerChain := lower.compare_cuts
    (fun hl hr => split _ _ _ (lower.subdivision hl hr)) thenLeft thenRight leftCuts
  let upperChain := upper.compare_cuts
    (fun hl hr => split _ _ _ (upper.subdivision hl hr)) thenLeft thenRight rightCuts
  .trans _ _ _
    (Quot.eqvGen_exact (congrArg
      (Quot.map (ra := step) (rb := step) (fun u => u.then tail) (fun _ _ h => thenLeft tail h))
      (Quot.eqvGen_sound lowerChain)))
    (Quot.eqvGen_exact (congrArg
      (Quot.map (ra := step) (rb := step) (fun u => (lower.readCuts leftCuts).then (event.then u))
        (fun _ _ h => thenRight _ (thenRight event h)))
      (Quot.eqvGen_sound upperChain)))

end FramedMovie
end ExoticS4.Movie
