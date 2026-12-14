module

public import ExoticS4.Lib.Movie.SmoothExteriorRecutDescent
public import ExoticS4.Lib.Movie.MovingTraceRecut
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Recuts of a framed band translated in fixed pole coordinates

The ambient motion translates a neighbourhood of the spatial link, with product
collars at the two ends. Each vertex square and its adjacent exterior strands
are translated by the same planar displacement. See F l.596–605, 692–700, 1272–1283.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FramedMovie.ProductCuts

/-- The marked heights at the joins of the finite subdivision (F l.692–700). -/
def cutHeights : {l r : ℝ} → ProductCuts l r → Finset ℝ
  | _, _, .single _ => ∅
  | _, _, .split (m := m) left right => insert m (cutHeights left ∪ cutHeights right)

/-- Each marked height belongs to the whole interval (F l.692–700). -/
theorem cutHeights_subset {l r : ℝ} (cuts : ProductCuts l r) :
    (cuts.cutHeights : Set ℝ) ⊆ Set.Icc l r := by
  induction cuts with
  | single => simp [cutHeights]
  | split left right ihl ihr =>
    intro t ht
    simp only [cutHeights, Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at ht
    rcases ht with rfl | hl | hr
    · exact ⟨left.ordered, right.ordered⟩
    · exact Set.Icc_subset_Icc le_rfl right.ordered (ihl hl)
    · exact Set.Icc_subset_Icc left.ordered le_rfl (ihr hr)

/-- Insert a height into its subinterval without removing any existing cuts
(F l.692–700). -/
def insertHeight (t : ℝ) :
    {l r : ℝ} → ProductCuts l r → l ≤ t → t ≤ r → ProductCuts l r
  | _, _, .single _, hl, hr => .split (.single hl) (.single hr)
  | _, _, .split (m := m) left right, hl, hr =>
      if h : t ≤ m then .split (insertHeight t left hl h) right
      else .split left (insertHeight t right (le_of_not_ge h) hr)

/-- The new height is added to the old set of cuts (F l.692–700). -/
@[simp] theorem cutHeights_insertHeight (t : ℝ) {l r : ℝ} (cuts : ProductCuts l r)
    (hl : l ≤ t) (hr : t ≤ r) :
    (insertHeight t cuts hl hr).cutHeights = insert t cuts.cutHeights := by
  induction cuts with
  | single => simp [insertHeight, cutHeights]
  | split left right ihl ihr =>
    ext u
    simp only [insertHeight]
    split
    · simp only [cutHeights, Finset.mem_union, Finset.mem_insert, ihl]
      tauto
    · simp only [cutHeights, Finset.mem_union, Finset.mem_insert, ihr]
      tauto

private theorem exists_add_cutHeights {l r : ℝ} (cuts : ProductCuts l r) (heights : Finset ℝ)
    (h : (heights : Set ℝ) ⊆ Set.Icc l r) :
    ∃ refinement : ProductCuts l r, refinement.cutHeights = cuts.cutHeights ∪ heights := by
  induction heights using Finset.induction_on with
  | empty => exact ⟨cuts, (Finset.union_empty _).symm⟩
  | insert t heights ht ih =>
    obtain ⟨refinement, he⟩ := ih (fun _ hw => h (Finset.mem_insert_of_mem hw))
    have ht' := h (Finset.mem_insert_self t heights)
    exact ⟨insertHeight t refinement ht'.1 ht'.2, by
      rw [cutHeights_insertHeight, he, Finset.union_insert]⟩

/-- Two finite subdivisions have a common subdivision at the union of their
marked heights (F l.596–605, 692–700). -/
theorem exists_commonRefinement {l r : ℝ} (left right : ProductCuts l r) :
    ∃ refinement : ProductCuts l r,
      refinement.cutHeights = left.cutHeights ∪ right.cutHeights :=
  exists_add_cutHeights left right.cutHeights right.cutHeights_subset

end ExoticS4.Movie.FramedMovie.ProductCuts

namespace ExoticS4.Movie.SmoothSphericalCrossings

open CategoryTheory Set Filter Gl2.Tangle TauCeti
open scoped ContDiff Manifold Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace BandTranslation

variable (v : E3)

/-- A smooth time cutoff with collars at heights zero and one (F l.587–598). -/
def bump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- Translate by the given vector during the middle of the band
(F l.587–598). -/
def displacement (t : ℝ) : E3 := bump t • v

/-- The time cutoff vanishes on both end collars (F l.587–598). -/
theorem bump_zero {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : bump t = 0 := by
  apply bump.zero_of_le_dist
  rw [Real.dist_eq]
  change (1 / 4 : ℝ) ≤ |t - 1 / 2|
  rcases h with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith

private theorem displacement_zero {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) :
    displacement v t = 0 := by simp only [displacement, bump_zero h, zero_smul]

/-- The transported defining map is obtained by translating the original full
normal equation, including its values off the link (F l.596–598, 1276–1279). -/
def trace (L : FramedLink) (p : LinkPole L) : SurfaceData (SlabSpace E3) :=
  ⟨{z | z.2 - displacement v z.1 ∈ range (point L p)},
    fun z => normalEquation L p (z.2 - displacement v z.1)⟩

/-- Each physical sheet projects to the translate of its original labelled point, at every
height of the movie (F l.582–586, 1272–1283). -/
theorem projectedPoint_add (L : FramedLink) (p : LinkPole L) (t : ℝ) (x : Parameter L) :
    plane (point L p x + displacement v t) =
      projectedPoint L p x + plane (displacement v t) :=
  map_add plane _ _

/-- The projected coincidence relation on the original labelled sheets is
unchanged at each height (F l.582–586, 1272–1283). -/
theorem projectedPoint_eq_add (L : FramedLink) (p : LinkPole L) (t : ℝ) (x y : Parameter L) :
    plane (point L p x + displacement v t) = plane (point L p y + displacement v t) ↔
      projectedPoint L p x = projectedPoint L p y := by
  simp only [projectedPoint_add, add_right_cancel_iff]

/-- The positively oriented crossing tangents are unchanged by translation
of the actual projected still (F l.1272–1283). -/
theorem blueVelocity_add (L : FramedLink) (p : LinkPole L) (t : ℝ) (x : Parameter L) :
    deriv (fun u => plane (point L p ⟨x.1, Circle.exp u⟩ + displacement v t))
      (Complex.arg x.2) = blueVelocity L p x := by
  simp only [projectedPoint_add, deriv_add_const, blueVelocity]

/-- A common spatial translation preserves the physical over and under order
at every double point (F l.1272–1283). -/
theorem depth_lt_add (L : FramedLink) (p : LinkPole L) (t : ℝ) (x y : Parameter L) :
    height (point L p x + displacement v t) < height (point L p y + displacement v t) ↔
      height (point L p x) < height (point L p y) := by
  simp only [map_add, add_lt_add_iff_right]

/-- In the mirrored convention the translated crossing has the original
sign, computed using the same two labelled sheets (F l.1272–1283). -/
theorem mirroredSign_add {L : FramedLink} {p : LinkPole L} (t : ℝ) (c : Crossing L p) :
    let tangent := fun x : Parameter L =>
      deriv (fun u => plane (point L p ⟨x.1, Circle.exp u⟩ + displacement v t)) (Complex.arg x.2)
    signOfArea (crossingDet (tangent (underSheet c)) (tangent (overSheet c))) = mirroredSign c := by
  simp only [blueVelocity_add, mirroredSign]

/-- At every moving point the two ordered normal covectors, as linear maps in
the same pole coordinates, agree with the original ones (F l.1276–1279). -/
theorem normal_fderiv (L : FramedLink) (p : LinkPole L) (t : ℝ) (z : E3) :
    fderiv ℝ (sectionAt (trace v L p) t).f (z + displacement v t) =
      fderiv ℝ (normalEquation L p) z := by
  simpa [sectionAt, trace, sub_eq_add_neg] using
    (fderiv_comp_add_right (f := normalEquation L p)
      (x := z + displacement v t) (-displacement v t))

/-- The vertical coordinate used for the blackboard framing correction
is the same function of the original oriented component parameter
(F l.1276–1279). -/
theorem verticalCoordinate_add (L : FramedLink) (p : LinkPole L) (t : ℝ)
    (i : Fin (SphericalLinkCircles.count L)) (z : Circle) :
    normalComplex (fderiv ℝ (sectionAt (trace v L p) t).f (point L p ⟨i, z⟩ + displacement v t)
      (EuclideanSpace.single 2 1)) = verticalCoordinate L p i z := by
  rw [normal_fderiv, verticalCoordinate]

/-- The full translation is attained at the middle level (F l.587–598). -/
theorem displacement_midpoint : displacement v (1 / 2) = v := by
  have hb : bump (1 / 2) = 1 := bump.one_of_mem_closedBall (by norm_num [bump])
  rw [displacement, hb, one_smul]

/-- A translation with a nonzero planar component has a genuinely moving
projected still (F l.587–598). -/
theorem projectedPoint_midpoint_ne (L : FramedLink) (p : LinkPole L) (x : Parameter L)
    (hv : plane v ≠ 0) :
    plane (point L p x + displacement v (1 / 2)) ≠ projectedPoint L p x := by
  intro h
  rw [projectedPoint_add, displacement_midpoint] at h
  exact hv (add_left_cancel (h.trans (add_zero _).symm))

private def addDiffeomorph (v : E3) : E3 ≃ₘ^∞⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3 where
  toEquiv := Equiv.addRight v
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

/-- The spatial carrier in the fixed pole coordinates is compact (F l.587–598). -/
theorem compact_range_point (L : FramedLink) (p : LinkPole L) :
    IsCompact (range (point L p)) := by
  rw [show range (point L p) =
      ⋃ i : Fin (SphericalLinkCircles.count L), range (fun z => point L p ⟨i, z⟩) by
    ext y
    simp only [mem_range, mem_iUnion]
    exact ⟨fun ⟨⟨i, z⟩, h⟩ => ⟨i, z, h⟩, fun ⟨i, z, h⟩ => ⟨⟨i, z⟩, h⟩⟩]
  exact isCompact_iUnion fun i =>
    isCompact_range (isSmoothEmbedding_component L p i).contMDiff.continuous

/-- A compactly supported spatial transport agrees with the spatial translation on
an open neighbourhood of the entire link at every time. This comparison includes
the two fixed ends (F l.587–598, 692–700). -/
theorem exists_spatialTransport (L : FramedLink) (p : LinkPole L) :
    ∃ P : SpatialTransport E3 0 (∅ : Set E3),
      ∃ U : Set E3, IsOpen U ∧ range (point L p) ⊆ U ∧
        ∀ t, ∀ z ∈ U, P.motion t z = z + displacement v t := by
  obtain ⟨r, hr⟩ := (compact_range_point L p).isBounded.subset_closedBall 0
  let G : ℝ × E3 → E3 := fun z => z.2 + displacement v z.1
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞ G :=
    contMDiff_snd.add (by
      unfold displacement
      exact (bump.contDiff.contMDiff.comp contMDiff_fst).smul contMDiff_const)
  have hs (t : ℝ) : Manifold.IsSmoothEmbedding 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞
      (fun x => G (t, x)) :=
    ⟨(addDiffeomorph (displacement v t)).isImmersion,
      (Homeomorph.addRight (displacement v t)).isEmbedding⟩
  obtain ⟨P, hP⟩ := exists_exactSpatialTransport hG hs
    (isCompact_closedBall (0 : E3) (r + 1))
    (c := 1 / 4) (d := 3 / 4)
    (fun t ht _ _ => by
      simp only [G, displacement_zero v (Or.inl ht), displacement_zero v (Or.inl le_rfl), add_zero])
    (fun t ht _ _ => by
      simp only [G, displacement_zero v (Or.inr ht), displacement_zero v (Or.inr le_rfl), add_zero])
    (by norm_num) (C := ∅) isClosed_empty (by simp) 0
  refine ⟨P, Metric.ball 0 (r + 1), Metric.isOpen_ball, ?_, ?_⟩
  · exact hr.trans (Metric.closedBall_subset_ball (by linarith))
  · intro t z hz
    simpa [G, displacement_zero v (Or.inl (show (0 : ℝ) ≤ 1 / 4 by norm_num))] using
      hP t z (Metric.ball_subset_closedBall hz)

/-- The compactly supported motion and the explicit spatial translation give
the same full ordered defining germ. The agreement holds at every closed
subband, including its end levels (F l.596–598, 692–700). -/
theorem exists_movingTrace (L : FramedLink) (p : LinkPole L) :
    ∃ P : SpatialTransport E3 0 (∅ : Set E3),
      (trace v L p).SameGerm (P.movingTrace ⟨range (point L p), normalEquation L p⟩) := by
  obtain ⟨P, U, hU, hlink, hP⟩ := exists_spatialTransport v L p
  have hinv (t : ℝ) (z : E3) (hz : z - displacement v t ∈ U) :
      (P.motion t).symm z = z - displacement v t :=
    (P.motion t).symm_apply_eq.mpr (((hP t _ hz).trans (sub_add_cancel _ _)).symm)
  refine ⟨P, ⟨?_, ?_⟩⟩
  · ext z
    change z.2 - displacement v z.1 ∈ range (point L p) ↔
      (P.motion z.1).symm z.2 ∈ range (point L p)
    refine ⟨fun hz => (hinv z.1 z.2 (hlink hz)).symm ▸ hz, fun hz => ?_⟩
    have h := ((P.motion z.1).apply_symm_apply z.2).symm.trans (hP z.1 _ (hlink hz))
    exact (sub_eq_iff_eq_add.mpr h).symm ▸ hz
  · have hcont : Continuous (fun z : SlabSpace E3 => z.2 - displacement v z.1) :=
      continuous_snd.sub
        (((bump.contDiff (n := ⊤)).continuous.comp continuous_fst).smul continuous_const)
    have hnear : ∀ᶠ z in 𝓝ˢ (trace v L p).carrier, z.2 - displacement v z.1 ∈ U :=
      (hU.preimage hcont).mem_nhdsSet.mpr
        (show (trace v L p).carrier ⊆ (fun z => z.2 - displacement v z.1) ⁻¹' U from
          fun _ hz => hlink hz)
    exact hnear.mono fun z hz => congrArg (normalEquation L p) (hinv z.1 z.2 hz).symm

/-- The full spatial defining equation at each end collar is the original
one (F l.587–598). -/
theorem sectionAt_eq_of_collar (L : FramedLink) (p : LinkPole L) {t : ℝ}
    (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) :
    sectionAt (trace v L p) t = ⟨range (point L p), normalEquation L p⟩ := by
  simp only [sectionAt, trace, displacement_zero v h, sub_zero, preimage_ofPred_eq, ofPred_mem_eq]

/-- Each subband has an ambient realization rebased at its actual lower
spatial section. All of the realizations use one supported transport and
the same full defining equation at the seams (F l.587–598, 692–700). -/
theorem exists_realizeSubbands (L : FramedLink) (p : LinkPole L) :
    ∃ P : SpatialTransport E3 0 (∅ : Set E3),
      ∀ l r : ℝ,
        Nonempty (RelativeSlabRealization
          (productTrace (sectionAt (P.movingTrace ⟨range (point L p), normalEquation L p⟩) l)
            (Icc l r))
          (traceOn (trace v L p) (Icc l r)) (univ ×ˢ ∅)) := by
  obtain ⟨P, hP⟩ := exists_movingTrace v L p
  refine ⟨P, fun l r => ?_⟩
  obtain ⟨motion⟩ := P.exists_realization_recut ⟨range (point L p), normalEquation L p⟩ l r
  exact ⟨{ motion with germ := (traceOn_sameGerm hP (Icc l r)).trans motion.germ }⟩

/-- The original outgoing–incoming bijection still pairs the same physical
points after translating all the vertex squares and the exterior
(F l.1195–1196, 1272–1275). -/
theorem physicalGluing_port_add {L : FramedLink} {p : LinkPole L}
    {K : projectionVertices L p → Set (ℝ × ℝ)}
    (hK : ∀ w, IsVertexSquare L p w (K w))
    (hdisj : Pairwise (fun w z => Disjoint (K w) (K z))) (t : ℝ)
    (x : VertexLabel hK ⊕ ExteriorArc (K := K) (hK := hK) (hdisj := hdisj)) :
    (physicalPort hK hdisj true x).val + plane (displacement v t) =
      (physicalPort hK hdisj false (physicalGluing hK hdisj x)).val + plane (displacement v t) :=
  congrArg (fun q : squarePorts L p K => q.val + plane (displacement v t))
    (physicalGluing_port hK hdisj x)

end BandTranslation

namespace RegularPort

variable {L : FramedLink} {p : LinkPole L}
  {K : projectionVertices L p → Set (ℝ × ℝ)}
  {hK : ∀ v, IsVertexSquare L p v (K v)}
  (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
  {i : Fin (Nat.card (projectionVertices L p))} (g : RegularPort hK i)
  {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
  [CommRing k] [Algebra k R] [Invertible (2 : R)] (v : E3)

local notation "B" => MorseModel.closedBoundary
local notation "D" s => g.framed hdisj P k (Prod.fst s) (Prod.snd s)

/-- At every translated still, use the actual original port and its
two subdivision sites, transported on the labelled spatial strands
(F l.596–601, 1272–1283). -/
inductive TranslatedClip (v : E3) :
    {C : Type} → (boundary : DiagramBoundary C) → AdditionalKind Empty →
    FramedDiagram P k boundary → FramedDiagram P k boundary → Type
  | translate (l r : ℝ) (ordered : l ≤ r) (s t : Bool × Bool) :
    TranslatedClip v B .planarIsotopy (D s) (D t)

/-- The geometric interpretation of one planar clip is the actual depth
trace on its specified height interval (F l.587–598, 692–700). -/
def TranslatedClip.trace {C : Type} {boundary : DiagramBoundary C} {kind : AdditionalKind Empty}
    {A Z : FramedDiagram P k boundary} :
    TranslatedClip hdisj g P k v boundary kind A Z → SurfaceData (SlabSpace E3)
  | .translate l r _ _ _ => traceOn (BandTranslation.trace v L p) (Icc l r)

/-- The language of these regular clips in the fixed pole coordinates
(F l.596–601). -/
def translatedTemplates : LocalTemplates P k Empty where
  additional := TranslatedClip hdisj g P k v
  morse _ _ _ _ := Empty
  exterior _ := Empty

/-- From the uncut expression, insert the indicated original subdivisions.
The chain cylinders use the actual closed, physically reglued exterior
(F l.1272–1283). -/
def translatedSubdivision (s : Bool × Bool) :
    MovieTool.Recut (D (false, false)).diagram (D s).diagram :=
  match s with
  | (false, false) => .identity _
  | (true, false) => (Subdivision.inside (g := g) false).algebra
  | (false, true) => (Subdivision.outside (g := g) false).algebra
  | (true, true) =>
    (Subdivision.inside (g := g) false).algebra.then (Subdivision.outside (g := g) true).algebra

/-- Planar translation retains the crossing order and signs, so the cylinder
removes the source subdivisions and inserts those of the target still
(F l.596–601, 1272–1283). -/
def TranslatedClip.algebra {C : Type} {boundary : DiagramBoundary C} {kind : AdditionalKind Empty}
    {A Z : FramedDiagram P k boundary} :
    TranslatedClip hdisj g P k v boundary kind A Z → MovieTool.Recut A.diagram Z.diagram
  | .translate _ _ _ s t => (g.translatedSubdivision hdisj P k s).reverse.then
      (g.translatedSubdivision hdisj P k t)

/-- Use the computed subdivision foam maps with these actual translated clips
(F l.1272–1283). -/
def translatedEvaluator : (g.translatedTemplates hdisj P k v).SignedEvaluator := fun event =>
  event.model.algebra.iso.hom

local notation "translatedEventMap" =>
  LocalTemplates.SignedEvaluator.eventMap (g.translatedEvaluator hdisj P k v)

/-- The physical clip retains the full ordered normal equation under depth
translation and the original component labels at both ends (F l.596–601). -/
def translatedClip (l r : ℝ) (h : l ≤ r) (s t : Bool × Bool) :
    AdditionalTemplate (g.translatedTemplates hdisj P k v) B .planarIsotopy (D s) (D t) :=
  ⟨g.transport hdisj P k s.1 s.2 t.1 t.2, .translate l r h s t⟩

/-- Read every piece of a finite height subdivision in the original physically
reglued exterior. Both adjacent clips use the same marked still at each
shared height (F l.587–605, 692–700). -/
def translatedMovie (mark : ℝ → Bool × Bool) :
    {l r : ℝ} → FramedMovie.ProductCuts l r → (s t : Bool × Bool) →
      FramedMovie (g.translatedTemplates hdisj P k v) (D s) (D t)
  | l, r, .single h, s, t => .additional .planarIsotopy (g.translatedClip hdisj P k v l r h s t)
  | _, _, .split (m := m) left right, s, t =>
      (translatedMovie mark left s (mark m)).then (translatedMovie mark right (mark m) t)

/-- Interpret the clips of the finite translated movie and paste the actual
framed pieces at their common levels (F l.596–605, 692–700). -/
def translatedMovieTrace (mark : ℝ → Bool × Bool) :
    {l r : ℝ} → FramedMovie.ProductCuts l r → (s t : Bool × Bool) → SurfaceData (SlabSpace E3)
  | l, r, .single h, s, t => ((g.translatedClip hdisj P k v l r h s t).model).trace
  | _, _, .split (m := m) left right, s, t =>
      pasteAt m (translatedMovieTrace mark left s (mark m))
        (translatedMovieTrace mark right (mark m) t)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- All the cuts retain the same full defining function even near the
seams (F l.596–601, 692–700). -/
theorem translatedMovieTrace_eq (mark : ℝ → Bool × Bool) {l r : ℝ}
    (cuts : FramedMovie.ProductCuts l r) (s t : Bool × Bool) :
    g.translatedMovieTrace hdisj P k v mark cuts s t =
      traceOn (BandTranslation.trace v L p) (Icc l r) := by
  induction cuts generalizing s t with
  | single => rfl
  | split left right ihl ihr =>
    simp only [translatedMovieTrace, ihl, ihr, pasteAt, traceOn, SurfaceData.restrictRegion,
      ite_self, ← inter_union_distrib_left, ← preimage_union,
      Icc_union_Icc_eq_Icc left.ordered right.ordered]

/-- Evaluating the framed word gives the signed relative subdivision
cylinder on the full complex (F l.596–601, 1272–1283). -/
theorem translatedMovie_rawMap (mark : ℝ → Bool × Bool) {l r : ℝ}
    (cuts : FramedMovie.ProductCuts l r) (s t : Bool × Bool) :
    (g.translatedMovie hdisj P k v mark cuts s t).rawMap translatedEventMap =
      (g.translatedSubdivision hdisj P k s).iso.inv ≫
        (g.translatedSubdivision hdisj P k t).iso.hom := by
  induction cuts generalizing s t with
  | single => rfl
  | split left right ihl ihr =>
    simp only [translatedMovie, FramedMovie.rawMap_then, ihl, ihr,
      Category.assoc, Iso.hom_inv_id_assoc]

/-- Two readings of the band give actual local words with common decorated
ends. The word factorizations apply to every evaluator (F l.596–605). -/
def translatedLocalMove {l r : ℝ} (left right : FramedMovie.ProductCuts l r)
    (markLeft markRight : ℝ → Bool × Bool) (s t : Bool × Bool)
    {X Z : FramedDiagram P k B}
    (before : FramedMovie (g.translatedTemplates hdisj P k v) X (D s))
    (after : FramedMovie (g.translatedTemplates hdisj P k v) (D t) Z) :
    SphericalLocalMove (before.then ((g.translatedMovie hdisj P k v markLeft left s t).then after))
      (before.then ((g.translatedMovie hdisj P k v markRight right s t).then after)) where
  Port := Empty
  exterior := .hole
  source := (D s).diagram
  target := (D t).diagram
  left := (g.translatedMovie hdisj P k v markLeft left s t).toAlgebra
  right := (g.translatedMovie hdisj P k v markRight right s t).toAlgebra
  before := before.toAlgebra
  after := after.toAlgebra
  left_word _ := rfl
  right_word _ := rfl

/-- In the task 21 local comparison, both words give the same signed
chain map up to chain homotopy, also with common attaching words
(F l.599–605, 1272–1283). -/
theorem translatedLocalMove_homotopic {l r : ℝ} (left right : FramedMovie.ProductCuts l r)
    (markLeft markRight : ℝ → Bool × Bool) (s t : Bool × Bool)
    {X Z : FramedDiagram P k B}
    (before : FramedMovie (g.translatedTemplates hdisj P k v) X (D s))
    (after : FramedMovie (g.translatedTemplates hdisj P k v) (D t) Z) :
    Cx.Homotopic
      ((before.then ((g.translatedMovie hdisj P k v markLeft left s t).then after)).rawMap
        translatedEventMap)
      ((before.then ((g.translatedMovie hdisj P k v markRight right s t).then after)).rawMap
        translatedEventMap) :=
  (g.translatedLocalMove hdisj P k v left right markLeft markRight s t before after).homotopic
    (Cx.Homotopic.of_eq ((g.translatedMovie_rawMap hdisj P k v markLeft left s t).trans
      (g.translatedMovie_rawMap hdisj P k v markRight right s t).symm))

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The finite words are realized by the supported transport on the same
collared moving band (F l.587–605, 692–700). -/
theorem exists_translatedMovieRealizations :
    ∃ motion : SpatialTransport E3 0 (∅ : Set E3),
      ∀ (mark : ℝ → Bool × Bool) {l r : ℝ} (cuts : FramedMovie.ProductCuts l r)
        (s t : Bool × Bool),
        Nonempty (RelativeSlabRealization
          (productTrace (sectionAt (motion.movingTrace ⟨range (point L p), normalEquation L p⟩) l)
            (Icc l r))
          (g.translatedMovieTrace hdisj P k v mark cuts s t) (univ ×ˢ ∅)) := by
  obtain ⟨motion, hm⟩ := BandTranslation.exists_realizeSubbands v L p
  exact ⟨motion, fun mark l r cuts s t =>
    (g.translatedMovieTrace_eq hdisj P k v mark cuts s t).symm ▸ hm l r⟩

/-- On each moving spatial section the marked points are the translates of
the two original subdivision sites (F l.1195–1196, 1272–1279). -/
def translatedMarkedPoints (a : ℝ) (s : Bool × Bool) : Set E3 :=
  (fun x => point L p x + BandTranslation.displacement v a) '' (g.markedBand hdisj a a s.1 s.2).2

/-- Every translated subdivision point lies on its actual moving section
(F l.596–605, 1272–1279). -/
theorem translatedMarkedPoints_subset (a : ℝ) (s : Bool × Bool) :
    g.translatedMarkedPoints hdisj v a s ⊆ (sectionAt (BandTranslation.trace v L p) a).carrier := by
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, (add_sub_cancel_right (point L p x) (BandTranslation.displacement v a)).symm⟩

/-- The two physical subdivision marks remain distinct on the moving
spatial section (F l.1195–1196, 1272–1279). -/
theorem translatedCutPoint_ne (a : ℝ) :
    point L p (g.cutParameter hdisj false) + BandTranslation.displacement v a ≠
      point L p (g.cutParameter hdisj true) + BandTranslation.displacement v a :=
  fun h => g.cutParameter_ne hdisj (injective_point L p (add_right_cancel h))

/-- The two choices of subdivision are retained pointwise on the moving
link when marking the union of the cuts (F l.596–605, 1272–1279). -/
theorem translatedMarkedPoints_union (a : ℝ) (s t : Bool × Bool) :
    g.translatedMarkedPoints hdisj v a (s.1 || t.1, s.2 || t.2) =
      g.translatedMarkedPoints hdisj v a s ∪ g.translatedMarkedPoints hdisj v a t := by
  obtain ⟨si, so⟩ := s
  obtain ⟨ti, tout⟩ := t
  cases si <;> cases so <;> cases ti <;> cases tout <;>
    simp [translatedMarkedPoints, markedBand, union_comm]

/-- A reading contributes marked subdivisions only at heights at which it
actually has a cut (F l.596–605, 692–700). -/
def marksAt {l r : ℝ} (cuts : FramedMovie.ProductCuts l r) (mark : ℝ → Bool × Bool)
    (a : ℝ) : Bool × Bool :=
  if a ∈ cuts.cutHeights then mark a else (false, false)

/-- Both actual planar readings refine to the union of their height cuts and
of their marked spatial subdivisions. The two comparisons retain the full
ambient defining equation and produce the local words used in task 21
(F l.596–605, 692–700, 1272–1283). -/
theorem translatedCommonRefinement {l r : ℝ} (left right : FramedMovie.ProductCuts l r)
    (markLeft markRight : ℝ → Bool × Bool) (s t : Bool × Bool)
    {X Z : FramedDiagram P k B}
    (before : FramedMovie (g.translatedTemplates hdisj P k v) X (D s))
    (after : FramedMovie (g.translatedTemplates hdisj P k v) (D t) Z) :
    let mark := fun a => ((marksAt left markLeft a).1 || (marksAt right markRight a).1,
      (marksAt left markLeft a).2 || (marksAt right markRight a).2)
    ∃ cuts : FramedMovie.ProductCuts l r,
      cuts.cutHeights = left.cutHeights ∪ right.cutHeights ∧
      (∀ a ∈ cuts.cutHeights, g.translatedMarkedPoints hdisj v a (mark a) =
        g.translatedMarkedPoints hdisj v a (marksAt left markLeft a) ∪
          g.translatedMarkedPoints hdisj v a (marksAt right markRight a)) ∧
      (g.translatedMovieTrace hdisj P k v markLeft left s t).SameGerm
        (g.translatedMovieTrace hdisj P k v mark cuts s t) ∧
      (g.translatedMovieTrace hdisj P k v markRight right s t).SameGerm
        (g.translatedMovieTrace hdisj P k v mark cuts s t) ∧
      Nonempty (SphericalLocalMove
        (before.then ((g.translatedMovie hdisj P k v markLeft left s t).then after))
        (before.then ((g.translatedMovie hdisj P k v mark cuts s t).then after))) ∧
      Nonempty (SphericalLocalMove
        (before.then ((g.translatedMovie hdisj P k v markRight right s t).then after))
        (before.then ((g.translatedMovie hdisj P k v mark cuts s t).then after))) := by
  dsimp only
  obtain ⟨cuts, hc⟩ := left.exists_commonRefinement right
  let mark := fun a => ((marksAt left markLeft a).1 || (marksAt right markRight a).1,
    (marksAt left markLeft a).2 || (marksAt right markRight a).2)
  have h := (g.translatedMovieTrace_eq hdisj P k v mark cuts s t).symm
  exact ⟨cuts, hc, fun a _ => g.translatedMarkedPoints_union hdisj v a
      (marksAt left markLeft a) (marksAt right markRight a),
    (g.translatedMovieTrace_eq hdisj P k v markLeft left s t).trans h ▸
      SurfaceData.SameGerm.refl _,
    (g.translatedMovieTrace_eq hdisj P k v markRight right s t).trans h ▸
      SurfaceData.SameGerm.refl _,
    ⟨g.translatedLocalMove hdisj P k v left cuts markLeft mark s t before after⟩,
    ⟨g.translatedLocalMove hdisj P k v right cuts markRight mark s t before after⟩⟩

end RegularPort

end ExoticS4.Movie.SmoothSphericalCrossings
