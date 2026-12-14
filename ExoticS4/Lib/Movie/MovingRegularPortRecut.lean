module

public import ExoticS4.Lib.Movie.SmoothExteriorRecutDescent
public import ExoticS4.Lib.Movie.MovingTraceRecut
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Recuts of a framed band translated in the projection depth

The original pole, projected strands, and vertex squares remain fixed. The ambient
motion translates a neighbourhood of the spatial link in depth, with product
collars at the two ends. See F l.596–605, 692–700, 1272–1283.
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

namespace DepthTranslation

/-- A smooth time cutoff with collars at heights zero and one (F l.587–598). -/
def bump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- Translate in the third pole coordinate during the middle of the band
(F l.587–598). -/
def displacement (t : ℝ) : E3 := bump t • EuclideanSpace.single 2 1

private theorem bump_zero {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : bump t = 0 :=
  bump.zero_of_le_dist (by rcases h with h | h <;> dsimp [bump] <;> rw [Real.dist_eq] <;>
    (first | rw [abs_of_nonpos (by linarith)] | rw [abs_of_nonneg (by linarith)]) <;> linarith)

private theorem displacement_zero {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) :
    displacement t = 0 := by simp only [displacement, bump_zero h, zero_smul]

/-- The transported defining map is obtained by translating the original full
normal equation, including its values off the link (F l.596–598, 1276–1279). -/
def trace (L : FramedLink) (p : LinkPole L) : SurfaceData (SlabSpace E3) :=
  ⟨{z | z.2 - displacement z.1 ∈ range (point L p)},
    fun z => normalEquation L p (z.2 - displacement z.1)⟩

/-- Each physical sheet projects to its original labelled point, at every
height of the movie (F l.582–586, 1272–1283). -/
theorem projectedPoint_add (L : FramedLink) (p : LinkPole L) (t : ℝ) (x : Parameter L) :
    plane (point L p x + displacement t) = projectedPoint L p x := by
  simp [projectedPoint, plane, displacement, EuclideanSpace.proj, EuclideanSpace.single]

/-- A common depth translation preserves the physical over and under order
at every double point (F l.1272–1283). -/
theorem depth_lt_add (L : FramedLink) (p : LinkPole L) (t : ℝ) (x y : Parameter L) :
    height (point L p x + displacement t) < height (point L p y + displacement t) ↔
      height (point L p x) < height (point L p y) := by
  simp only [map_add, add_lt_add_iff_right]

/-- At every moving point the two ordered normal covectors, as linear maps in
the same pole coordinates, agree with the original ones (F l.1276–1279). -/
theorem normal_fderiv (L : FramedLink) (p : LinkPole L) (t : ℝ) (z : E3) :
    fderiv ℝ (sectionAt (trace L p) t).f (z + displacement t) =
      fderiv ℝ (normalEquation L p) z := by
  simpa [sectionAt, trace, sub_eq_add_neg] using
    (fderiv_comp_add_right (f := normalEquation L p) (x := z + displacement t) (-displacement t))

/-- The actual labelled spatial section moves in depth at the middle level
(F l.587–598). -/
theorem point_add_ne (L : FramedLink) (p : LinkPole L) (x : Parameter L) :
    point L p x + displacement (1 / 2) ≠ point L p x := by
  intro h
  have hb : bump (1 / 2) = 1 := bump.one_of_mem_closedBall (by norm_num [bump])
  have he := congrArg height h
  have hd : height (displacement (1 / 2)) = 1 := by
    simp only [displacement, hb, one_smul]
    simp [height, EuclideanSpace.proj, EuclideanSpace.single]
  rw [map_add, hd] at he
  linarith

private def addDiffeomorph (v : E3) : E3 ≃ₘ^∞⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3 where
  toEquiv := Equiv.addRight v
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

private theorem compact_range_point (L : FramedLink) (p : LinkPole L) :
    IsCompact (range (point L p)) := by
  rw [show range (point L p) =
      ⋃ i : Fin (SphericalLinkCircles.count L), range (fun z => point L p ⟨i, z⟩) by
    ext y
    simp only [mem_range, mem_iUnion]
    exact ⟨fun ⟨⟨i, z⟩, h⟩ => ⟨i, z, h⟩, fun ⟨i, z, h⟩ => ⟨⟨i, z⟩, h⟩⟩]
  exact isCompact_iUnion fun i =>
    isCompact_range (isSmoothEmbedding_component L p i).contMDiff.continuous

/-- A compactly supported spatial transport agrees with the depth translation on
an open neighbourhood of the entire link at every time. This comparison includes
the two fixed ends (F l.587–598, 692–700). -/
theorem exists_spatialTransport (L : FramedLink) (p : LinkPole L) :
    ∃ P : SpatialTransport E3 0 (∅ : Set E3),
      ∃ U : Set E3, IsOpen U ∧ range (point L p) ⊆ U ∧
        ∀ t, ∀ z ∈ U, P.motion t z = z + displacement t := by
  obtain ⟨r, hr⟩ := (compact_range_point L p).isBounded.subset_closedBall 0
  let G : ℝ × E3 → E3 := fun z => z.2 + displacement z.1
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞ G :=
    contMDiff_snd.add (by
      unfold displacement
      exact (bump.contDiff.contMDiff.comp contMDiff_fst).smul contMDiff_const)
  have hs (t : ℝ) : Manifold.IsSmoothEmbedding 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞
      (fun x => G (t, x)) :=
    ⟨(addDiffeomorph (displacement t)).isImmersion,
      (Homeomorph.addRight (displacement t)).isEmbedding⟩
  obtain ⟨P, hP⟩ := exists_exactSpatialTransport hG hs
    (isCompact_closedBall (0 : E3) (r + 1))
    (c := 1 / 4) (d := 3 / 4)
    (fun t ht _ _ => by
      simp only [G, displacement_zero (Or.inl ht), displacement_zero (Or.inl le_rfl), add_zero])
    (fun t ht _ _ => by
      simp only [G, displacement_zero (Or.inr ht), displacement_zero (Or.inr le_rfl), add_zero])
    (by norm_num) (C := ∅) isClosed_empty (by simp) 0
  refine ⟨P, Metric.ball 0 (r + 1), Metric.isOpen_ball, ?_, ?_⟩
  · exact hr.trans (Metric.closedBall_subset_ball (by linarith))
  · intro t z hz
    simpa [G, displacement_zero (Or.inl (show (0 : ℝ) ≤ 1 / 4 by norm_num))] using
      hP t z (Metric.ball_subset_closedBall hz)

/-- The compactly supported motion and the explicit depth translation give
the same full ordered defining germ. The agreement holds at every closed
subband, including its end levels (F l.596–598, 692–700). -/
theorem exists_movingTrace (L : FramedLink) (p : LinkPole L) :
    ∃ P : SpatialTransport E3 0 (∅ : Set E3),
      (trace L p).SameGerm (P.movingTrace ⟨range (point L p), normalEquation L p⟩) := by
  obtain ⟨P, U, hU, hlink, hP⟩ := exists_spatialTransport L p
  have hinv (t : ℝ) (z : E3) (hz : z - displacement t ∈ U) :
      (P.motion t).symm z = z - displacement t :=
    (P.motion t).symm_apply_eq.mpr (((hP t _ hz).trans (sub_add_cancel _ _)).symm)
  refine ⟨P, ⟨?_, ?_⟩⟩
  · ext z
    change z.2 - displacement z.1 ∈ range (point L p) ↔
      (P.motion z.1).symm z.2 ∈ range (point L p)
    refine ⟨fun hz => (hinv z.1 z.2 (hlink hz)).symm ▸ hz, fun hz => ?_⟩
    have h := ((P.motion z.1).apply_symm_apply z.2).symm.trans (hP z.1 _ (hlink hz))
    exact (sub_eq_iff_eq_add.mpr h).symm ▸ hz
  · have hcont : Continuous (fun z : SlabSpace E3 => z.2 - displacement z.1) :=
      continuous_snd.sub
        (((bump.contDiff (n := ⊤)).continuous.comp continuous_fst).smul continuous_const)
    have hnear : ∀ᶠ z in 𝓝ˢ (trace L p).carrier, z.2 - displacement z.1 ∈ U :=
      (hU.preimage hcont).mem_nhdsSet.mpr
        (show (trace L p).carrier ⊆ (fun z => z.2 - displacement z.1) ⁻¹' U from
          fun _ hz => hlink hz)
    exact hnear.mono fun z hz => congrArg (normalEquation L p) (hinv z.1 z.2 hz).symm

/-- The full spatial defining equation at each end collar is the original
one (F l.587–598). -/
theorem sectionAt_eq_of_collar (L : FramedLink) (p : LinkPole L) {t : ℝ}
    (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) :
    sectionAt (trace L p) t = ⟨range (point L p), normalEquation L p⟩ := by
  simp only [sectionAt, trace, displacement_zero h, sub_zero, preimage_ofPred_eq, ofPred_mem_eq]

/-- Each subband has an ambient realization rebased at its actual lower
spatial section. All of the realizations use one supported transport and
the same full defining equation at the seams (F l.587–598, 692–700). -/
theorem exists_realizeSubbands (L : FramedLink) (p : LinkPole L) :
    ∃ P : SpatialTransport E3 0 (∅ : Set E3),
      ∀ l r : ℝ,
        Nonempty (RelativeSlabRealization
          (productTrace (sectionAt (P.movingTrace ⟨range (point L p), normalEquation L p⟩) l)
            (Icc l r))
          (traceOn (trace L p) (Icc l r)) (univ ×ˢ ∅)) := by
  obtain ⟨P, hP⟩ := exists_movingTrace L p
  refine ⟨P, fun l r => ?_⟩
  obtain ⟨motion⟩ := P.exists_realization_recut ⟨range (point L p), normalEquation L p⟩ l r
  exact ⟨{ motion with germ := (traceOn_sameGerm hP (Icc l r)).trans motion.germ }⟩

end DepthTranslation

namespace RegularPort

variable {L : FramedLink} {p : LinkPole L}
  {K : projectionVertices L p → Set (ℝ × ℝ)}
  {hK : ∀ v, IsVertexSquare L p v (K v)}
  (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
  {i : Fin (Nat.card (projectionVertices L p))} (g : RegularPort hK i)
  {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

local notation "B" => MorseModel.closedBoundary
local notation "D" s => g.framed hdisj P k (Prod.fst s) (Prod.snd s)

/-- At every depth-translated still, use the actual original port and its
two subdivision sites, transported on the labelled spatial strands
(F l.596–601, 1272–1283). -/
inductive DepthClip :
    {C : Type} → (boundary : DiagramBoundary C) → AdditionalKind Empty →
    FramedDiagram P k boundary → FramedDiagram P k boundary → Type
  | translate (l r : ℝ) (ordered : l ≤ r) (s t : Bool × Bool) :
    DepthClip B .planarIsotopy (D s) (D t)

/-- The geometric interpretation of one planar clip is the actual depth
trace on its specified height interval (F l.587–598, 692–700). -/
def DepthClip.trace {C : Type} {boundary : DiagramBoundary C} {kind : AdditionalKind Empty}
    {A Z : FramedDiagram P k boundary} :
    DepthClip hdisj g P k boundary kind A Z → SurfaceData (SlabSpace E3)
  | .translate l r _ _ _ => traceOn (DepthTranslation.trace L p) (Icc l r)

/-- The language of these regular clips in the fixed pole coordinates
(F l.596–601). -/
def depthTemplates : LocalTemplates P k Empty where
  additional := DepthClip hdisj g P k
  morse _ _ _ _ := Empty
  exterior _ := Empty

/-- From the uncut expression, insert the indicated original subdivisions.
The chain cylinders use the actual closed, physically reglued exterior
(F l.1272–1283). -/
def depthSubdivision (s : Bool × Bool) : MovieTool.Recut (D (false, false)).diagram (D s).diagram :=
  match s with
  | (false, false) => .identity _
  | (true, false) => (Subdivision.inside (g := g) false).algebra
  | (false, true) => (Subdivision.outside (g := g) false).algebra
  | (true, true) =>
    (Subdivision.inside (g := g) false).algebra.then (Subdivision.outside (g := g) true).algebra

/-- The projection and its depth order remain constant, so the cylinder
removes the source subdivisions and inserts those of the target still
(F l.596–601, 1272–1283). -/
def DepthClip.algebra {C : Type} {boundary : DiagramBoundary C} {kind : AdditionalKind Empty}
    {A Z : FramedDiagram P k boundary} :
    DepthClip hdisj g P k boundary kind A Z → MovieTool.Recut A.diagram Z.diagram
  | .translate _ _ _ s t => (g.depthSubdivision hdisj P k s).reverse.then
      (g.depthSubdivision hdisj P k t)

/-- Use the computed subdivision foam maps with these actual depth clips
(F l.1272–1283). -/
def depthEvaluator : (g.depthTemplates hdisj P k).SignedEvaluator := fun event =>
  event.model.algebra.iso.hom

local notation "depthEventMap" =>
  LocalTemplates.SignedEvaluator.eventMap (g.depthEvaluator hdisj P k)

/-- The physical clip retains the full ordered normal equation under depth
translation and the original component labels at both ends (F l.596–601). -/
def depthClip (l r : ℝ) (h : l ≤ r) (s t : Bool × Bool) :
    AdditionalTemplate (g.depthTemplates hdisj P k) B .planarIsotopy (D s) (D t) :=
  ⟨g.transport hdisj P k s.1 s.2 t.1 t.2, .translate l r h s t⟩

/-- Read every piece of a finite height subdivision in the original physically
reglued exterior. Both adjacent clips use the same marked still at each
shared height (F l.587–605, 692–700). -/
def depthMovie (mark : ℝ → Bool × Bool) :
    {l r : ℝ} → FramedMovie.ProductCuts l r → (s t : Bool × Bool) →
      FramedMovie (g.depthTemplates hdisj P k) (D s) (D t)
  | l, r, .single h, s, t => .additional .planarIsotopy (g.depthClip hdisj P k l r h s t)
  | _, _, .split (m := m) left right, s, t =>
      (depthMovie mark left s (mark m)).then (depthMovie mark right (mark m) t)

/-- Interpret the clips of the finite depth movie and paste the actual
framed pieces at their common levels (F l.596–605, 692–700). -/
def depthMovieTrace (mark : ℝ → Bool × Bool) :
    {l r : ℝ} → FramedMovie.ProductCuts l r → (s t : Bool × Bool) → SurfaceData (SlabSpace E3)
  | l, r, .single h, s, t => ((g.depthClip hdisj P k l r h s t).model).trace
  | _, _, .split (m := m) left right, s, t =>
      pasteAt m (depthMovieTrace mark left s (mark m)) (depthMovieTrace mark right (mark m) t)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- All the cuts retain the same full defining function even near the
seams (F l.596–601, 692–700). -/
theorem depthMovieTrace_eq (mark : ℝ → Bool × Bool) {l r : ℝ}
    (cuts : FramedMovie.ProductCuts l r) (s t : Bool × Bool) :
    g.depthMovieTrace hdisj P k mark cuts s t = traceOn (DepthTranslation.trace L p) (Icc l r) := by
  induction cuts generalizing s t with
  | single => rfl
  | split left right ihl ihr =>
    simp only [depthMovieTrace, ihl, ihr, pasteAt, traceOn, SurfaceData.restrictRegion,
      ite_self, ← inter_union_distrib_left, ← preimage_union,
      Icc_union_Icc_eq_Icc left.ordered right.ordered]

/-- Evaluating the framed word gives the signed relative subdivision
cylinder on the full complex (F l.596–601, 1272–1283). -/
theorem depthMovie_rawMap (mark : ℝ → Bool × Bool) {l r : ℝ} (cuts : FramedMovie.ProductCuts l r)
    (s t : Bool × Bool) :
    (g.depthMovie hdisj P k mark cuts s t).rawMap depthEventMap =
      (g.depthSubdivision hdisj P k s).iso.inv ≫ (g.depthSubdivision hdisj P k t).iso.hom := by
  induction cuts generalizing s t with
  | single => rfl
  | split left right ihl ihr =>
    simp only [depthMovie, FramedMovie.rawMap_then, ihl, ihr, Category.assoc, Iso.hom_inv_id_assoc]

/-- Two readings of the band give actual local words with common decorated
ends. The word factorizations apply to every evaluator (F l.596–605). -/
def depthLocalMove {l r : ℝ} (left right : FramedMovie.ProductCuts l r)
    (markLeft markRight : ℝ → Bool × Bool) (s t : Bool × Bool)
    {X Z : FramedDiagram P k B}
    (before : FramedMovie (g.depthTemplates hdisj P k) X (D s))
    (after : FramedMovie (g.depthTemplates hdisj P k) (D t) Z) :
    SphericalLocalMove (before.then ((g.depthMovie hdisj P k markLeft left s t).then after))
      (before.then ((g.depthMovie hdisj P k markRight right s t).then after)) where
  Port := Empty
  exterior := .hole
  source := (D s).diagram
  target := (D t).diagram
  left := (g.depthMovie hdisj P k markLeft left s t).toAlgebra
  right := (g.depthMovie hdisj P k markRight right s t).toAlgebra
  before := before.toAlgebra
  after := after.toAlgebra
  left_word _ := rfl
  right_word _ := rfl

/-- In the task 21 local comparison, both words give the same signed
chain map up to chain homotopy, also with common attaching words
(F l.599–605, 1272–1283). -/
theorem depthLocalMove_homotopic {l r : ℝ} (left right : FramedMovie.ProductCuts l r)
    (markLeft markRight : ℝ → Bool × Bool) (s t : Bool × Bool)
    {X Z : FramedDiagram P k B}
    (before : FramedMovie (g.depthTemplates hdisj P k) X (D s))
    (after : FramedMovie (g.depthTemplates hdisj P k) (D t) Z) :
    Cx.Homotopic ((before.then ((g.depthMovie hdisj P k markLeft left s t).then after)).rawMap depthEventMap)
      ((before.then ((g.depthMovie hdisj P k markRight right s t).then after)).rawMap depthEventMap) :=
  (g.depthLocalMove hdisj P k left right markLeft markRight s t before after).homotopic
    (Cx.Homotopic.of_eq ((g.depthMovie_rawMap hdisj P k markLeft left s t).trans
      (g.depthMovie_rawMap hdisj P k markRight right s t).symm))

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The finite words are realized by the supported transport on the same
collared moving band (F l.587–605, 692–700). -/
theorem exists_depthMovieRealizations :
    ∃ motion : SpatialTransport E3 0 (∅ : Set E3),
      ∀ (mark : ℝ → Bool × Bool) {l r : ℝ} (cuts : FramedMovie.ProductCuts l r)
        (s t : Bool × Bool),
        Nonempty (RelativeSlabRealization
          (productTrace (sectionAt (motion.movingTrace ⟨range (point L p), normalEquation L p⟩) l)
            (Icc l r))
          (g.depthMovieTrace hdisj P k mark cuts s t) (univ ×ˢ ∅)) := by
  obtain ⟨motion, hm⟩ := DepthTranslation.exists_realizeSubbands L p
  exact ⟨motion, fun mark l r cuts s t =>
    (g.depthMovieTrace_eq hdisj P k mark cuts s t).symm ▸ hm l r⟩

/-- On each moving spatial section the marked points are the translates of
the two original subdivision sites (F l.1195–1196, 1272–1279). -/
def depthMarkedPoints (a : ℝ) (s : Bool × Bool) : Set E3 :=
  (fun x => point L p x + DepthTranslation.displacement a) '' (g.markedBand hdisj a a s.1 s.2).2

/-- The two choices of subdivision are retained pointwise on the moving
link when marking the union of the cuts (F l.596–605, 1272–1279). -/
theorem depthMarkedPoints_union (a : ℝ) (s t : Bool × Bool) :
    g.depthMarkedPoints hdisj a (s.1 || t.1, s.2 || t.2) =
      g.depthMarkedPoints hdisj a s ∪ g.depthMarkedPoints hdisj a t := by
  obtain ⟨si, so⟩ := s
  obtain ⟨ti, tout⟩ := t
  cases si <;> cases so <;> cases ti <;> cases tout <;>
    simp [depthMarkedPoints, markedBand, union_comm]

/-- Both actual planar readings refine to the union of their height cuts and
of their marked spatial subdivisions. The two comparisons retain the full
ambient defining equation and produce the local words used in task 21
(F l.596–605, 692–700, 1272–1283). -/
theorem depthCommonRefinement {l r : ℝ} (left right : FramedMovie.ProductCuts l r)
    (markLeft markRight : ℝ → Bool × Bool) (s t : Bool × Bool)
    {X Z : FramedDiagram P k B}
    (before : FramedMovie (g.depthTemplates hdisj P k) X (D s))
    (after : FramedMovie (g.depthTemplates hdisj P k) (D t) Z) :
    let mark := fun a => ((markLeft a).1 || (markRight a).1, (markLeft a).2 || (markRight a).2)
    ∃ cuts : FramedMovie.ProductCuts l r,
      cuts.cutHeights = left.cutHeights ∪ right.cutHeights ∧
      (∀ a ∈ cuts.cutHeights, g.depthMarkedPoints hdisj a (mark a) =
        g.depthMarkedPoints hdisj a (markLeft a) ∪ g.depthMarkedPoints hdisj a (markRight a)) ∧
      (g.depthMovieTrace hdisj P k markLeft left s t).SameGerm
        (g.depthMovieTrace hdisj P k mark cuts s t) ∧
      (g.depthMovieTrace hdisj P k markRight right s t).SameGerm
        (g.depthMovieTrace hdisj P k mark cuts s t) ∧
      Nonempty (SphericalLocalMove
        (before.then ((g.depthMovie hdisj P k markLeft left s t).then after))
        (before.then ((g.depthMovie hdisj P k mark cuts s t).then after))) ∧
      Nonempty (SphericalLocalMove
        (before.then ((g.depthMovie hdisj P k markRight right s t).then after))
        (before.then ((g.depthMovie hdisj P k mark cuts s t).then after))) := by
  dsimp only
  obtain ⟨cuts, hc⟩ := left.exists_commonRefinement right
  let mark := fun a => ((markLeft a).1 || (markRight a).1, (markLeft a).2 || (markRight a).2)
  have h := (g.depthMovieTrace_eq hdisj P k mark cuts s t).symm
  exact ⟨cuts, hc, fun a _ => g.depthMarkedPoints_union hdisj a (markLeft a) (markRight a),
    (g.depthMovieTrace_eq hdisj P k markLeft left s t).trans h ▸ SurfaceData.SameGerm.refl _,
    (g.depthMovieTrace_eq hdisj P k markRight right s t).trans h ▸ SurfaceData.SameGerm.refl _,
    ⟨g.depthLocalMove hdisj P k left cuts markLeft mark s t before after⟩,
    ⟨g.depthLocalMove hdisj P k right cuts markRight mark s t before after⟩⟩

end RegularPort

end ExoticS4.Movie.SmoothSphericalCrossings
