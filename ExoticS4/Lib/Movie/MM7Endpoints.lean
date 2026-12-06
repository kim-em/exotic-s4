module

public import ExoticS4.Lib.Movie.FramedBranchModels
public import ExoticS4.Lib.Movie.ExceptionalBranchMovies
public import ExoticS4.Lib.Movie.FramedVocabulary
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7Recut

/-!
# Geometric endpoints of the MM7 recuts

Bar–Natan Figure 12, F l.596–601 and 1272–1283. The blue orientation on the
actual branch runs in increasing depth. We read the crossing first in
displayed coordinates `(x,y)` and then exchange the coordinates for the
mirrored movie. The two local cut systems are read on the same lifted arc,
so recutting has a stationary geometric comparison.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MM7Endpoints

open ProjectionBranch ExceptionalBranchMovies
open ExceptionalQuadruple (Plane planarDet)
open Gl2.Tangle

/-- The three regular scene types in the MM7 circular clip (Bar–Natan Fig. 12). -/
inductive Scene
  | strand
  | curl
  | bigon
  deriving DecidableEq

namespace Scene

/-- An outer parameter and a movie height realizing each regular scene. -/
def level : Scene → ℝ × ℝ
  | .strand => (0, -1 / 16)
  | .curl => (-1 / 16, 1 / 128)
  | .bigon => (5 / 64, -1 / 1024)

/-- The actual spatially lifted arc, using the relative MM7 chart of F l.596–601.
The depth parameter orients the arc from its negative end to its positive end. -/
def arc (scene : Scene) (u : ℝ) : HeightGraph.Ambient :=
  HeightGraph.lift MM7.relativeHeight scene.level.1 (scene.level.2, u)

/-- The planar level in displayed coordinates. -/
def plane (scene : Scene) : ℝ → Plane :=
  ExceptionalBranchMovies.strand MM7.relativeHeight scene.level.1 scene.level.2

/-- The plane actually used for the mirrored diagrams, in stored coordinate order. -/
def mirror (scene : Scene) (u : ℝ) : Plane := ((scene.plane u).2, (scene.plane u).1)

/-- The mirrored diagram and the depth both come from the actual lift. -/
theorem arc_coordinates (scene : Scene) (u : ℝ) :
    (scene.mirror u, scene.level.2, u) =
      (((scene.arc u).1.1, (scene.arc u).1.2.1), (scene.arc u).1.2.2, (scene.arc u).2) := rfl

/-- Positive depth labels the overpass at each crossing. The other member
of the projected pair will be shown to have precisely the opposite depth. -/
def OverDepth (scene : Scene) (u : ℝ) : Prop :=
  0 < u ∧ ∃ v < u, scene.plane u = scene.plane v

private theorem projected_pair (scene : Scene) {u v : ℝ} (hne : u ≠ v) :
    scene.plane u = scene.plane v ↔
      v = -u ∧ scene.level.2 = MM7.relativeHeight (scene.level.1, u) := by
  have eq :
      scene.plane u = scene.plane v ↔
        (scene.level.1, (scene.level.2, u), (scene.level.2, v)) ∈
          HeightGraph.doublePoints MM7.relativeHeight := by
    simp [plane, ExceptionalBranchMovies.strand, HeightGraph.doublePoints, HeightGraph.projection,
      Prod.ext_iff, hne, and_comm]
  rw [eq, HeightGraph.mem_doublePoints_iff _ MM7.even_relativeHeight]
  simp only [HeightGraph.resolve, coordinates, Prod.ext_iff, true_and]
  grind

private theorem level_bounds (scene : Scene) :
    scene.level.1 ≤ 1 / 4 ∧ scene.level.2 ≤ 1 / 4 := by
  cases scene <;> norm_num [level]

private theorem overDepth_iff (scene : Scene) (u : ℝ) :
    scene.OverDepth u ↔ 0 < u ∧ u ^ 2 < 1 ∧
      scene.level.2 = MM7.height (scene.level.1, u) := by
  constructor
  · rintro ⟨hu, v, hv, h⟩
    have hroot := (projected_pair scene (ne_of_gt hv)).mp h
    have hdouble :
        (scene.level.1, (scene.level.2, u), (scene.level.2, v)) ∈
          HeightGraph.doublePoints MM7.relativeHeight := by
      have hz := (projected_pair scene (ne_of_gt hv)).mp h
      rw [HeightGraph.mem_doublePoints_iff _ MM7.even_relativeHeight]
      simp [HeightGraph.resolve, coordinates, hz.1, hz.2, ne_of_gt hu]
    have hcore := MM7.depth_sq_lt_one_of_doublePoint _
      hdouble (level_bounds scene).1 (level_bounds scene).2
    exact ⟨hu, hcore, hroot.2.trans (MM7.relativeHeight_eq _ _ hcore.le)⟩
  · rintro ⟨hu, hcore, hroot⟩
    exact ⟨hu, -u, by linarith,
      (projected_pair scene (by linarith)).mpr
        ⟨rfl, hroot.trans (MM7.relativeHeight_eq _ _ hcore.le).symm⟩⟩

/-- All overpasses are found, including exclusion of crossings in the collar.
At each listed depth the underpass is the negative depth. -/
theorem overDepths (scene : Scene) (u : ℝ) :
    scene.OverDepth u ↔
      match scene with
      | .strand => False
      | .curl => u = 1 / 4
      | .bigon => u = 1 / 8 ∨ u = 1 / 4 := by
  rw [overDepth_iff]
  cases scene
  · norm_num [level, MM7.height]
    intro _ _ h
    nlinarith [sq_nonneg (u ^ 2)]
  · simp only [level, MM7.height]
    constructor
    · rintro ⟨hu, _, h⟩
      have hf : (u ^ 2 - 1 / 16) * (u ^ 2 + 1 / 8) = 0 := by
        linear_combination -h
      rcases mul_eq_zero.mp hf with h | h <;> nlinarith
    · rintro rfl
      norm_num
  · simp only [level, MM7.height]
    constructor
    · rintro ⟨hu, _, h⟩
      have hf : (u ^ 2 - 1 / 64) * (u ^ 2 - 1 / 16) = 0 := by
        linear_combination -h
      rcases mul_eq_zero.mp hf with h | h
      · left
        nlinarith
      · right
        nlinarith
    · rintro (rfl | rfl) <;> norm_num

/-- The oriented crossing test in the mirrored plane uses overpass followed
by underpass. Both tangent vectors point in increasing blue depth. -/
def crossingDet (scene : Scene) (u : ℝ) : ℝ :=
  planarDet (deriv scene.mirror u) (deriv scene.mirror (-u))

private theorem deriv_plane (scene : Scene) {u : ℝ} (hu : u ^ 2 < 1) :
    deriv scene.plane u =
      deriv (ExceptionalBranchMovies.strand MM7.height scene.level.1 scene.level.2) u := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [((isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds hu)] with v hv
  change v ^ 2 < 1 at hv
  simp [plane, ExceptionalBranchMovies.strand, MM7.relativeHeight_eq _ _ hv.le]

private theorem hasDerivAt_plane (scene : Scene) (u : ℝ) :
    HasDerivAt scene.plane (deriv scene.plane u) u := by
  have hq : DifferentiableAt ℝ (fun v : ℝ => MM7.relativeHeight (scene.level.1, v)) u :=
    (MM7.smooth_relativeHeight.differentiable (by simp) _).comp u
      ((differentiableAt_const _).prodMk differentiableAt_id)
  exact (hasDerivAt_strand (t := scene.level.2) hq.hasDerivAt).differentiableAt.hasDerivAt

/-- Reflection reverses the oriented determinant. In the central chart it
changes the outer crossing to positive and the inner crossing to negative. -/
theorem crossingDet_eq (scene : Scene) {u : ℝ} (hu : scene.OverDepth u) :
    scene.crossingDet u = 8 * u ^ 3 * MM7.reducedJacobian (scene.level.1, u ^ 2) := by
  obtain ⟨_, hcore, ht⟩ := (overDepth_iff scene u).mp hu
  have hneg : (-u) ^ 2 < 1 := by simpa using hcore
  have hm (v : ℝ) : deriv scene.mirror v = ((deriv scene.plane v).2, (deriv scene.plane v).1) :=
    ((LinearIsometryEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt v
      (hasDerivAt_plane scene v)).deriv
  rw [crossingDet, hm, hm, deriv_plane scene hcore, deriv_plane scene hneg, ht]
  have hsign := MM7Movie.crossing_det scene.level.1 u
  simp only [planarDet] at hsign ⊢
  linarith

/-- Actual signs of the three crossings used by the recut (F l.1272–1282). -/
theorem crossing_signs :
    0 < Scene.curl.crossingDet (1 / 4) ∧
    Scene.bigon.crossingDet (1 / 8) < 0 ∧
    0 < Scene.bigon.crossingDet (1 / 4) := by
  rw [crossingDet_eq .curl ((overDepths .curl _).2 rfl),
    crossingDet_eq .bigon ((overDepths .bigon _).2 (Or.inl rfl)),
    crossingDet_eq .bigon ((overDepths .bigon _).2 (Or.inr rfl))]
  norm_num [level, MM7.reducedJacobian]

end Scene


/-- The depth and incoming arrow at each checkerboard tab of the old positive curl.
The returning interval runs between the two tabs labelled `true`. -/
def firstTab : Bool ⊕ Bool → ℝ × Bool
  | .inl false => (-1 / 4, true)
  | .inl true => (-1 / 4, false)
  | .inr true => (1 / 4, true)
  | .inr false => (1 / 4, false)

/-- In the first scene, the relabelled three pieces of the returning arc.
The two cut positions are internal regular points of the same oriented branch. -/
def returningSubarc (c : Bool ⊕ Bool) : Set ℝ :=
  match c with
  | .inl true => ∅
  | .inl false => Set.Icc (-1 / 4) (-1 / 8)
  | .inr true => Set.Icc (-1 / 8) (1 / 8)
  | .inr false => Set.Icc (1 / 8) (1 / 4)

/-- MM.B's two subdivisions cover exactly the old returning arc, with the
new pieces inserted in order before the old label. This is equality of
subsets of the actual lifted scene, including both new seams. -/
theorem returning_subdivision :
    Scene.curl.arc '' Set.Icc (-1 / 4) (1 / 4) =
      Scene.curl.arc ''
        ((returningSubarc (MovieTool.MM7Recut.returningArcLabels (some none)) ∪
          returningSubarc (MovieTool.MM7Recut.returningArcLabels none)) ∪
          returningSubarc (MovieTool.MM7Recut.returningArcLabels (some (some true)))) := by
  change _ = Scene.curl.arc ''
    ((Set.Icc (-1 / 4) (-1 / 8) ∪ Set.Icc (-1 / 8) (1 / 8)) ∪ Set.Icc (1 / 8) (1 / 4))
  rw [Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
    Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]

/-- The outer positive crossing when the returning arc is cut again. -/
def outerTab : Bool ⊕ Bool → ℝ × Bool
  | .inl true => (-1 / 4, true)
  | .inl false => (-1 / 4, false)
  | .inr true => (1 / 4, true)
  | .inr false => (1 / 4, false)

/-- The inner negative crossing. Its retained end has the opposite arrow
assignment to that of the old positive curl. -/
def innerTab : Bool ⊕ Bool → ℝ × Bool
  | .inr false => (-1 / 8, true)
  | .inr true => (-1 / 8, false)
  | .inl true => (1 / 8, true)
  | .inl false => (1 / 8, false)

/-- Read a tab in tensor order, outer crossing followed by inner crossing. -/
def nestedTab (p : (Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)) : ℝ × Bool :=
  p.elim outerTab innerTab

/-- The three internal subarcs of the actual oriented level, in traversal order.
Each subarc starts with an outgoing blue arrow and ends with an incoming one. -/
def nestedSubarcs : List (((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)) ×
    ((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool))) :=
  [(.inl (.inl false), .inr (.inr false)),
   (.inr (.inr true), .inr (.inl true)),
   (.inr (.inl false), .inl (.inr true))]

/-- The two external blue ends and all internal connections meet the actual
crossings in increasing depth order. The middle subarc is the inner return. -/
theorem nested_depth_order :
    nestedSubarcs.map (fun (a, b) => (nestedTab a, nestedTab b)) =
      [((-1 / 4, false), (-1 / 8, true)),
       ((-1 / 8, false), (1 / 8, true)),
       ((1 / 8, false), (1 / 4, true))] ∧
    (-1 / 4 : ℝ) < -1 / 8 ∧ (-1 / 8 : ℝ) < 1 / 8 ∧ (1 / 8 : ℝ) < 1 / 4 := by
  norm_num [nestedSubarcs, nestedTab, outerTab, innerTab]

/-- Include an outgoing checkerboard tab in the tensor of the two crossings. -/
def outTab : Bool ⊕ Bool → (Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)
  | .inl i => .inl (.inl i)
  | .inr i => .inr (.inl i)

/-- Include an incoming checkerboard tab in the tensor of the two crossings. -/
def inTab : Bool ⊕ Bool → (Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)
  | .inl i => .inl (.inr i)
  | .inr i => .inr (.inr i)

/-- The bent R2 presentation glues exactly those three physical subarcs.
The inner return runs against checkerboard orientation. -/
theorem bent_gluing :
    nestedSubarcs =
      [(outTab (.inl false), inTab (FoamCat.bigonPerm (.inl false))),
       (inTab (FoamCat.bigonPerm (.inr true)), outTab (.inr true)),
       (outTab (.inr false), inTab (FoamCat.bigonPerm (.inr false)))] := by
  decide

/-- The retained cut gives the original two external blue arrows. -/
theorem bent_boundary :
    nestedTab (outTab (FoamCat.bigonEmb false)) = (-1 / 4, true) ∧
    nestedTab (inTab (FoamCat.bigonPerm (FoamCat.bigonEmb false))) = (1 / 4, false) := by
  norm_num [nestedTab, outTab, inTab, FoamCat.bigonEmb, FoamCat.bigonPerm, outerTab,
    Equiv.swap_apply_def]

/-- The nested curl cut system has the same internal connections. Its inner
return comes from closing the local negative curl before inserting it. -/
theorem nested_gluing :
    nestedSubarcs =
      [(outTab (.inl false), inTab (Sum.map id FoamCat.curlEmb
          (MovieTool.MM7Recut.secondPerm (.inl false)))),
       (inTab (.inr true), outTab (.inr true)),
       (outTab (.inr (FoamCat.curlEmb ())), inTab (Sum.map id FoamCat.curlEmb
          (MovieTool.MM7Recut.secondPerm (.inr ()))))] := rfl

/-- The oriented smoothing joins an incoming blue tab to an outgoing one at
both arcs. The Bool chooses the identity or swap of checkerboard cut labels. -/
def SmoothingFollowsBlue (tab : Bool ⊕ Bool → ℝ × Bool) (swap : Bool) : Prop :=
  ∀ b, (tab (.inl b)).2 ≠ (tab (.inr (if swap then !b else b))).2

/-- The oriented smoothings of the actual mirrored crossings. These are
respectively `twoArcs`, `swapArcs` and `twoArcs` in the frozen vocabulary. -/
theorem oriented_smoothing :
    (∀ s, SmoothingFollowsBlue firstTab s ↔ s = false) ∧
    (∀ s, SmoothingFollowsBlue outerTab s ↔ s = true) ∧
    (∀ s, SmoothingFollowsBlue innerTab s ↔ s = false) := by
  simp [SmoothingFollowsBlue, Bool.forall_bool, firstTab, outerTab, innerTab]

/-- The actual outer component's incoming blue end is at the checkerboard
outgoing point. The cyclic order starts at that point. -/
def boundary : DiagramBoundary Unit where
  count := 1
  order :=
    { toFun := fun p => p.elim (fun _ => 0) (fun _ => 1)
      invFun := fun i => if i = 0 then .inl () else .inr ()
      left_inv := by decide
      right_inv := by decide }
  out_even := by decide
  in_odd := by decide
  blueIn := fun p => p.elim (fun _ => true) (fun _ => false)
  blue_balanced := by decide

/-- The six exact expressions met by the GM.1 and MM.B endpoint comparison. -/
inductive Presentation
  | initial
  | firstCurl
  | secondSource
  | secondTarget
  | bigon
  | finalMatching
  deriving DecidableEq

namespace Presentation

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The algebraic expressions whose cut labels are read on the model levels. -/
def diagram : Presentation → Diagram P k Unit
  | .initial => ReidemeisterDiagram.positiveStrand
  | .firstCurl => ReidemeisterDiagram.positiveCurl
  | .secondSource => MovieTool.MM7Recut.secondExterior.plug ReidemeisterDiagram.negativeStrand
  | .secondTarget => MovieTool.MM7Recut.secondExterior.plug ReidemeisterDiagram.negativeCurl
  | .bigon => MovieTool.Bent.bigon false false
  | .finalMatching => (MovieTool.Bent.exterior false).plug ReidemeisterDiagram.r2Strands

/-- Erasing the cuts retains the same actual scene on each side of every recut. -/
def scene : Presentation → Scene
  | .initial | .finalMatching => .strand
  | .firstCurl | .secondSource => .curl
  | .secondTarget | .bigon => .bigon

/-- Every crossing is a self-crossing of the one actual oriented branch.
The integer argument is the normal framing relative to the chosen closure
reference for this arc. The correction compensates the self-writhe. -/
def decorated (p : Presentation) (framing : ℤ) : FramedDiagram P k boundary where
  diagram := p.diagram
  decoration :=
    { components := 1
      boundaryComponent := fun _ => 0
      boundary_shape := by
        intro i
        refine Or.inr ⟨.inl (), .inr (), rfl, rfl, ?_⟩
        intro p
        cases p <;> simp [Subsingleton.elim (0 : Fin 1) i]
      overComponent := fun _ => 0
      underComponent := fun _ => 0
      correction := fun _ => framing -
        ∑ j : Fin (diagram (P := P) (k := k) p).crossings,
          (Movie.Diagram.crossingSign (diagram (P := P) (k := k) p) j).value }

/-- The relative ledger has the prescribed total in every cut presentation. -/
theorem total (p : Presentation) (framing : ℤ) (i : Fin 1) :
    (p.decorated (P := P) (k := k) framing).ledger.total i = framing := by
  simp [FramedDiagram.ledger, FrameLedger.total, decorated, DiagramDecoration.selfWrithe,
    DiagramDecoration.crossingContribution, Subsingleton.elim (0 : Fin 1) i]

/-- Mirrored crossing signs in tensor order, read from the actual scene. -/
theorem signs (p : Presentation) :
    List.ofFn
      (Movie.Diagram.crossingSign (p.diagram (P := P) (k := k))) =
      match p.scene with
      | .strand => []
      | .curl => [.positive]
      | .bigon => [.positive, .negative] := by
  cases p <;> rfl

end Presentation

/-- The four recuts, including the two stationary crossingless recuts. -/
inductive Recut
  | e0 | e1 | e2 | e3
  deriving DecidableEq

namespace Recut

/-- The source expression of the geometric recut. -/
def source : Recut → Presentation
  | .e0 => .initial
  | .e1 => .firstCurl
  | .e2 => .secondTarget
  | .e3 => .finalMatching

/-- The target expression of the geometric recut. -/
def target : Recut → Presentation
  | .e0 => .initial
  | .e1 => .secondSource
  | .e2 => .bigon
  | .e3 => .initial

/-- The raw diagram offsets used on the source and target of each finite
cylinder. They are distinct from its geometric framing ledger. -/
def offsets : Recut → ℤ × ℤ
  | .e0 | .e2 => (0, 0)
  | .e1 => (0, 1)
  | .e3 => (1, 0)

/-- The same lifted arc realizes the two presentations of each recut. -/
theorem same_scene (r : Recut) : r.source.scene = r.target.scene := by
  cases r <;> rfl

/-- The stationary recuts preserve the one component, both end assignments,
and the ledger computed relative to the same geometric closure reference. -/
def framing {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (r : Recut) (ref : ℤ) :
    BlackboardTransport (r.source.decorated (P := P) (k := k) ref) (r.target.decorated ref) where
  component := Equiv.refl _
  boundary := fun _ => rfl
  writhe := fun _ => by cases r <;> rfl
  correction := fun _ => by cases r <;> rfl

open scoped Manifold ContDiff in
/-- The actual ambient path for these simultaneous choices of charts is stationary.
It is supported on the empty set and fixes both blue endpoint collars. -/
def path : TauCeti.Diffeotopy 𝓘(ℝ, HeightGraph.Ambient) ∞ HeightGraph.Ambient :=
  TauCeti.Diffeotopy.refl _ _ _

/-- The stationary recut preserves the actual arc and the full ordered normal
map everywhere. This includes the end collars and any unchanged exterior. -/
theorem path_geometry (r : Recut) (t : unitInterval) (u : ℝ) (z : HeightGraph.Ambient) :
    path (t, z) = z ∧ path (t, r.source.scene.arc u) = r.target.scene.arc u ∧
      HeightGraph.normal MM7.relativeHeight r.target.scene.level.1 (path (t, z)) =
        HeightGraph.normal MM7.relativeHeight r.source.scene.level.1 z := by
  simp [path, same_scene]

end Recut

end ExoticS4.Movie.MM7Endpoints
