module

public import ExoticS4.Lib.Gluing.SweepGeometry
public import ExoticS4.Paper.PageEstimate.MarkedHom

/-! # Placed page labels and their geometric node intersections -/

@[expose] public noncomputable section

namespace ExoticS4.PageCalculation

open Set
open scoped Manifold ContDiff

/-- A planar four-holed page with an outer boundary and three disjoint inner boundaries
(X l.6764–6772). The choice of page coordinates precedes all link presentations. -/
structure FourHoledPage where
  /-- Center of the outer disk. -/
  center : E2
  /-- Radius of the outer disk. -/
  radius : ℝ
  /-- Centers of the three inner disks. -/
  hole : Fin 3 → E2
  /-- Radii of the three inner disks. -/
  holeRadius : Fin 3 → ℝ
  holeRadius_pos : ∀ i, 0 < holeRadius i
  hole_inside : ∀ i, Metric.closedBall (hole i) (holeRadius i) ⊆ Metric.ball center radius
  hole_disjoint : Pairwise fun i j =>
    Disjoint (Metric.closedBall (hole i) (holeRadius i)) (Metric.closedBall (hole j) (holeRadius j))

/-- The page, including all four boundary circles. -/
def FourHoledPage.carrier (P : FourHoledPage) : Set E2 :=
  Metric.closedBall P.center P.radius \ ⋃ i, Metric.ball (P.hole i) (P.holeRadius i)

/-- The two placements in the sewn face and the fixed separating tori of the two cable regions
(X l.6773–6783, l.6886–6887). Identifying these inputs with the marked paper exterior is part
of the geometric construction. -/
structure PlacedPages (M : Type) [TopologicalSpace M] (T : ThomModel) where
  /-- Common four-holed page before placement. -/
  page : FourHoledPage
  /-- B and C page embeddings, respectively. -/
  place : Fin 2 → page.carrier ↪ M
  place_embedding : ∀ i, Topology.IsEmbedding (place i)
  place_disjoint : Disjoint (range (place 0)) (range (place 1))
  /-- Torus collars in the same ambient exterior as the placed links. -/
  collars : SweepGeometry M T
  /-- Indices of the two prescribed nodes among these collars. -/
  node : Fin 2 ↪ Fin collars.numCuts
  /-- The simple node circle on each page before cutting the mapping torus. -/
  nodeCurve : Fin 2 → Circle ↪ page.carrier
  nodeCurve_embedding : ∀ i, Topology.IsEmbedding (nodeCurve i)
  node_on_page : ∀ i, range (nodeCurve i) = place i ⁻¹' collars.slice (node i) 0
  node_clear : ∀ i j, i ≠ j → Disjoint (collars.slice (node i) 0) (range (place j))

namespace PlacedPages

variable {M : Type} [TopologicalSpace M] {T : ThomModel} (P : PlacedPages M T)

/-- A pair of planar parallel presentations, in the actual placed pages. The transverse
framed presentation of their union includes its complete integral lift (X l.6833–6839). -/
structure PairPresentation where
  /-- The curves of each parallel presentation in page coordinates. -/
  curve : Fin 2 → Set P.page.carrier
  /-- The framed, transverse union of the placed curves with its Thom lift. -/
  framed : P.collars.AdaptedPresentation
  carrier_eq : framed.surface.carrier = ⋃ i, P.place i '' curve i

variable {P}

/-- The actual intersections with the chosen node torus. Every point belongs to the designated
page, since the other page is disjoint from this node (X l.6756–6758, l.7153–7155). -/
def PairPresentation.feet (p : P.PairPresentation) (i : Fin 2) : Set M :=
  p.framed.surface.carrier ∩ P.collars.slice (P.node i) 0

/-- Transversality gives finitely many actual node intersections (X l.6931–6933). -/
theorem PairPresentation.finite_feet (p : P.PairPresentation) (i : Fin 2) :
    Finite (p.feet i) := by
  simpa only [PairPresentation.feet, p.framed.carrier_eq, iUnion_inter,
    SweepGeometry.LiftedPresentation.configuration] using
    (finite_coe_iff.mpr (finite_iUnion fun j =>
      finite_coe_iff.mp ((p.framed.transverse (P.node i)) j).1) :
      Finite (⋃ j, p.framed.toLiftedPresentation.configuration (P.collars.slice (P.node i) 0) j))

/-- The geometric count at one of the transverse node cuts (X l.7153–7155). -/
def PairPresentation.width (p : P.PairPresentation) (i : Fin 2) : ℕ :=
  Nat.card (p.feet i)

/-- A motion of one parallel family in the page relative to its four boundary circles. -/
def PairPresentation.IsotopicAt (p q : P.PairPresentation) (i : Fin 2) : Prop :=
  ∃ Φ : TauCeti.Diffeotopy (𝓡 2) ∞ E2,
    (∀ t x, x ∉ interior P.page.carrier → Φ (t, x) = x) ∧
    (fun x => Φ (1, x)) '' (Subtype.val '' p.curve i) = Subtype.val '' q.curve i

/-- Minimal position among transverse parallel presentations on the same page
(X l.7153–7155, l.7492–7499). The minimization compares actual page isotopies. -/
def PairPresentation.Minimal (p : P.PairPresentation) : Prop :=
  ∀ (i) (q : P.PairPresentation), p.IsotopicAt q i → p.width i ≤ q.width i

/-- Geometric intersection counts for a pair of placed parallel presentations. -/
def PairPresentation.nodeInt (p : P.PairPresentation) : ℕ × ℕ :=
  (p.width 0, p.width 1)

/-- Nonempty geometric intersections force a positive count at a finite cut. -/
theorem PairPresentation.width_pos_iff (p : P.PairPresentation) (i : Fin 2) :
    0 < p.width i ↔ (p.feet i).Nonempty :=
  ⟨fun h => nonempty_coe_sort.mp (Nat.card_pos_iff.mp h).1,
    fun h => Nat.card_pos_iff.mpr ⟨nonempty_coe_sort.mpr h, p.finite_feet i⟩⟩

end PlacedPages

variable {k : Type} [Field k] {R : DGCat k}

/-- The source-localized, reflected reading of (11.3), X l.6784–6792 and l.6833–6839.
The collars of the three exterior tori belong to the full space. The link is supported in its
interior, but its Thom lift and its reading are on the full exterior. The identification with
the paper's marked exterior and the localization functor are construction inputs. -/
structure PageTestGeometry (R : DGCat k) (pt : R.Obj) where
  /-- The reflected exterior with its three boundary tori. -/
  Exterior : Type
  [exteriorTopology : TopologicalSpace Exterior]
  /-- Its open interior, where the page embeddings and their node cuts are read. -/
  inside : Set Exterior
  inside_open : IsOpen inside
  /-- The Thom model for lifts on the exterior. -/
  thom : ThomModel
  /-- The B and C page placements in the interior. -/
  pages : PlacedPages inside thom
  /-- The reflected dg model in which the ordinary source fractions act. -/
  C : DGCat k
  /-- The reading of a framed link with its entire exterior lift. -/
  read : (s : SurfaceData Exterior) → FramedLift thom s → C.Obj
  /-- The action of the localized vacuum at the source of (11.3), after reflection. -/
  vacuum : R.DGFunctor C
  vacuum_mark : vacuum.obj pt = read (.empty Exterior) (FramedLift.empty thom rfl)

attribute [instance] PageTestGeometry.exteriorTopology

namespace PageTestGeometry

variable {pt : R.Obj} (G : PageTestGeometry R pt)

/-- A simple label is read on the actual lifted parallel presentation used for its count.
The supplied dg retraction is the simple summand of that parallel power (X l.6833–6839,
l.7153–7155). Identifying the retraction with the highest-weight summand is a separate
geometric construction input. -/
structure Label where
  /-- The actual pair of placed parallel powers in the interior. -/
  presentation : G.pages.PairPresentation
  minimal : presentation.Minimal
  /-- The same framed link, as a link in the full exterior. -/
  link : SurfaceData G.Exterior
  link_inside : link.carrier ⊆ G.inside
  link_surface : link.pullback Subtype.val = presentation.framed.surface
  /-- The full exterior lift, including the restriction on the exterior collars. -/
  lift : FramedLift G.thom link
  lift_inside : HEq (lift.pullback ⟨(Subtype.val : G.inside → G.Exterior), continuous_subtypeVal⟩)
    presentation.framed.lift
  /-- The selected simple summand in the source-localized model. -/
  simple : G.C.Obj
  /-- Inclusion into the placed parallel power. -/
  incl : (G.C.Hom simple (G.read link lift)).V
  /-- Projection from the placed parallel power. -/
  proj : (G.C.Hom (G.read link lift) simple).V
  incl_closed : (G.C.Hom simple (G.read link lift)).d incl = 0
  proj_closed : (G.C.Hom (G.read link lift) simple).d proj = 0
  incl_deg : incl ∈ (G.C.Hom simple (G.read link lift)).deg 0 0
  proj_deg : proj ∈ (G.C.Hom (G.read link lift) simple).deg 0 0
  split : G.C.compL simple (G.read link lift) simple proj incl = G.C.id simple

/-- The count is read on the same placed parallel powers used for the simple Hom. -/
abbrev nodeInt (l : G.Label) : ℕ × ℕ := l.presentation.nodeInt

/-- The simple test in (11.3), with its source vacuum action. -/
abbrev test (l : G.Label) : R.LeftModule := vacuumHom G.vacuum l.simple

end PageTestGeometry

end ExoticS4.PageCalculation
