import ExoticS4.Paper.Manifold.PlanarHandlebodyHelicalLoopClasses
import TauCeti.Topology.Path.Basic

/-! # Embedded continuous C7 helical cuffs

For X 1493–1496, the closed cap arcs and full wall paths have exactly
their prescribed junction intersections. This identifies the full
continuous circle maps as embeddings, before smoothing their joins.
-/

open Set Function Topology
open scoped unitInterval
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- A cap arc meets one of its own wall paths only at the prescribed
junction, with both original path parameters retained (X 1493–1496). -/
theorem capDrawingJunctionPath_eq_drawingWallPath {n : ℕ} (e : Pants.Edge n)
    (top right : Bool) (s t : I)
    (h : capDrawingJunctionPath top e s = drawingWallPath e right t) :
    s = (if right then 1 else 0) ∧ t = (if top then 1 else 0) := by
  have hc := (capGraph_eq_junctionWallHelix_iff top (drawingPath e s)
    (drawingEndpointWall e right) (drawingEndpointAngle e right) t).mp h
  exact ⟨(drawingPath_isClosedEmbedding e).injective
    ((Subtype.ext (hc.2.trans (drawingEndpoint_wallPoint e right).symm)).trans
      (drawingEndpoint_path e right)), hc.1⟩

private theorem path_ranges_inter_singleton {X : Type*} [TopologicalSpace X]
    {a b c : X} {p : Path a b} {q : Path b c}
    (h : ∀ s t, p s = q t → s = 1 ∧ t = 0) : range p ∩ range q = {b} := by
  ext x
  constructor
  case mp =>
    rintro ⟨⟨s, rfl⟩, t, ht⟩
    simpa only [(h s t ht.symm).1, p.target] using (mem_singleton b)
  case mpr =>
    rintro rfl
    exact ⟨⟨1, p.target⟩, ⟨0, q.source⟩⟩

/-- The first three pieces of the full cuff, from the lower left
junction to the lower right junction (X 1493–1496). -/
def drawingHelicalThreePath {n : ℕ} (e : Pants.Edge n) :=
  ((drawingWallPath e false).trans (capDrawingJunctionPath true e)).trans
    (drawingWallPath e true).symm

/-- Both cap arcs retain injectivity after expressing their endpoints
in the wall coordinates (X 1493–1496). -/
theorem capDrawingJunctionPath_injective {n : ℕ} (top : Bool) (e : Pants.Edge n) :
    Injective (capDrawingJunctionPath top e) :=
  (capDrawingPath_isClosedEmbedding top e).injective

/-- The first three pieces form an embedded arc (X 1493–1496). -/
theorem drawingHelicalThreePath_injective {n : ℕ} (e : Pants.Edge n) :
    Injective (drawingHelicalThreePath e) := by
  apply Path.injective_trans_trans
    (junctionWallHelix_isClosedEmbedding _ _).injective
    (capDrawingJunctionPath_injective true e)
    (Path.injective_symm_iff.mpr (junctionWallHelix_isClosedEmbedding _ _).injective)
  case hαβ =>
    exact path_ranges_inter_singleton fun s t h =>
      (capDrawingJunctionPath_eq_drawingWallPath e true false t s h.symm).symm
  case hβγ =>
    apply path_ranges_inter_singleton
    intro s t h
    simpa only [↓reduceIte, unitInterval.symm_eq_one] using
      capDrawingJunctionPath_eq_drawingWallPath e true true s (σ t) h
  case hαγ =>
    simpa only [Path.symm_range] using
      drawingWallPaths_disjoint n (i := (e, false)) (j := (e, true)) (by simp)

/-- The three-piece arc meets the lower cap arc only at the two
lower junctions (X 1493–1496). -/
theorem drawingHelicalThreePath_eq_lower {n : ℕ} (e : Pants.Edge n) (s t : I)
    (h : drawingHelicalThreePath e s = capDrawingJunctionPath false e t) :
    drawingHelicalThreePath e s =
        wallJunction (drawingEndpointWall e false) false (drawingEndpointAngle e false) ∨
      drawingHelicalThreePath e s =
        wallJunction (drawingEndpointWall e true) false (drawingEndpointAngle e true) := by
  have hx := mem_range_self (f := drawingHelicalThreePath e) s
  simp only [drawingHelicalThreePath, Path.trans_range] at hx
  rcases hx with (⟨r, hr⟩ | ⟨r, hr⟩) | ⟨r, hr⟩
  case inl.inl =>
    exact Or.inl (hr.symm.trans ((congrArg (drawingWallPath e false)
      (capDrawingJunctionPath_eq_drawingWallPath e false false t r
        (h.symm.trans hr.symm)).2).trans (drawingWallPath e false).source))
  case inl.inr =>
    exact False.elim ((disjoint_left.mp (capDrawingPaths_opposite_disjoint e e))
      ⟨r, hr⟩ ⟨t, h.symm⟩)
  case inr =>
    exact Or.inr (hr.symm.trans ((congrArg (drawingWallPath e true)
      (capDrawingJunctionPath_eq_drawingWallPath e false true t (σ r)
        (h.symm.trans hr.symm)).2).trans (drawingWallPath e true).source))

private theorem trans_loop_eq {X : Type*} [TopologicalSpace X]
    {a b : X} {p : Path a b} {q : Path b a}
    (hp : Injective p) (hq : Injective q)
    (hm : ∀ s t, p s = q t → (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    {s t : I} (h : p.trans q s = p.trans q t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  simp only [Path.trans_apply] at h
  split_ifs at h with hs ht ht
  · exact Or.inl (Subtype.ext (by linarith [congrArg Subtype.val (hp h)]))
  · have h' := hm _ _ h
    simp only [Subtype.ext_iff, Set.Icc.coe_zero, Set.Icc.coe_one] at h'
    rcases h' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact Or.inr (Or.inl ⟨Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith),
        Subtype.ext (by simp only [Set.Icc.coe_one]; linarith)⟩)
    · exact False.elim (ht (by linarith))
  · have h' := hm _ _ h.symm
    simp only [Subtype.ext_iff, Set.Icc.coe_zero, Set.Icc.coe_one] at h'
    rcases h' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact Or.inr (Or.inr ⟨Subtype.ext (by simp only [Set.Icc.coe_one]; linarith),
        Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith)⟩)
    · exact False.elim (hs (by linarith))
  · exact Or.inl (Subtype.ext (by linarith [congrArg Subtype.val (hq h)]))

private theorem toCircle_injective_of_two_arcs {X : Type*} [TopologicalSpace X]
    {a b : X} {p : Path a b} {q : Path b a}
    (hp : Injective p) (hq : Injective q)
    (hm : ∀ s t, p s = q t → (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    Injective (p.trans q).toCircle := by
  intro u v h
  obtain ⟨s, rfl⟩ := TauCeti.unitToCircle_surjective u
  obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective v
  rcases trans_loop_eq hp hq hm (by simpa only [Path.toCircle_unitToCircle] using h) with
    rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Every whole continuous helical circle map is injective, including
all four junctions (X 1493–1496). -/
theorem drawingHelicalCircle_injective {n : ℕ} (e : Pants.Edge n) :
    Injective (drawingHelicalCircle e) := by
  change Injective ((drawingHelicalThreePath e).trans
    (capDrawingJunctionPath false e).symm).toCircle
  apply toCircle_injective_of_two_arcs (drawingHelicalThreePath_injective e)
    (Path.injective_symm_iff.mpr (capDrawingJunctionPath_injective false e))
  intro s t h
  rcases drawingHelicalThreePath_eq_lower e s (σ t) h with ha | hb
  case inl =>
    exact Or.inl ⟨(drawingHelicalThreePath_injective e)
      (ha.trans (drawingHelicalThreePath e).source.symm),
      (Path.injective_symm_iff.mpr (capDrawingJunctionPath_injective false e))
        (h.symm.trans (ha.trans (capDrawingJunctionPath false e).symm.target.symm))⟩
  case inr =>
    exact Or.inr ⟨(drawingHelicalThreePath_injective e)
      (hb.trans (drawingHelicalThreePath e).target.symm),
      (Path.injective_symm_iff.mpr (capDrawingJunctionPath_injective false e))
        (h.symm.trans (hb.trans (capDrawingJunctionPath false e).symm.source.symm))⟩

/-- The full continuous helical cuffs are closed embedded circles on
the actual smooth solid boundary. Smooth annular coordinates remain a
separate construction (X 1493–1496). -/
theorem drawingHelicalCircle_isClosedEmbedding {n : ℕ} (e : Pants.Edge n) :
    IsClosedEmbedding (drawingHelicalCircle e) :=
  (drawingHelicalCircle e).continuous.isClosedEmbedding (drawingHelicalCircle_injective e)

end ExoticS4.KnotBar.PlanarHandlebody
