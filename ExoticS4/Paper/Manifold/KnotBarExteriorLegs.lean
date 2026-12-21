import ExoticS4.Paper.Manifold.KnotBarTruncatedPantsRegions

/-!
# Actual annulus boundary circles on the C7 triangle regions

Each original triangle side selects the correct boundary circle of its
edge annulus. These are whole embedded circles on the actual boundary,
with the incidence of X 1493–1496. Positive peripheral orientations and
the comparison with a standard smooth pants parametrization are separate.
-/

open AbstractSimplicialComplex Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- The complete annular boundary circle belonging to an original
triangle leg; this does not yet choose its positive orientation
(X 1493–1496). -/
def exteriorTriangleLeg {n : ℕ} (P : Face n) (r : Fin 3) (a : RectangularCircle.Rim) :
    frontier (closedFacePrismUnion n) :=
  exteriorMeridianAnnulus (pants P r) (a, meridianAnnulusEnd (edgeLinkSide P r))

/-- Continuity of every whole leg circle (X 1493–1496). -/
theorem continuous_exteriorTriangleLeg {n : ℕ} (P : Face n) (r : Fin 3) :
    Continuous (exteriorTriangleLeg P r) :=
  (continuous_exteriorMeridianAnnulus _).comp (continuous_id.prodMk continuous_const)

/-- Every leg is a closed embedded whole circle on the actual boundary
(X 1493–1496). -/
theorem isClosedEmbedding_exteriorTriangleLeg {n : ℕ} (P : Face n) (r : Fin 3) :
    IsClosedEmbedding (exteriorTriangleLeg P r) :=
  (continuous_exteriorTriangleLeg P r).isClosedEmbedding fun a b h =>
    (Prod.mk.inj (@exteriorMeridianAnnulus_injective n (pants P r)
      (a, meridianAnnulusEnd (edgeLinkSide P r))
      (b, meridianAnnulusEnd (edgeLinkSide P r)) h)).1

/-- All four sides of a strip perimeter have a cap or face-disk
boundary equality (X 1489–1496). -/
theorem meridianAnnulusPoint_boundary_condition {n : ℕ} (e : Edge n) (s r t : I)
    (h : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) :
    t = 0 ∨ t = 1 ∨ ∃ v : Vertex n, (meridianAnnulusPoint e s r).val v = 3 / 4 :=
  h.elim (fun hs => Or.inr (Or.inr ⟨(edge e).1, (meridianAnnulusPoint_fst e s r).trans
    (hs.symm ▸ meridianFirstWeight_zero r)⟩))
    (fun h => h.elim (fun hs => Or.inr (Or.inr ⟨(edge e).2, (meridianAnnulusPoint_snd e s r).trans
      (hs.symm ▸ meridianSecondWeight_one r)⟩))
      (fun ht => ht.elim Or.inl (fun ht => Or.inr (Or.inl ht))))

/-- The entire leg lies in the original triangle's closed central
double-hexagon region, not just in its ambient sphere (X 1493–1496). -/
theorem exteriorTriangleLeg_mem_region {n : ℕ} (P : Face n) (r : Fin 3)
    (a : RectangularCircle.Rim) :
    exteriorTriangleLeg P r a ∈ range (trimmedTriangleBoundaryParam P) := by
  let e := pants P r
  let b := edgeLinkSide P r
  let s := (RectangularCircle.coord a).1
  let t := (RectangularCircle.coord a).2
  let x := meridianAnnulusPoint e s (meridianAnnulusEnd b)
  have hf : P = edgeLinkFace e b := edgeLinkSide_face P r
  have hx : x ∈ trimmedTriangle P :=
    ⟨⟨Eq.mpr (congrArg (fun Q => x.val.support ⊆ faceVertices Q) hf)
      (meridianAnnulusPoint_end_support e s b), meridianAnnulusPoint_le e s _⟩,
      fun v hv => meridianAnnulusPoint_end_lower e s b v
        (Eq.mp (congrArg (fun Q => v ∈ faceVertices Q) hf) hv)⟩
  exact ⟨⟨(⟨x, hx⟩, t), meridianAnnulusPoint_boundary_condition e s _ t
    (RectangularCircle.coord_boundary a)⟩, rfl⟩

/-- The three original legs of each triangle are disjoint, including
their endpoints and corners (X 1493–1496). -/
theorem pairwise_disjoint_exteriorTriangleLeg {n : ℕ} (P : Face n) :
    Pairwise (fun r s : Fin 3 => Disjoint (range (exteriorTriangleLeg P r))
      (range (exteriorTriangleLeg P s))) := by
  intro r s hrs
  apply (pairwise_disjoint_exteriorMeridianAnnulus n ((pants_injective P).ne hrs)).mono
  · exact fun _ ⟨a, ha⟩ => ⟨(a, meridianAnnulusEnd (edgeLinkSide P r)), ha⟩
  · exact fun _ ⟨a, ha⟩ => ⟨(a, meridianAnnulusEnd (edgeLinkSide P s)), ha⟩

/-- Every annulus boundary circle is exactly one of the original
triangle leg parametrizations, on its correct geometric side
(X 1493–1496). -/
theorem exteriorMeridianAnnulusEnd_exists_leg (n : ℕ) (e : Edge n) (b : Bool) :
    ∃ (P : Face n) (r : Fin 3), ∀ a : RectangularCircle.Rim,
      exteriorTriangleLeg P r a = exteriorMeridianAnnulus e (a, meridianAnnulusEnd b) :=
  let ⟨⟨P, r⟩, h⟩ := (edgeLinkSideEquiv n).surjective (e, b)
  let he : pants P r = e := congrArg Prod.fst h
  let hb : edgeLinkSide P r = b := congrArg Prod.snd h
  ⟨P, r, fun _ => by simp only [exteriorTriangleLeg, he, hb]⟩

end ExoticS4.KnotBar.Pants
