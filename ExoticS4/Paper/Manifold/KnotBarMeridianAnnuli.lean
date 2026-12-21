import ExoticS4.Paper.Manifold.KnotBarMeridianAnnulusCoordinates

/-!
# All meridian annuli on the actual compact C7 exterior boundary

The transverse strips on the two actual incident triangles give one
closed embedded annulus per edge at X 1489–1496. The annuli are pairwise
disjoint, and their central circles are the original rectangular edge
meridians. Smooth rounding is not inferred from the sphere homeomorphism.
-/

open AbstractSimplicialComplex Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- Every rectangular strip perimeter lies on the actual frontier,
throughout both transverse triangles (X 1489–1496). -/
theorem meridianAnnulusPoint_mem_frontier {n : ℕ} (e : Edge n) (s r t : I)
    (h : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) :
    sphereBand (originalSphereHomeomorph n (meridianAnnulusPoint e s r), facePrismTime t) ∈
      frontier (closedFacePrismUnion n) :=
  let ⟨P, hP⟩ := exists_triangle_support (meridianAnnulusPoint e s r)
  truncatedTriangle_mem_frontier P
    ⟨meridianAnnulusPoint e s r, hP, meridianAnnulusPoint_le e s r⟩ t
    (h.elim (fun hs => Or.inr (Or.inr ⟨(edge e).1, (meridianAnnulusPoint_fst e s r).trans
      (hs.symm ▸ meridianFirstWeight_zero r)⟩))
      (fun h => h.elim (fun hs => Or.inr (Or.inr ⟨(edge e).2, (meridianAnnulusPoint_snd e s r).trans
        (hs.symm ▸ meridianSecondWeight_one r)⟩))
        (fun ht => ht.elim Or.inl (fun ht => Or.inr (Or.inl ht)))))

/-- The complete actual boundary annulus around each edge meridian
(X 1489–1496). -/
def exteriorMeridianAnnulus {n : ℕ} (e : Edge n) (p : RectangularCircle.Rim × I) :
    frontier (closedFacePrismUnion n) :=
  ⟨sphereBand (originalSphereHomeomorph n
      (meridianAnnulusPoint e (RectangularCircle.coord p.1).1 p.2),
        facePrismTime (RectangularCircle.coord p.1).2),
    meridianAnnulusPoint_mem_frontier e _ _ _ (RectangularCircle.coord_boundary p.1)⟩

/-- Continuity through the original edge and all rectangular corners
(X 1489–1496). -/
theorem continuous_exteriorMeridianAnnulus {n : ℕ} (e : Edge n) :
    Continuous (exteriorMeridianAnnulus e) :=
  (continuous_sphereBand.comp
    (((originalSphereHomeomorph n).continuous.comp
      ((continuous_meridianAnnulusPoint e).comp
        ((continuous_fst.comp (RectangularCircle.continuous_coord.comp continuous_fst)).prodMk
          continuous_snd))).prodMk
      (continuous_facePrismTime.comp
        (continuous_snd.comp
          (RectangularCircle.continuous_coord.comp continuous_fst))))).subtype_mk _

/-- The whole annulus retains its circle and transverse interval
parameters (X 1489–1496). -/
theorem exteriorMeridianAnnulus_injective {n : ℕ} (e : Edge n) :
    Function.Injective (exteriorMeridianAnnulus e) := by
  intro p q h
  have hc := (sphereBand_eq_iff _ _).mp (congrArg Subtype.val h)
  have hp : meridianAnnulusPoint e (RectangularCircle.coord p.1).1 p.2 =
      meridianAnnulusPoint e (RectangularCircle.coord q.1).1 q.2 :=
    (originalSphereHomeomorph n).injective
      (hc.2 (facePrismTime_ne_zero (RectangularCircle.coord p.1).2)
        (facePrismTime_ne_one (RectangularCircle.coord p.1).2))
  have hs := @meridianAnnulusPoint_injective n e
    ((RectangularCircle.coord p.1).1, p.2) ((RectangularCircle.coord q.1).1, q.2) hp
  have hs1 := congrArg (fun z : I × I => z.1) hs
  have hs2 := congrArg (fun z : I × I => z.2) hs
  exact Prod.ext (RectangularCircle.coord_injective
      (Prod.ext hs1 (facePrismTime_injective hc.1))) hs2

/-- Every entire meridian annulus is closed embedded on the actual
exterior boundary (X 1489–1496). -/
theorem isClosedEmbedding_exteriorMeridianAnnulus {n : ℕ} (e : Edge n) :
    IsClosedEmbedding (exteriorMeridianAnnulus e) :=
  (continuous_exteriorMeridianAnnulus e).isClosedEmbedding (exteriorMeridianAnnulus_injective e)

/-- Different original edges cannot have the same sphere point in their
transverse strips (X 1489–1496). -/
theorem meridianAnnulusPoint_edge_eq {n : ℕ} (e f : Edge n) (s r u v : I)
    (h : meridianAnnulusPoint e s r = meridianAnnulusPoint f u v) : e = f :=
  edgeVertices_injective n (Finset.ext fun w =>
    (meridianAnnulusPoint_dominant_iff e s r w).symm.trans
      ((show (1 / 8 < (meridianAnnulusPoint e s r).val w) ↔
        (1 / 8 < (meridianAnnulusPoint f u v).val w) by rw [h]).trans
          (meridianAnnulusPoint_dominant_iff f u v w)))

/-- The whole closed annuli, including both boundary circles, are
pairwise disjoint on the actual exterior boundary (X 1489–1496). -/
theorem pairwise_disjoint_exteriorMeridianAnnulus (n : ℕ) :
    Pairwise (fun e f : Edge n =>
      Disjoint (range (exteriorMeridianAnnulus e)) (range (exteriorMeridianAnnulus f))) := by
  intro e f hef
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, ha⟩ ⟨b, hb⟩
  exact let hc := (sphereBand_eq_iff _ _).mp (congrArg Subtype.val (ha.trans hb.symm))
    hef (meridianAnnulusPoint_edge_eq e f _ _ _ _ ((originalSphereHomeomorph n).injective
      (hc.2 (facePrismTime_ne_zero (RectangularCircle.coord a.1).2)
        (facePrismTime_ne_one (RectangularCircle.coord a.1).2))))

/-- The central circle of each actual annulus is exactly the already
constructed edge meridian, pointwise (X 1489–1496). -/
theorem exteriorMeridianAnnulus_middle {n : ℕ} (e : Edge n) (a : RectangularCircle.Rim) :
    exteriorMeridianAnnulus e (a, meridianMiddle) = exteriorMeridianCuff e a := by
  exact Subtype.ext (congrArg sphereBand (Prod.ext
    (congrArg (originalSphereHomeomorph n) (meridianAnnulusPoint_middle e _)) rfl))

/-- Conventional indices for all `3g−3` actual meridian annuli
(X 1489–1496). -/
def indexedExteriorMeridianAnnulus (n : ℕ) (r : Fin (3 * genus n - 3)) :
    RectangularCircle.Rim × I → frontier (closedFacePrismUnion n) :=
  exteriorMeridianAnnulus ((edgeEquiv n).symm r)

/-- Each conventionally indexed whole annulus is closed embedded
(X 1489–1496). -/
theorem isClosedEmbedding_indexedExteriorMeridianAnnulus (n : ℕ)
    (r : Fin (3 * genus n - 3)) : IsClosedEmbedding (indexedExteriorMeridianAnnulus n r) :=
  isClosedEmbedding_exteriorMeridianAnnulus _

/-- Reindexing retains pairwise disjointness of the entire annuli
(X 1489–1496). -/
theorem pairwise_disjoint_indexedExteriorMeridianAnnulus (n : ℕ) :
    Pairwise (fun r s : Fin (3 * genus n - 3) =>
      Disjoint (range (indexedExteriorMeridianAnnulus n r))
        (range (indexedExteriorMeridianAnnulus n s))) :=
  fun _ _ h => pairwise_disjoint_exteriorMeridianAnnulus n ((edgeEquiv n).symm.injective.ne h)

end ExoticS4.KnotBar.Pants
