import ExoticS4.Paper.Manifold.KnotBarFacePrismHandles
import TauCeti.GroupTheory.FreeGroup.Hopfian
import ExoticS4.Paper.Manifold.KnotBarSolidSphereComparison

/-!
# The face-zero basis of the compact C7 exterior

Closed handles give the actual compact exterior a free group with one
generator per nonreference face. Its point inclusion into the open graph
complement is surjective on fundamental groups because it preserves every
original face path. Hopficity of finite-rank free groups then proves that
this actual inclusion is an isomorphism. Consequently the original face
crossings relative to face zero are a basis in the compact exterior itself
(X 1493–1496). No boundary diffeomorphism or meridian pants is inferred.
-/

open TauCeti Set Topology
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.KnotBar.Pants

/-- The actual compact-exterior face crossing relative to face zero
(X 1493–1496). -/
def exteriorPrismVertexLoop {n : ℕ} (v : Vertex n) :
    Loops (closedFacePrismUnion n) (closedFacePrismNorth n) :=
  toLoop (Path.Homotopic.Quotient.mk (closedFacePrismFacePath v) ▷
    (Path.Homotopic.Quotient.mk (closedFacePrismFacePath (n := n) (.inl 0))).symm)

/-- The reference loop is trivial by cancellation of the whole face-zero
path with its reverse (X 1494–1495). -/
@[simp] theorem exteriorPrismVertexLoop_zero (n : ℕ) :
    exteriorPrismVertexLoop (n := n) (.inl 0) = 1 := by
  simp [exteriorPrismVertexLoop]

/-- The homomorphism induced by the actual point inclusion of the compact
exterior into the open graph complement (X 1493–1496). -/
def exteriorPrismInclusionHom (n : ℕ) :
    Loops (closedFacePrismUnion n) (closedFacePrismNorth n) →*
      Loops (SphereGraphComplement n) (graphComplementNorth n) :=
  mapLoops ⟨closedFacePrismInclusion n, continuous_closedFacePrismInclusion n⟩
    (closedFacePrismNorth n)

/-- The actual point inclusion carries each compact face-zero loop to the
original graph-complement loop (X 1493–1496). -/
@[simp] theorem exteriorPrismInclusionHom_vertexLoop {n : ℕ} (v : Vertex n) :
    exteriorPrismInclusionHom n (exteriorPrismVertexLoop v) = graphComplementVertexLoop v := by
  apply toPathClass_injective
  simp only [exteriorPrismInclusionHom, mapLoops, toPathClass_mapBasedLoops]
  erw [rev_refl, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]
  simp only [exteriorPrismVertexLoop, graphComplementVertexLoop, toPathClass_toLoop,
    map_trans, map_rev, ← Path.Homotopic.Quotient.mk_map, closedFacePrismFacePath_map]

/-- The actual inclusion is surjective on fundamental groups: every
original graph-complement free generator already lies in the compact
exterior (X 1493–1496). -/
theorem exteriorPrismInclusionHom_surjective (n : ℕ) :
    Function.Surjective (exteriorPrismInclusionHom n) := by
  obtain ⟨e, he⟩ := exists_graphComplementFreeBasis n
  let F := FreeGroup.lift (fun v : {v : Vertex n // v ≠ .inl 0} => exteriorPrismVertexLoop v.val)
  have hF : (exteriorPrismInclusionHom n).comp F = e.toMonoidHom := by
    exact FreeGroup.ext_hom _ _ fun v => by simpa only [MonoidHom.comp_apply,
      F, MulEquiv.coe_toMonoidHom, FreeGroup.lift_apply_of,
      exteriorPrismInclusionHom_vertexLoop] using (he v).symm
  exact fun y => (e.surjective y).elim fun w hw =>
    ⟨F w, (DFunLike.congr_fun hF w).trans hw⟩

/-- The actual inclusion is injective on fundamental groups. Closed
handles and the graph complement have the same finite free rank, so
Hopficity applies to the already proved surjection (X 1493–1496). -/
theorem exteriorPrismInclusionHom_injective (n : ℕ) :
    Function.Injective (exteriorPrismInclusionHom n) := by
  obtain ⟨e, _⟩ := exists_exteriorPrismFreeBasis_dual n
  obtain ⟨b, _⟩ := exists_graphComplementFreeBasis n
  have hi : Function.Injective ((exteriorPrismInclusionHom n).comp e.toMonoidHom) :=
    (FreeGroupBasis.ofRepr b.symm).injective_of_surjective_of_card_le
      ((exteriorPrismInclusionHom_surjective n).comp e.surjective) le_rfl
  exact fun x y hxy => e.symm.injective (hi (a₁ := e.symm x) (a₂ := e.symm y)
    (by simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply] using hxy))

/-- The based-group isomorphism induced by the actual point inclusion
(X 1493–1496). Its underlying map is the inclusion-induced homomorphism. -/
def exteriorPrismInclusionGroupEquiv (n : ℕ) :
    Loops (closedFacePrismUnion n) (closedFacePrismNorth n) ≃*
      Loops (SphereGraphComplement n) (graphComplementNorth n) :=
  MulEquiv.ofBijective (exteriorPrismInclusionHom n)
    ⟨exteriorPrismInclusionHom_injective n, exteriorPrismInclusionHom_surjective n⟩

/-- The original complete face paths relative to face zero are a free
basis of the compact exterior itself (X 1493–1496). -/
theorem exists_exteriorPrismFreeBasis (n : ℕ) :
    ∃ e : FreeGroup {v : Vertex n // v ≠ .inl 0} ≃*
        Loops (closedFacePrismUnion n) (closedFacePrismNorth n),
      ∀ v, e (FreeGroup.of v) = exteriorPrismVertexLoop v.val := by
  obtain ⟨e, he⟩ := exists_graphComplementFreeBasis n
  refine ⟨e.trans (exteriorPrismInclusionGroupEquiv n).symm, fun v => ?_⟩
  exact (exteriorPrismInclusionGroupEquiv n).injective
    (((exteriorPrismInclusionGroupEquiv n).apply_symm_apply _).trans
      ((he v).trans (exteriorPrismInclusionHom_vertexLoop v.val).symm))

/-- The compact exterior basis with the original C7 labels, including
all reserved basis positions (X 1493–1504). -/
def exteriorPrismFreeBasis (n : ℕ) : FreeGroup (BasisLabel n) ≃*
    Loops (closedFacePrismUnion n) (closedFacePrismNorth n) :=
  (FreeGroup.freeGroupCongr (basisVertexEquiv n)).trans
    (Classical.choose (exists_exteriorPrismFreeBasis n))

/-- Each labelled generator is the original complete compact face path
returned along the original face-zero path (X 1493–1496). -/
@[simp] theorem exteriorPrismFreeBasis_of {n : ℕ} (j : BasisLabel n) :
    exteriorPrismFreeBasis n (FreeGroup.of j) = exteriorPrismVertexLoop (basisVertex j) := by
  change (Classical.choose (exists_exteriorPrismFreeBasis n))
    (FreeGroup.map (basisVertexEquiv n) (FreeGroup.of j)) = _
  simpa only [FreeGroup.map.of, basisVertex] using
    Classical.choose_spec (exists_exteriorPrismFreeBasis n) ((basisVertexEquiv n) j)

/-- The actual point inclusion preserves the complete labelled basis,
not only the abstract free-group rank (X 1493–1496). -/
theorem exteriorPrismInclusionGroupEquiv_basis (n : ℕ) :
    (exteriorPrismInclusionGroupEquiv n).toMonoidHom.comp
      (exteriorPrismFreeBasis n).toMonoidHom = (graphComplementFreeBasis n).toMonoidHom := by
  exact FreeGroup.ext_hom _ _ fun j => by simp only [MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, exteriorPrismFreeBasis_of, graphComplementFreeBasis_of,
    exteriorPrismInclusionGroupEquiv, MulEquiv.ofBijective_apply,
    exteriorPrismInclusionHom_vertexLoop]

/-- Every compact face-zero class, including the reference face, has its
specified vertex word (X 1493–1496). -/
theorem exteriorPrismVertexLoop_eq_basis {n : ℕ} (v : Vertex n) :
    exteriorPrismVertexLoop v = exteriorPrismFreeBasis n (vertexWord v) := by
  by_cases hv : v = .inl 0
  · simp [hv]
  · have he : basisVertex ((basisVertexEquiv n).symm ⟨v, hv⟩) = v :=
      congrArg Subtype.val ((basisVertexEquiv n).apply_symm_apply ⟨v, hv⟩)
    rw [← he, vertexWord_basisVertex, exteriorPrismFreeBasis_of]

/-- The ordered two-face loop in the compact exterior (X 1493–1496).
It is not asserted to be a boundary cuff. -/
def exteriorPrismDifferencePath {n : ℕ} (v w : Vertex n) :
    Path (closedFacePrismNorth n) (closedFacePrismNorth n) :=
  (closedFacePrismFacePath v).trans (closedFacePrismFacePath w).symm

/-- The actual two-face loop has the difference word in the compact
exterior basis (X 1493–1496). Identifying a boundary meridian with this
loop requires the separate geometric meridian homotopy. -/
theorem exteriorPrismDifferencePath_word {n : ℕ} (v w : Vertex n) :
    toLoop (Path.Homotopic.Quotient.mk (exteriorPrismDifferencePath v w)) =
      exteriorPrismFreeBasis n (vertexWord v * (vertexWord w)⁻¹) := by
  have h := referencePath_difference
    (Path.Homotopic.Quotient.mk (closedFacePrismFacePath v))
    (Path.Homotopic.Quotient.mk (closedFacePrismFacePath w))
    (Path.Homotopic.Quotient.mk (closedFacePrismFacePath (n := n) (.inl 0)))
  change toLoop (Path.Homotopic.Quotient.mk (closedFacePrismFacePath v) ▷
    (Path.Homotopic.Quotient.mk (closedFacePrismFacePath w)).symm) =
      exteriorPrismVertexLoop v * (exteriorPrismVertexLoop w)⁻¹ at h
  simpa only [exteriorPrismDifferencePath, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, exteriorPrismVertexLoop_eq_basis, map_mul, map_inv] using h

/-- The ordered two-face representative for each triangulation edge has
the prescribed cuff word (X 1493–1496). This is a computation of the path
class, not a construction of a boundary cuff or meridian annulus. -/
theorem exteriorPrismDifferencePath_edge_word {n : ℕ} (e : Edge n) :
    toLoop (Path.Homotopic.Quotient.mk
      (exteriorPrismDifferencePath (edge e).1 (edge e).2)) =
        exteriorPrismFreeBasis n (cuffWord e) :=
  exteriorPrismDifferencePath_word (edge e).1 (edge e).2

end ExoticS4.KnotBar.Pants
