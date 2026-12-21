import ExoticS4.Paper.Manifold.KnotBarExteriorMeridianPaths

/-!
# The actual exterior meridians have the C7 difference words

Join a rectangular meridian to the north pole inside the north cap.
Its two halves, completed to the south pole in the south cap, lie in
the two contractible one-face cores. They are therefore homotopic to
the original face crossings. Cancelling the common south-cap tail gives
the ordered difference word in the actual compact exterior
(X 1493–1496). No smooth identification is inferred.
-/

open AbstractSimplicialComplex Set Topology TauCeti
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- The actual north-cap tail of the rectangular meridian
(X 1493–1496). -/
def exteriorMeridianNorthTail {n : ℕ} (e : Edge n) :
    Path (closedFacePrismNorth n)
      (exteriorBoundaryInclusion n (exteriorMeridianCorner e false false)) where
  toFun t := ⟨sphereBand (originalSphereHomeomorph n (truncatedEdgeParam e 0),
    ⟨t.val / 4, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩),
    (sphereBand_mem_closedFacePrismUnion_iff _ _).mpr
      (Or.inl (by dsimp; linarith [t.property.2]))⟩
  continuous_toFun := (continuous_sphereBand.comp (continuous_const.prodMk
    ((continuous_subtypeVal.div_const 4).subtype_mk _))).subtype_mk _
  source' := by
    apply Subtype.ext
    change sphereBand (_, ⟨(0 : ℝ) / 4, _⟩) = sphereNorth n
    have ht : (⟨(0 : ℝ) / 4, by constructor <;> norm_num⟩ : I) = 0 :=
      Subtype.ext (by norm_num)
    rw [ht]
    exact congrArg (euclideanSphereUnreducedSuspensionHomeomorph 2)
      (UnreducedSuspension.mk_zero_eq _ _)
  target' := by
    apply Subtype.ext
    apply congrArg sphereBand
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      norm_num [exteriorMeridianCorner, meridianAnnulusEnd, facePrismTime]

/-- The common actual south-cap tail of the two meridian halves
(X 1493–1496). -/
def exteriorMeridianSouthTail {n : ℕ} (e : Edge n) :
    Path (exteriorBoundaryInclusion n (exteriorMeridianCorner e true true))
      (closedFacePrismSouth n) where
  toFun t := ⟨sphereBand (originalSphereHomeomorph n (truncatedEdgeParam e 1),
    ⟨(3 + t.val) / 4, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩),
    (sphereBand_mem_closedFacePrismUnion_iff _ _).mpr
      (Or.inr (Or.inl (by dsimp; linarith [t.property.1])))⟩
  continuous_toFun := (continuous_sphereBand.comp (continuous_const.prodMk
    (((continuous_const.add continuous_subtypeVal).div_const 4).subtype_mk _))).subtype_mk _
  source' := by
    apply Subtype.ext
    apply congrArg sphereBand
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      norm_num [exteriorMeridianCorner, meridianAnnulusEnd, facePrismTime]
  target' := by
    apply Subtype.ext
    change sphereBand (_, ⟨(3 + (1 : ℝ)) / 4, _⟩) = sphereSouth n
    have ht : (⟨(3 + (1 : ℝ)) / 4, by constructor <;> norm_num⟩ : I) = 1 :=
      Subtype.ext (by norm_num)
    rw [ht]
    exact congrArg (euclideanSphereUnreducedSuspensionHomeomorph 2)
      (UnreducedSuspension.mk_one_eq _ _)

private theorem northTail_mem_core {n : ℕ} (e : Edge n) (v : Vertex n) (t : I) :
    (exteriorMeridianNorthTail e t).val ∈ facePrismCore v :=
  (sphereBand_mem_facePrismCore_iff v _ _).mpr
    (Or.inl (by dsimp [exteriorMeridianNorthTail]; linarith [t.property.2]))

private theorem southTail_mem_core {n : ℕ} (e : Edge n) (v : Vertex n) (t : I) :
    (exteriorMeridianSouthTail e t).val ∈ facePrismCore v :=
  (sphereBand_mem_facePrismCore_iff v _ _).mpr
    (Or.inr (Or.inl (by dsimp [exteriorMeridianSouthTail]; linarith [t.property.1])))

private theorem horizontal_mem_core {n : ℕ} (e : Edge n) (c : Bool) (v : Vertex n) (t : I) :
    (exteriorMeridianHorizontal e c t).val ∈ facePrismCore v := by
  apply (sphereBand_mem_facePrismCore_iff v _ _).mpr
  cases c
  · exact Or.inl (by norm_num [meridianAnnulusEnd, facePrismTime])
  · exact Or.inr (Or.inl (by norm_num [meridianAnnulusEnd, facePrismTime]))

private theorem vertical_mem_core {n : ℕ} (e : Edge n) (b : Bool) (t : I) :
    (exteriorMeridianVertical e b t).val ∈
      facePrismCore (if b then (edge e).2 else (edge e).1) := by
  apply (sphereBand_mem_facePrismCore_iff _ _ _).mpr
  apply Or.inr ∘ Or.inr
  apply (mem_sphereClosedFaceDisk_iff _ _).mpr
  simp only [Homeomorph.symm_apply_apply]
  cases b
  · norm_num [meridianAnnulusEnd, truncatedEdgeParam_fst]
  · norm_num [meridianAnnulusEnd, truncatedEdgeParam_snd]

private theorem half_mem_core {n : ℕ} (e : Edge n) (b : Bool) (t : I) :
    (exteriorBoundaryInclusion n
      ((if b then exteriorMeridianSecondHalf e else exteriorMeridianFirstHalf e) t)).val ∈
        facePrismCore (if b then (edge e).2 else (edge e).1) := by
  have h : ∀ z ∈ range (if b then exteriorMeridianSecondHalf e else exteriorMeridianFirstHalf e),
      z.val ∈ facePrismCore (if b then (edge e).2 else (edge e).1) := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, exteriorMeridianFirstHalf, Path.trans_range]
      rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact vertical_mem_core e false u
      · exact horizontal_mem_core e true _ u
    · simp only [↓reduceIte, exteriorMeridianSecondHalf, Path.trans_range]
      rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact horizontal_mem_core e false _ u
      · exact vertical_mem_core e true u
  exact h _ (by cases b <;> exact mem_range_self t)

private theorem homotopic_in_facePrismCore {n : ℕ} (v : Vertex n)
    {x y : closedFacePrismUnion n} (p q : Path x y)
    (hp : ∀ t, (p t).val ∈ facePrismCore v) (hq : ∀ t, (q t).val ∈ facePrismCore v) :
    p.Homotopic q := by
  let A : Set (closedFacePrismUnion n) := {z | z.val ∈ facePrismCore v}
  let f : A ≃ₜ facePrismCore v :=
    { toFun := fun z => ⟨z.val.val, z.property⟩
      invFun := fun z => ⟨⟨z.val, facePrismCore_subset_union v z.property⟩, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  let : ContractibleSpace (facePrismCore v) := contractible_facePrismCore v
  let : ContractibleSpace A := f.contractibleSpace
  let a : A := ⟨x, p.source ▸ hp 0⟩
  let b : A := ⟨y, p.target ▸ hp 1⟩
  have h := (SimplyConnectedSpace.paths_homotopic
    (p.codRestrict (x := a) (y := b) hp) (q.codRestrict (x := a) (y := b) hq)).map
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(A, closedFacePrismUnion n))
  simpa only [Path.map_codRestrict] using h

/-- Complete either actual half-meridian through the two cap tails.
The result crosses exactly its specified face (X 1493–1496). -/
def exteriorMeridianFacePath {n : ℕ} (e : Edge n) (b : Bool) :
    Path (closedFacePrismNorth n) (closedFacePrismSouth n) :=
  (exteriorMeridianNorthTail e).trans
    (((if b then exteriorMeridianSecondHalf e else exteriorMeridianFirstHalf e).map
      (exteriorBoundaryInclusion n).continuous).trans (exteriorMeridianSouthTail e))

/-- Each completed actual half-meridian is based-homotopic to the
original crossing through its face (X 1493–1496). -/
theorem exteriorMeridianFacePath_homotopic {n : ℕ} (e : Edge n) (b : Bool) :
    (exteriorMeridianFacePath e b).Homotopic
      (closedFacePrismFacePath (if b then (edge e).2 else (edge e).1)) := by
  apply homotopic_in_facePrismCore (if b then (edge e).2 else (edge e).1)
  · have h : ∀ z ∈ range (exteriorMeridianFacePath e b),
        z.val ∈ facePrismCore (if b then (edge e).2 else (edge e).1) := by
      simp only [exteriorMeridianFacePath, Path.trans_range]
      rintro _ (⟨t, rfl⟩ | (⟨t, rfl⟩ | ⟨t, rfl⟩))
      · exact northTail_mem_core e _ t
      · exact half_mem_core e b t
      · exact southTail_mem_core e _ t
    exact fun t => h _ (mem_range_self t)
  · intro t
    exact (sphereBand_mem_facePrismCore_iff _ _ t).mpr
      (Or.inr (Or.inr (sphereFaceCentre_mem_closedDisk _)))

/-- The actual rectangular meridian, based at the north pole by its
explicit north-cap tail (X 1493–1496). -/
def basedExteriorMeridian {n : ℕ} (e : Edge n) :
    Path (closedFacePrismNorth n) (closedFacePrismNorth n) :=
  ((exteriorMeridianNorthTail e).trans
    ((exteriorMeridianLoop e).map (exteriorBoundaryInclusion n).continuous)).trans
      (exteriorMeridianNorthTail e).symm

/-- Cancelling the common cap tails identifies the actual based cuff
with the original ordered two-face path (X 1493–1496). -/
theorem basedExteriorMeridian_eq_difference {n : ℕ} (e : Edge n) :
    Path.Homotopic.Quotient.mk (basedExteriorMeridian e) =
      Path.Homotopic.Quotient.mk (exteriorPrismDifferencePath (edge e).1 (edge e).2) := by
  have hi := Path.Homotopic.Quotient.eq.mpr (exteriorMeridianFacePath_homotopic e false)
  have hj := Path.Homotopic.Quotient.eq.mpr (exteriorMeridianFacePath_homotopic e true)
  have h := congrArg₂ Path.Homotopic.Quotient.trans hi (congrArg Path.Homotopic.Quotient.symm hj)
  simp only [exteriorMeridianFacePath, Bool.false_eq_true, ↓reduceIte,
    Path.Homotopic.Quotient.mk_trans,
    rev_trans, Path.Homotopic.Quotient.trans_assoc, right_cancelled] at h
  simpa only [basedExteriorMeridian, exteriorMeridianLoop, exteriorPrismDifferencePath,
    Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc] using h

/-- The actual based meridian has exactly the prescribed ordered cuff
word in the actual exterior's face-zero basis. Face zero is trivial by
`exteriorPrismVertexLoop_zero` (X 1493–1496). -/
theorem basedExteriorMeridian_word {n : ℕ} (e : Edge n) :
    toLoop (Path.Homotopic.Quotient.mk (basedExteriorMeridian e)) =
      exteriorPrismFreeBasis n (cuffWord e) := by
  rw [basedExteriorMeridian_eq_difference]
  exact exteriorPrismDifferencePath_edge_word e

/-- Any other tail to the same actual cuff changes its based class by
the explicit conjugating loop comparing the two tails (X 1493–1496). -/
theorem exteriorMeridian_arbitrary_tail_word {n : ℕ} (e : Edge n)
    (τ : Path (closedFacePrismNorth n)
      (exteriorBoundaryInclusion n (exteriorMeridianCorner e false false))) :
    let c := toLoop (Path.Homotopic.Quotient.mk
      (τ.trans (exteriorMeridianNorthTail e).symm))
    toLoop (Path.Homotopic.Quotient.mk
      ((τ.trans ((exteriorMeridianLoop e).map (exteriorBoundaryInclusion n).continuous)).trans
        τ.symm)) = c * exteriorPrismFreeBasis n (cuffWord e) * c⁻¹ := by
  dsimp only
  rw [← basedExteriorMeridian_word e]
  apply toPathClass_injective
  simp only [basedExteriorMeridian, toPathClass_mul, toPathClass_inv, toPathClass_toLoop,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, rev_trans, rev_rev,
    Path.Homotopic.Quotient.trans_assoc, left_cancelled]

/-- The actual embedded meridian, with any chosen tail, represents the
prescribed cuff word up to conjugacy in the actual compact exterior
(X 1493–1496). -/
theorem c7_exterior_cuff_word {n : ℕ} (e : Edge n)
    (τ : Path (closedFacePrismNorth n)
      (exteriorBoundaryInclusion n (exteriorMeridianCorner e false false))) :
    IsConj (toLoop (Path.Homotopic.Quotient.mk
      ((τ.trans ((exteriorMeridianLoop e).map (exteriorBoundaryInclusion n).continuous)).trans
        τ.symm))) (exteriorPrismFreeBasis n (cuffWord e)) := by
  apply IsConj.symm
  exact isConj_iff.mpr ⟨_, (exteriorMeridian_arbitrary_tail_word e τ).symm⟩

end ExoticS4.KnotBar.Pants
