import ExoticS4.Paper.Manifold.ModelPantsSurface
import ExoticS4.Paper.Manifold.ModelPantsOrientation
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph

/-! # Smooth finite pants gluing

The coordinates of X 1489–1496 give a smooth structure on the surface
constructed from a bijection of pants legs with cuff sides. The annuli and
complementary pants are smooth in both directions, with exact leg parameters.
-/

open Set Topology Function
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.ModelPants

open StandardMarking

private noncomputable abbrev cuffModel := (𝓡 1).prod 𝓘(ℝ, ℝ)

attribute [local instance] finrank_real_complex_fact'

variable {m cuffCount : ℕ} [NeZero m]
  (pairing : (Fin m × Fin 3) ≃ (Fin cuffCount × Bool))

private noncomputable def cuffLinearModel :
    (EuclideanSpace ℝ (Fin 1) × ℝ) ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])

private noncomputable def cuffPlaneModel :
    ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ ≃ₘ⟮cuffModel, 𝓘(ℝ, ℂ)⟯ ℂ where
  toEquiv := cuffLinearModel.toEquiv
  contMDiff_toFun := by
    rw [cuffModel, ← modelWithCornersSelf_prod]
    exact cuffLinearModel.contDiff.contMDiff
  contMDiff_invFun := by
    rw [cuffModel, ← modelWithCornersSelf_prod]
    exact cuffLinearModel.symm.contDiff.contMDiff

@[instance_reducible]
private noncomputable def cuffCharted : ChartedSpace ℂ (Circle × ℝ) :=
  cuffPlaneModel.toHomeomorph.chartedSpaceComp _

private noncomputable def cuffBridge :
    letI := cuffCharted
    (Circle × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ), cuffModel⟯ (Circle × ℝ) :=
  cuffPlaneModel.chartedSpaceCompDiffeomorph _

attribute [local instance] cuffCharted

private abbrev MarkingChart (m cuffCount : ℕ) := Fin cuffCount ⊕ Fin m

private abbrev ChartDomain : (MarkingChart m cuffCount) → Type
  | .inl _ => Circle × ℝ
  | .inr _ => planarPants

private noncomputable instance chartTop : ∀ j : MarkingChart m cuffCount, TopologicalSpace
    ((ChartDomain (m := m) (cuffCount := cuffCount)) j)
  | .inl _ => inferInstanceAs (TopologicalSpace (Circle × ℝ))
  | .inr _ => inferInstanceAs (TopologicalSpace planarPants)

private noncomputable instance chartCharted : ∀ j : MarkingChart m cuffCount, ChartedSpace ℂ
    ((ChartDomain (m := m) (cuffCount := cuffCount)) j)
  | .inl _ => cuffCharted
  | .inr _ => inferInstanceAs (ChartedSpace ℂ planarPants)

private instance chartSmooth : ∀ j : MarkingChart m cuffCount, IsManifold 𝓘(ℝ, ℂ) ∞ ((ChartDomain
    (m := m) (cuffCount := cuffCount)) j)
  | .inl _ => cuffPlaneModel.isManifold_chartedSpaceComp _
  | .inr _ => inferInstanceAs (IsManifold 𝓘(ℝ, ℂ) ∞ planarPants)

private noncomputable def chartInclusion : (j : (MarkingChart m cuffCount)) → (ChartDomain (m :=
    m) (cuffCount := cuffCount)) j → (MarkedSurface pairing)
  | .inl j => (cuffInclusion pairing) j
  | .inr i => (pantsInclusion pairing) i

private theorem chartOpenEmbedding : ∀ j, IsOpenEmbedding ((chartInclusion pairing) j)
  | .inl j => (isOpenEmbedding_cuffInclusion pairing) j
  | .inr i => (isOpenEmbedding_pantsInclusion pairing) i

private theorem chartCover (x : (MarkedSurface pairing)) : ∃ j p, (chartInclusion pairing) j p =
    x := by
  obtain ⟨p | z, rfl⟩ := OpenGlue.mk_surjective (e := (markingGlue pairing)) x
  · exact ⟨.inl p.1, p.2, rfl⟩
  · exact ⟨.inr z.1, z.2, rfl⟩

private theorem cuffChart_transition (j : Fin cuffCount) (i : Fin m) (p : Circle × ℝ)
    (z : planarPants) (h : (cuffInclusion pairing) j p = (pantsInclusion pairing) i z) :
    ∃ r, p ∈ (cuffToPants (pairing (i, r)).2 r).source ∧ cuffToPants (pairing (i, r)).2 r p = z ∧
      ∀ q ∈ (cuffToPants (pairing (i, r)).2 r).source, (cuffInclusion pairing) j q =
        (pantsInclusion pairing) i (cuffToPants (pairing (i, r)).2 r q) := by
  obtain ⟨r, hj, hq⟩ := ((cuffInclusion_eq_pantsInclusion pairing) j p i z).mp h
  obtain ⟨hp, hz⟩ := (cuffToPants_eq_iff (pairing (i, r)).2 r p z).mpr hq
  exact ⟨r, hp, hz, fun q hq ↦ ((cuffInclusion_eq_pantsInclusion pairing) _ _ _ _).mpr
    ⟨r, hj, (cuffToPants_eq_iff _ _ _ _).mp ⟨hq, rfl⟩⟩⟩

private theorem chartsCompatible (a b : (MarkingChart m cuffCount)) (p : (ChartDomain (m := m)
    (cuffCount := cuffCount)) a) (q : (ChartDomain (m := m) (cuffCount := cuffCount)) b)
    (h : (chartInclusion pairing) a p = (chartInclusion pairing) b q) :
    ∃ T : (ChartDomain (m := m) (cuffCount := cuffCount)) a → (ChartDomain (m := m) (cuffCount :=
      cuffCount)) b,
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ T p ∧
        (chartInclusion pairing) b ∘ T =ᶠ[𝓝 p] (chartInclusion pairing) a := by
  cases a with
  | inl j =>
    cases b with
    | inl k =>
      have hjk : j = k := congrArg Sigma.fst (OpenGlue.inl_injective h)
      subst k
      exact ⟨id, contMDiffAt_id, Filter.EventuallyEq.rfl⟩
    | inr i =>
      obtain ⟨r, hp, -, hq⟩ := (cuffChart_transition pairing) j i p q h
      let e := cuffToPants (pairing (i, r)).2 r
      use e
      constructor
      · have hs := (cuffToPants_smooth (pairing (i, r)).2 r).contMDiffAt (e.open_source.mem_nhds hp)
        exact hs.comp p (cuffBridge.contMDiff p)
      · filter_upwards [e.open_source.mem_nhds hp] with x hx
        exact (hq x hx).symm
  | inr i =>
    cases b with
    | inl j =>
      obtain ⟨r, hq, he, hp⟩ := (cuffChart_transition pairing) j i q p h.symm
      let e := cuffToPants (pairing (i, r)).2 r
      have ht : p ∈ e.target := he ▸ e.map_source hq
      use e.symm
      constructor
      · exact cuffBridge.symm.contMDiff.contMDiffAt.comp p
          ((cuffToPants_symm_smooth (pairing (i, r)).2 r).contMDiffAt (e.open_target.mem_nhds ht))
      · filter_upwards [e.open_target.mem_nhds ht] with x hx
        exact (hp _ (e.map_target hx)).trans (congrArg ((pantsInclusion pairing) i) (e.right_inv
          hx))
    | inr j =>
      have hij : i = j := congrArg Sigma.fst (OpenGlue.inr_injective h)
      subst j
      exact ⟨id, contMDiffAt_id, Filter.EventuallyEq.rfl⟩

/-- The smooth atlas obtained from the planar pants and the annular cuff charts (X 1489–1496). -/
noncomputable instance : ChartedSpace ℂ (MarkedSurface pairing) :=
  TauCeti.chartedSpaceOfIsOpenEmbedding (chartOpenEmbedding pairing) (chartCover pairing)

instance : IsManifold 𝓘(ℝ, ℂ) ∞ (MarkedSurface pairing) :=
  TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding (chartOpenEmbedding pairing) (chartCover
    pairing) (chartsCompatible pairing)

/-- The full cuff parametrization is smooth in its original product model (X 1489–1496). -/
theorem cuffInclusion_smooth (j : Fin cuffCount) :
    ContMDiff cuffModel 𝓘(ℝ, ℂ) ∞ ((cuffInclusion pairing) j) :=
  (TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding (chartOpenEmbedding pairing) (chartCover pairing)
    (chartsCompatible pairing) (.inl j)).comp cuffBridge.symm.contMDiff

/-- The cuff coordinatization has its full cylinder as source (X 1489–1496). -/
noncomputable def markedCuffCollar (j : Fin cuffCount) :
    OpenPartialHomeomorph (Circle × ℝ) (MarkedSurface pairing) :=
  ((isOpenEmbedding_cuffInclusion pairing) j).toOpenPartialHomeomorph ((cuffInclusion pairing) j)

theorem markedCuffCollar_symm_smooth (j : Fin cuffCount) :
    ContMDiffOn 𝓘(ℝ, ℂ) cuffModel ∞ ((markedCuffCollar pairing) j).symm ((markedCuffCollar
      pairing) j).target := by
  rw [show ((markedCuffCollar pairing) j).target = range ((cuffInclusion pairing) j) from
    IsOpenEmbedding.toOpenPartialHomeomorph_target _ _]
  have h : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((markedCuffCollar pairing) j).symm
      (range ((cuffInclusion pairing) j)) :=
    TauCeti.contMDiffOn_symm_chartedSpaceOfIsOpenEmbedding (chartOpenEmbedding pairing)
      (chartCover pairing)
      (chartsCompatible pairing) (.inl j)
  exact cuffBridge.contMDiff.comp_contMDiffOn h

private noncomputable def pantsInclPartial (i : Fin m) :
    OpenPartialHomeomorph planarPants (MarkedSurface pairing) :=
  ((isOpenEmbedding_pantsInclusion pairing) i).toOpenPartialHomeomorph ((pantsInclusion pairing) i)

private noncomputable def pantsValPartial : OpenPartialHomeomorph planarPants ℂ :=
  planarPants.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val

/-- A full planar pants is a chart of the marked surface (X 1489–1496). -/
noncomputable def markedPantsChart (i : Fin m) : OpenPartialHomeomorph (MarkedSurface pairing) ℂ :=
  ((pantsInclPartial pairing) i).symm.trans pantsValPartial

theorem markedPantsChart_source (i : Fin m) :
    ((markedPantsChart pairing) i).source = range ((pantsInclusion pairing) i) := by
  simp [markedPantsChart, pantsInclPartial, pantsValPartial]

theorem markedPantsChart_target (i : Fin m) :
    ((markedPantsChart pairing) i).target = PantsShear.pants := by
  rw [markedPantsChart, OpenPartialHomeomorph.trans_target]
  have hs : (((pantsInclPartial pairing) i).symm).target = univ := rfl
  have ht : pantsValPartial.target = range (Subtype.val : planarPants → ℂ) :=
    IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
  rw [hs, preimage_univ, inter_univ, ht, Subtype.range_coe]
  rfl

theorem markedPantsChart_symm_apply (i : Fin m) (z : planarPants) :
    ((markedPantsChart pairing) i).symm z = (pantsInclusion pairing) i z := by
  change (pantsInclPartial pairing) i (pantsValPartial.symm (z : ℂ)) = _
  rw [show pantsValPartial.symm (z : ℂ) = z from
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _]
  rfl

theorem markedPantsChart_smooth (i : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((markedPantsChart pairing) i) ((markedPantsChart pairing)
      i).source := by
  rw [(markedPantsChart_source pairing)]
  exact contMDiff_subtypeVal.comp_contMDiffOn
    (TauCeti.contMDiffOn_symm_chartedSpaceOfIsOpenEmbedding (chartOpenEmbedding pairing)
      (chartCover pairing)
      (chartsCompatible pairing) (.inr i))

theorem markedPantsChart_symm_smooth (i : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((markedPantsChart pairing) i).symm ((markedPantsChart pairing)
      i).target := by
  have hv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ pantsValPartial.symm PantsShear.pants := by
    intro z hz
    rw [← ContMDiffWithinAt.subtypeVal_comp_iff planarPants]
    exact contMDiffWithinAt_id.congr_of_mem (fun w hw ↦
      IsOpenEmbedding.toOpenPartialHomeomorph_right_inv (Subtype.val : planarPants → ℂ)
        planarPants.isOpen.isOpenEmbedding_subtypeVal ⟨⟨w, hw⟩, rfl⟩) hz
  rw [(markedPantsChart_target pairing)]
  exact (TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding (chartOpenEmbedding pairing) (chartCover
    pairing)
    (chartsCompatible pairing) (.inr i)).comp_contMDiffOn hv


/-- Distinct cuff cylinders in X 1490–1496 have disjoint images. -/
theorem disjoint_cuffCollars : Pairwise fun j k =>
    Disjoint (markedCuffCollar pairing j).target (markedCuffCollar pairing k).target := by
  intro j k h
  refine disjoint_left.mpr ?_
  rintro _ ⟨p, -, rfl⟩ ⟨q, -, he⟩
  exact h (congrArg Sigma.fst (OpenGlue.inl_injective he.symm))

/-- Distinct complementary pants in X 1490–1496 have disjoint images. -/
theorem disjoint_pantsCharts : Pairwise fun i j =>
    Disjoint (markedPantsChart pairing i).source (markedPantsChart pairing j).source := by
  intro i j h
  rw [markedPantsChart_source, markedPantsChart_source]
  refine disjoint_left.mpr ?_
  rintro _ ⟨p, rfl⟩ ⟨q, he⟩
  exact h (congrArg Sigma.fst (OpenGlue.inr_injective he.symm))

/-- The smooth pants charts cover exactly the complement of the cuffs
(X 1490–1496). -/
theorem pantsCharts_complement :
    (⋃ i, (markedPantsChart pairing i).source) =
      (⋃ j, range (markedCuff pairing j))ᶜ := by
  simp_rw [markedPantsChart_source]
  exact pants_complement_cuffs pairing

/-- All positive planar leg loops have the specified side and direction in
annular coordinates (X 1493–1496). -/
theorem pantsChart_leg (i : Fin m) (r : Fin 3) (t : I) :
    (markedPantsChart pairing i).symm (PantsShear.legLoop r t) =
      markedCuffCollar pairing (pairing (i, r)).1
        ((if (pairing (i, r)).2 then Circle.expLoop.symm t else Circle.expLoop t),
          (if (pairing (i, r)).2 then 1 else -1 : ℝ)) := by
  rw [show PantsShear.legLoop r t = (pantsLegPoint r t : ℂ) from rfl,
    markedPantsChart_symm_apply]
  exact pantsLegPoint_eq_cuff pairing i r t

open TauCeti.Manifold.Orientation

section Cover

variable {ι : Type*} {U : ι → Type*}
  [∀ j, TopologicalSpace (U j)] [∀ j, ChartedSpace ℂ (U j)]
  [∀ j, IsManifold 𝓘(ℝ, ℂ) 1 (U j)]
  (f : ∀ j, U j → (MarkedSurface pairing))
  (hf : ∀ j, IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f j))
  (o : ∀ j, TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) (U j) (Fin 2))
  (cover : ∀ x, ∃ j p, f j p = x)

private noncomputable def carry (i : ι) (x : U i) :
    Orientation ℝ (TangentSpace 𝓘(ℝ, ℂ) (f i x)) (Fin 2) :=
  Orientation.map (Fin 2) ((hf i x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    ((o i).orientationAt x)

private noncomputable def orientationAtCover (x : (MarkedSurface pairing)) :
    Orientation ℝ (TangentSpace 𝓘(ℝ, ℂ) x) (Fin 2) :=
  (carry pairing) f hf o (cover x).choose (cover x).choose_spec.choose

variable (compatible : ∀ i j (x : U i) (y : U j),
  f i x = f j y → (carry pairing) f hf o i x = (carry pairing) f hf o j y)

include compatible in
private theorem orientationAtCover_eq (i : ι) (x : U i) :
    (orientationAtCover pairing) f hf o cover (f i x) = (carry pairing) f hf o i x := by
  apply compatible
  exact (cover (f i x)).choose_spec.choose_spec

private noncomputable def orientationOfCover :
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) (MarkedSurface pairing) (Fin 2) :=
  TauCeti.Manifold.Orientation.ofVectorBundleOrientation Complex.orientation (by simp)
    ⟨(orientationAtCover pairing) f hf o cover, fun x ↦ by
      obtain ⟨i, y, rfl⟩ := cover x
      exact (hf i y).eventually_mapOrientation_eq (o i) ((orientationAtCover pairing) f hf o cover)
        (.of_forall fun z ↦ ⟨(hf i z).mfderivToContinuousLinearEquiv (by simp), rfl,
          ((orientationAtCover_eq pairing) f hf o cover compatible i z).symm⟩)⟩

end Cover

private instance cuffManifoldOne : IsManifold 𝓘(ℝ, ℂ) 1 (Circle × ℝ) :=
  (cuffPlaneModel.isManifold_chartedSpaceComp (Circle × ℝ)).of_le (by simp)

private instance chartManifoldOne (j : MarkingChart m cuffCount) : IsManifold 𝓘(ℝ, ℂ) 1
    ((ChartDomain (m := m) (cuffCount := cuffCount)) j) :=
  (chartSmooth j).of_le (by simp)

private noncomputable def pieceOrientation : (j : MarkingChart m cuffCount) →
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) ((ChartDomain (m := m) (cuffCount := cuffCount)) j) (Fin 2)
  | .inl _ => cuffOrientation.pullback (cuffBridge.contMDiff.of_le (by simp))
      (cuffBridge.isLocalDiffeomorph.isInvertible_mfderiv (by simp)) (by simp)
  | .inr _ => pantsOrientation

private theorem pieceLocalDiffeomorph (j : MarkingChart m cuffCount) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((chartInclusion pairing) j) :=
  TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (chartOpenEmbedding pairing)
    (chartCover pairing)
    (chartsCompatible pairing) j

private theorem carry_agree_cuff_pants (j : Fin cuffCount) (i : Fin m) (p : Circle × ℝ)
    (z : planarPants) (hpz : (cuffInclusion pairing) j p = (pantsInclusion pairing) i z) :
    (carry pairing) (chartInclusion pairing) (pieceLocalDiffeomorph pairing) (pieceOrientation (m
      := m) (cuffCount := cuffCount)) (.inl j) p =
      (carry pairing) (chartInclusion pairing) (pieceLocalDiffeomorph pairing) (pieceOrientation
        (m := m) (cuffCount := cuffCount)) (.inr i) z := by
  obtain ⟨r, hp, rfl, he⟩ := (cuffChart_transition pairing) j i p z hpz
  let e := cuffToPants (pairing (i, r)).2 r
  let g : (ChartDomain (m := m) (cuffCount := cuffCount)) (.inl j) → (ChartDomain (m := m)
    (cuffCount := cuffCount)) (.inr i) := e
  have hpres : IsOrientationPreservingAt ((pieceOrientation (m := m) (cuffCount := cuffCount))
    (.inl j))
      ((pieceOrientation (m := m) (cuffCount := cuffCount)) (.inr i)) g p := by
    have hB : IsOrientationPreservingAt ((pieceOrientation (m := m) (cuffCount := cuffCount))
      (.inl j)) cuffOrientation
        cuffBridge p :=
      cuffOrientation.isOrientationPreservingAt_pullback
        (cuffBridge.contMDiff.of_le (by simp))
        (cuffBridge.isLocalDiffeomorph.isInvertible_mfderiv (by simp)) (by simp) p
    have hs := (cuffToPants_smooth (pairing (i, r)).2 r).contMDiffAt (e.open_source.mem_nhds hp)
    have hd := hs.mdifferentiableAt (by simp)
    exact (cuffToPants_preserving (pairing (i, r)).2 r p hp hd).comp hB
  obtain ⟨D, hD, hmap⟩ := (isOrientationPreservingAt_iff _ _ _ _).mp hpres
  have htr : (chartInclusion pairing) (.inr i) ∘ g =ᶠ[𝓝 p] (chartInclusion pairing) (.inl j) := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    exact (he q hq).symm
  let A : ℂ ≃L[ℝ] ℂ :=
    ((pieceLocalDiffeomorph pairing) (.inl j) p).mfderivToContinuousLinearEquiv (by simp)
  let B : ℂ ≃L[ℝ] ℂ :=
    ((pieceLocalDiffeomorph pairing) (.inr i) (g p)).mfderivToContinuousLinearEquiv (by simp)
  let D' : ℂ ≃L[ℝ] ℂ := D
  have hDE : A = D'.trans B := by
    apply ContinuousLinearEquiv.ext
    funext v
    have hmf : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((chartInclusion pairing) (.inr i) ∘ g) p : ℂ →L[ℝ] ℂ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((chartInclusion pairing) (.inl j)) p := htr.mfderiv_eq
    rw [mfderiv_comp p (((pieceLocalDiffeomorph pairing) (.inr i) (g p)).mdifferentiableAt (by
      simp))
      (mdifferentiableAt_of_isInvertible_mfderiv ⟨D, hD⟩), ← hD] at hmf
    exact DFunLike.congr_fun hmf.symm v
  let O : Orientation ℝ ℂ (Fin 2) := ((pieceOrientation (m := m) (cuffCount := cuffCount)) (.inl
    j)).orientationAt p
  let P : Orientation ℝ ℂ (Fin 2) := ((pieceOrientation (m := m) (cuffCount := cuffCount)) (.inr
    i)).orientationAt (g p)
  change _root_.Orientation.map (Fin 2) A.toLinearEquiv O =
    _root_.Orientation.map (Fin 2) B.toLinearEquiv P
  change _root_.Orientation.map (Fin 2) D'.toLinearEquiv O = P at hmap
  rw [hDE, ContinuousLinearEquiv.trans_toLinearEquiv, _root_.Orientation.map_trans, hmap]


private theorem carry_agree (j k : MarkingChart m cuffCount) (p : (ChartDomain (m := m)
    (cuffCount := cuffCount)) j) (z : (ChartDomain (m := m) (cuffCount := cuffCount)) k)
    (hpz : (chartInclusion pairing) j p = (chartInclusion pairing) k z) :
    (carry pairing) (chartInclusion pairing) (pieceLocalDiffeomorph pairing) (pieceOrientation (m
      := m) (cuffCount := cuffCount)) j p =
      (carry pairing) (chartInclusion pairing) (pieceLocalDiffeomorph pairing) (pieceOrientation
        (m := m) (cuffCount := cuffCount)) k z := by
  cases j with
  | inl j =>
    cases k with
    | inl k =>
      have hjk : j = k := congrArg Sigma.fst (OpenGlue.inl_injective hpz)
      subst k
      obtain rfl := ((isOpenEmbedding_cuffInclusion pairing) j).injective hpz
      rfl
    | inr i => exact (carry_agree_cuff_pants pairing) j i p z hpz
  | inr i =>
    cases k with
    | inl j => exact ((carry_agree_cuff_pants pairing) j i z p hpz.symm).symm
    | inr k =>
      have hik : i = k := congrArg Sigma.fst (OpenGlue.inr_injective hpz)
      subst k
      obtain rfl := ((isOpenEmbedding_pantsInclusion pairing) i).injective hpz
      rfl

/-- The planar and cuff orientations agree on overlaps of the marked boundary atlas (X
  1489–1496). -/
noncomputable def markedSurfaceOrientation :
    TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) (MarkedSurface pairing) (Fin 2) :=
  (orientationOfCover pairing) (chartInclusion pairing) (pieceLocalDiffeomorph pairing)
    (pieceOrientation (m := m) (cuffCount := cuffCount)) (chartCover pairing) (carry_agree pairing)

end ExoticS4.KnotBar.ModelPants
