import ExoticS4.Paper.Manifold.PlanarHandlebodyGapCutHomology
import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass
import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Geometry.Manifold.Instances.Sigma
import Mathlib.Algebra.Category.ModuleCat.Products

/-! # The oriented boundary relation in the solid

The relative fundamental class of a cut component has boundary equal to the
sum of its oriented boundary circles. Each of these circles is a specified
end of a real-gap annulus (X 1489–1496).
-/

open Set Topology TauCeti CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open scoped Manifold BigOperators DirectSum

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.KnotBar.PlanarHandlebody

private abbrev intCoefficients := ModuleCat.of ℤ ℤ

private abbrev H1 (X : Type) [TopologicalSpace X] : ModuleCat ℤ :=
  ((singularHomologyFunctor (ModuleCat ℤ) 1).obj intCoefficients).obj (TopCat.of X)

private theorem gapCircleHomologyGenerator_eq :
    ContinuousMap.singularHomologyMap ℤ 1 (AddCircle.homeomorphCircle one_ne_zero).toContinuousMap
      (AddCircle.fundamentalClass 1) = gapCircleHomologyGenerator := by
  rw [AddCircle.fundamentalClass_def, ContinuousMap.singularHomologyMap_loopClass,
    gapCircleHomologyGenerator]
  apply congrArg (HurewiczOne.H₁AddEquivHomology ℤ (TopCat.of Circle))
  apply HurewiczOne.loopClass_eq_of_apply_eq
  intro t
  apply (AddCircle.homeomorphCircle one_ne_zero).symm.injective
  rw [Path.map_coe, Function.comp_apply, Homeomorph.coe_toContinuousMap,
    Homeomorph.symm_apply_apply, AddCircle.zsmulLoop_apply]
  simp [Circle.expLoop, add_zero]

private theorem exists_eq_zsmul_gapCircleHomologyGenerator (z : H1 Circle) :
    ∃ a : ℤ, z = a • gapCircleHomologyGenerator := by
  let e := AddCircle.homeomorphCircle one_ne_zero
  let : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨w, rfl⟩ := (e.toHomotopyEquiv.bijective_singularHomologyMap ℤ 1).2 z
  refine ⟨AddCircle.firstHomologyAddEquiv 1 w, ?_⟩
  change ContinuousMap.singularHomologyMap ℤ 1
    (AddCircle.homeomorphCircle one_ne_zero).toContinuousMap w = _
  conv_lhs => rw [AddCircle.eq_firstHomologyAddEquiv_zsmul_fundamentalClass 1 w]
  rw [map_zsmul, gapCircleHomologyGenerator_eq]

private def circleSummand {ι : Type} (i : ι) : C(Circle, Σ _ : ι, Circle) :=
  ContinuousMap.sigmaMk (X := fun _ : ι ↦ Circle) i

private theorem exists_sigma_circle_homology_sum {ι : Type} [Fintype ι]
    (z : H1 (Σ _ : ι, Circle)) :
    ∃ a : ι → ℤ, z = ∑ i, a i •
      ContinuousMap.singularHomologyMap ℤ 1 (circleSummand i) gapCircleHomologyGenerator := by
  classical
  let X (_ : ι) := TopCat.of Circle
  let hc := isColimitCofanSingularHomology X (ModuleCat ℤ) intCoefficients 1
  let D : ι → ModuleCat.{0} ℤ := fun _ ↦ H1 Circle
  let hd := ModuleCat.coproductCoconeIsColimit D
  let e := hd.coconePointUniqueUpToIso hc
  let w : ⨁ i, ↥(D i) := e.inv z
  choose a ha using fun i : ι ↦ exists_eq_zsmul_gapCircleHomologyGenerator (w i)
  refine ⟨a, ?_⟩
  have hi (i : ι) (x : D i) : e.hom (DirectSum.of (fun i ↦ ↥(D i)) i x) =
      ContinuousMap.singularHomologyMap ℤ 1 (circleSummand i) x := by
    exact congrArg (fun f : D i ⟶ H1 (Σ _ : ι, Circle) ↦ f x)
      (hd.comp_coconePointUniqueUpToIso_hom hc ⟨i⟩)
  calc
    z = e.hom w := (Iso.inv_hom_id_apply e z).symm
    _ = e.hom (∑ i, DirectSum.of (fun i ↦ ↥(D i)) i (w i)) := by rw [DirectSum.sum_univ_of]
    _ = ∑ i, a i • ContinuousMap.singularHomologyMap ℤ 1 (circleSummand i)
        gapCircleHomologyGenerator := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hi, ha i, map_zsmul]

private theorem sigma_circle_local_class_eq_zero {ι : Type}
    {i j : ι} (hne : i ≠ j) (x : H1 Circle) :
    singularHomologyToLocalHomology intCoefficients (⟨i, 1⟩ : Σ _ : ι, Circle) 1
      (ContinuousMap.singularHomologyMap ℤ 1 (circleSummand j) x) = 0 := by
  let A : Set (Σ _ : ι, Circle) := range (circleSummand j)
  let k : C(Circle, A) := ⟨fun u ↦ ⟨circleSummand j u, mem_range_self u⟩,
    (circleSummand j).continuous.subtype_mk _⟩
  have hk : (ContinuousMap.subtypeVal A).comp k = circleSummand j := rfl
  have hn : (⟨i, 1⟩ : Σ _ : ι, Circle) ∉ A := by
    rintro ⟨u, hu⟩
    exact hne (congrArg (fun p : Σ _ : ι, Circle ↦ p.1) hu).symm
  rw [← hk, ContinuousMap.singularHomologyMap_comp]
  exact singularHomologyToLocalHomology_map_subtypeVal_eq_zero_of_notMem
    intCoefficients hn (ContinuousMap.singularHomologyMap ℤ 1 k x)

private theorem exists_signed_sigma_circle_fundamentalClass {ι : Type} [Fintype ι]
    {z : H1 (Σ _ : ι, Circle)} (hz : IsFundamentalClass z) :
    ∃ a : ι → ℤ, (∀ i, a i = 1 ∨ a i = -1) ∧
      z = ∑ i, a i •
        ContinuousMap.singularHomologyMap ℤ 1 (circleSummand i) gapCircleHomologyGenerator := by
  classical
  obtain ⟨a, ha⟩ := exists_sigma_circle_homology_sum z
  refine ⟨a, fun i ↦ ?_, ha⟩
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let x : Σ _ : ι, Circle := ⟨i, 1⟩
  let l := singularHomologyToLocalHomology intCoefficients x 1
  have hloc : l z = a i • l (ContinuousMap.singularHomologyMap ℤ 1
      (circleSummand i) gapCircleHomologyGenerator) := by
    rw [ha, map_sum, Finset.sum_eq_single i, map_zsmul]
    · intro j _ hji
      rw [map_zsmul, sigma_circle_local_class_eq_zero hji.symm]
      exact zsmul_zero _
    · simp
  let e := localHomologySingletonLinearEquiv (E := EuclideanSpace ℝ (Fin 1))
    intCoefficients (by simp : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1)
    (LinearEquiv.refl ℤ ℤ) x
  have hu := (isFundamentalClass_iff_isUnit_of_linearEquiv
    (fun y : Σ _ : ι, Circle ↦ localHomologySingletonLinearEquiv
      (E := EuclideanSpace ℝ (Fin 1)) intCoefficients (by simp) (LinearEquiv.refl ℤ ℤ) y) z).mp hz x
  change IsUnit (e (l z)) at hu
  rw [hloc, map_zsmul, smul_eq_mul] at hu
  have hunit := Int.isUnit_iff_abs_eq.mp (isUnit_of_mul_isUnit_left hu)
  by_cases hnonneg : 0 ≤ a i
  · exact Or.inl ((abs_of_nonneg hnonneg).symm.trans hunit)
  · rw [abs_of_neg (lt_of_not_ge hnonneg)] at hunit
    exact Or.inr (by omega)

private theorem exists_boundaryClass {M X : Type} [TopologicalSpace M] [TopologicalSpace X]
    [T2Space M] [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    {ι : M → X} (hi : IsOpenEmbedding ι)
    (o : HomologicalOrientation M (EuclideanSpace ℝ (Fin 2)) 2)
    (hb : IsCollared (Subtype.val : ↥((range ι)ᶜ : Set X) → X)) :
    ∃ z : H1 (↥((range ι)ᶜ : Set X)), IsFundamentalClass z ∧
      ContinuousMap.singularHomologyMap ℤ 1 (ContinuousMap.subtypeVal _) z = 0 := by
  let P := TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ
  have hr : range ι = (range (Subtype.val : ↥((range ι)ᶜ : Set X) → X))ᶜ := by
    simp only [Subtype.range_coe, compl_compl]
  let orient := o.fundamentalClassRel (by simp) hi hr hb
  let c := (P.uliftIntSingularHomologyIso 2).hom orient
  let z := P.singularHomologyδ intCoefficients 2 1 rfl c
  refine ⟨z, ?_, ?_⟩
  · have hm := o.isFundamentalClass_singularHomologyδ_fundamentalClassRel
        (by simp) hi hr hb
    have htransport := (isFundamentalClass_singularHomologyFunctor_map_app_iff uliftIntIso _).2 hm
    have heq := congrArg (fun f ↦ f.hom orient) (P.singularHomologyδ_comp_uliftInt 2 1 rfl)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at heq
    change IsFundamentalClass z
    rw [← show _ = z from heq]
    exact htransport
  · have heq := congrArg (fun f ↦ f.hom c) (P.singularHomologyδ_comp intCoefficients 2 1 rfl)
    exact heq

/-- The oriented boundary circles of each cut component have signed cuff
classes whose sum in the solid is zero (X 1493–1496). -/
theorem drawingGapCutComponent_signed_boundary_relation {n : ℕ}
    (v : ConnectedComponents (drawingGapCut n)) :
    let _ := Fintype.ofFinite {s : Pants.Edge n × Bool // drawingGapCutSideComponent s.1 s.2 = v}
    ∃ a : {s : Pants.Edge n × Bool // drawingGapCutSideComponent s.1 s.2 = v} → ℤ,
      (∀ s, a s = 1 ∨ a s = -1) ∧
        ∑ s, a s • cuffEndpointDifference s.val.1 = 0 := by
  classical
  let S := {s : Pants.Edge n × Bool // drawingGapCutSideComponent s.1 s.2 = v}
  let _ := Fintype.ofFinite S
  let X := ↥v.opens
  let I := (𝓡∂ 2)
  let M := I.interior X
  let ι : M → X := Subtype.val
  let _ : CompactSpace (drawingGapCut n) :=
    isCompact_iff_compactSpace.mp (isCompact_drawingGapCut n)
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp v.isClopen_opens.1.isCompact
  have hi : IsOpenEmbedding ι :=
    (I.isOpen_interior_of_finiteDimensional X).isOpenEmbedding_subtypeVal
  have hrange : (range ι)ᶜ = I.boundary X := by
    rw [show range ι = _ from I.range_subtypeVal_interior, compl_compl, Subtype.range_coe]
  have hc : IsCollared (Subtype.val : ↥((range ι)ᶜ : Set X) → X) := by
    rw [hrange]
    exact isCollared_subtypeVal_boundary_of_compactSpace
  let o := (drawingGapCutOrientation n).restrict v.opens
  let oi := o.pullback (I.contMDiff_subtypeVal_interior (n := 1)) (fun x ↦ by
    rw [I.mfderiv_subtypeVal_interior]
    exact ⟨ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)), rfl⟩) (by simp)
  let oh := oi.toHomologicalOrientation (by simp)
  obtain ⟨z, hz, hz0⟩ := exists_boundaryClass hi oh hc
  let e : (Σ _ : S, Circle) ≃ₜ ↥((range ι)ᶜ : Set X) :=
    (drawingGapCutComponentBoundaryHomeomorph v).trans (Homeomorph.setCongr hrange.symm)
  let z' := ContinuousMap.singularHomologyMap ℤ 1 e.symm.toContinuousMap z
  have hz' : IsFundamentalClass z' := hz.map_homeomorph e.symm
  obtain ⟨a, ha, hsum⟩ := exists_signed_sigma_circle_fundamentalClass hz'
  let F : C(X, Solid (Pants.genus n)) :=
    ⟨fun x ↦ x.val.val.val, continuous_subtypeVal.comp
      (continuous_subtypeVal.comp continuous_subtypeVal)⟩
  let G := (F.comp (ContinuousMap.subtypeVal ((range ι)ᶜ))).comp e.toContinuousMap
  have hG : ContinuousMap.singularHomologyMap ℤ 1 G z' = 0 := by
    change ContinuousMap.singularHomologyMap ℤ 1 G
      (ContinuousMap.singularHomologyMap ℤ 1 e.symm.toContinuousMap z) = 0
    rw [← ContinuousMap.singularHomologyMap_comp]
    have hcomp : G.comp e.symm.toContinuousMap =
        F.comp (ContinuousMap.subtypeVal ((range ι)ᶜ)) := by
      apply ContinuousMap.ext
      intro x
      change F (e (e.symm x)).val = F x.val
      rw [e.apply_symm_apply]
    rw [hcomp, ContinuousMap.singularHomologyMap_comp, hz0, map_zero]
  let b (s : S) := if drawingGapCuffReversed s.val.1 then -a s else a s
  refine ⟨b, fun s ↦ ?_, ?_⟩
  · rcases ha s with h | h <;> simp [b, h]
  · have h := congrArg (gapHomologyCoordinates n) hG
    rw [hsum, map_sum, map_sum, map_zero] at h
    refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans h
    have hGcomp : G.comp (circleSummand s) =
        drawingGapCollarCircle s.val.1 (if s.val.2 then 1 else -1) := by
      apply ContinuousMap.ext
      intro u
      rfl
    rw [map_zsmul, map_zsmul, ← ContinuousMap.singularHomologyMap_comp, hGcomp,
      drawingGapCollarCircle_homology]
    dsimp [b]
    split <;> simp

end ExoticS4.KnotBar.PlanarHandlebody
