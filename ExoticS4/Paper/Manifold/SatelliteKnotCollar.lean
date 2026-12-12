import ExoticS4.Paper.Manifold.SatelliteGluedExterior
import ExoticS4.Paper.Manifold.SatelliteAnnulusCollar
import TauCeti.Geometry.Manifold.Boundary.BicollarSide

/-!
# Smooth collar of the satellite knot torus

The positive half of the original four-plat bicollar gives smooth coordinates
on the surviving torus of the compact satellite exterior, including depth zero.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff NNReal

noncomputable section

namespace ExoticS4.KnotBar.Satellite.ExteriorComparison

open private TauCeti.IsBicollar.sideChart TauCeti.IsBicollar.collarChart
  TauCeti.IsBicollar.collarPiece TauCeti.IsBicollar.collarPiece_apply_zero
  TauCeti.IsBicollar.isOpenEmbedding_collarPiece TauCeti.IsBicollar.collarChart_apply_collarPiece
  from TauCeti.Geometry.Manifold.Boundary.BicollarSide

/-- The nonnegative half of a bicollar is a smooth chart on the side manifold up
to its zero slice. A preferred chart centered at the foot contains the whole
normal ray over that foot. -/
theorem sideCollar_local {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] {f : N → M} {b : N × ℝ → M} {C : Set M} (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (ho : IsOpen (C \ range f)) :
    letI := hb.sideChartedSpace (n := n) hC ho
    IsManifold (𝓡∂ (n+1)) ∞ C →
      IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n+1)) ∞
        (fun q : N × EuclideanHalfSpace 1 ↦
          (⟨b (q.1,q.2.val 0),by
            change (q.1,q.2.val 0) ∈ b ⁻¹' C
            rw [hC]
            exact ⟨mem_univ _,q.2.property⟩⟩ : C)) := by
  let := hb.sideChartedSpace (n := n) hC ho
  intro hS q
  have : Nonempty (N × EuclideanHalfSpace 1) := ⟨q⟩
  let j := TauCeti.IsBicollar.collarPiece hC
  let foot := j (q.1,0)
  have he : (foot : M) = f q.1 := TauCeti.IsBicollar.collarPiece_apply_zero hb hC q.1
  have hm : (foot : M) ∈ range f := ⟨q.1,he.symm⟩
  let A := chartAt (EuclideanHalfSpace (n+1)) foot
  let B := chartAt (EuclideanSpace ℝ (Fin n)) q.1
  have ha : A = TauCeti.IsBicollar.collarChart (n := n) hC hb q.1 := by
    change TauCeti.IsBicollar.sideChart hb hC ho foot = _
    rw [TauCeti.IsBicollar.sideChart,dite_eq_left hm,hb.injective (hm.choose_spec.trans he)]
  have hj : j q ∈ A.source := by
    rw [ha]
    simp only [TauCeti.IsBicollar.collarChart, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
      OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.refl_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
      mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true]
    exact ⟨mem_range_self q,by
      change (((TauCeti.IsBicollar.isOpenEmbedding_collarPiece hb hC).toOpenPartialHomeomorph _).symm
        (TauCeti.IsBicollar.collarPiece hC q)).1 ∈ B.source
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact mem_chart_source _ _⟩
  have hB := B.isLocalDiffeomorphAt_of_mem_maximalAtlas (I := 𝓡 n) (n := ∞)
    (IsManifold.chart_mem_maximalAtlas q.1) (mem_chart_source _ _)
  have hprod := hB.prodMap ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph q.2)
  have hcomp : IsLocalDiffeomorphAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n+1)) ∞ (A ∘ j) q := by
    rw [show A ∘ j = (EuclideanHalfSpace.collarDiffeomorph (k := ∞) n) ∘
        Prod.map B (id : EuclideanHalfSpace 1 → _) from funext (fun z ↦ by
          change A (j z) = _
          rw [ha]
          exact TauCeti.IsBicollar.collarChart_apply_collarPiece hb hC q.1 z)]
    exact hprod.comp (hg := (EuclideanHalfSpace.collarDiffeomorph (k := ∞) n).isLocalDiffeomorph _)
  exact IsLocalDiffeomorphAt.of_comp_left hcomp
    (A.isLocalDiffeomorphAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas foot) hj)
    (TauCeti.IsBicollar.isOpenEmbedding_collarPiece hb hC).continuous.continuousAt

end ExoticS4.KnotBar.Satellite.ExteriorComparison

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

open private TauCeti.IsSolidTorusLinkNeighborhood.isBicollar_sigma
  TauCeti.IsSolidTorusLinkNeighborhood.preimage_linkExterior_halve
  TauCeti.IsSolidTorusLinkNeighborhood.isOpen_linkExterior_halve_sdiff_range
  from TauCeti.LowDimTopology.SolidTorusNeighborhood.Link.Exterior

open private ExoticS4.KnotBar.Satellite.MarkedSatellite.linkCollar
  ExoticS4.KnotBar.Satellite.MarkedSatellite.linkCollar_ne_crossing
  from ExoticS4.Paper.Manifold.SatelliteAnnulusCollar

/-- Smooth one-sided torus coordinates on the actual compact satellite exterior.
At zero normal depth the chart uses the original knot boundary parametrization. -/
theorem knotBoundaryCollar_local (p : ℕ) (hp : Odd p) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) (𝓡∂ 3) ∞
      (fun q : (Circle × Circle) × EuclideanHalfSpace 1 ↦
        knotBoundaryCollar p hp (q.1,⟨q.2.val 0,q.2.property⟩)) := by
  let := torusChartedSpace
  let : IsManifold (𝓡 2) ∞ (Circle × Circle) :=
    isManifold_prodEuclideanChartedSpace (n := 1) (m := 1) ∞
  let h := FourPlat.tubes_isNeighborhood
  have hs := ExteriorComparison.sideCollar_local (n := 2)
    (TauCeti.IsSolidTorusLinkNeighborhood.isBicollar_sigma h)
    (TauCeti.IsSolidTorusLinkNeighborhood.preimage_linkExterior_halve h)
    (TauCeti.IsSolidTorusLinkNeighborhood.isOpen_linkExterior_halve_sdiff_range h)
    FourPlat.exteriorIsManifold
  let d := prodEuclideanDiffeomorph (𝕜 := ℝ) (n := 1) (m := 1) (M := Circle) (N := Circle) ∞
  have hd := d.symm.isLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
  have hj := (isLocalDiffeomorph_sigmaMk (I := 𝓡 2) (n := ∞) (M := fun _ : Fin 2 ↦ Circle × Circle) 0).prodMap
    (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
  let : ChartedSpace (EuclideanHalfSpace (2+1)) (linkExterior (fun i ↦ FourPlat.tubes i ∘ SolidTorus.halve)) := h.exteriorChartedSpace
  intro q
  exact (((hd q).comp (hg := hj _)).comp (hg := hs _)).comp
    (hg := ExteriorAtlas.fromLink_local p hp _ (fun ⟨u,hu⟩ ↦
      ExoticS4.KnotBar.Satellite.MarkedSatellite.linkCollar_ne_crossing (q.1,⟨q.2.val 0,q.2.property⟩) u hu.symm))

/-- The actual image of the one-sided marked collar is an open neighborhood of the knot torus. -/
def knotCollarOpen (p : ℕ) (hp : Odd p) : Opens (Exterior p hp) :=
  ⟨range (knotBoundaryCollar p hp),(knotBoundaryCollar_isOpenEmbedding p hp).isOpen_range⟩

/-- Smooth product coordinates on the whole open image of the original closed half-cylinder. -/
def knotCollarDiffeomorph (p : ℕ) (hp : Odd p) :
    ((Circle × Circle) × EuclideanHalfSpace 1) ≃ₘ⟮((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1),𝓡∂ 3⟯
      knotCollarOpen p hp := by
  let j (q : (Circle × Circle) × EuclideanHalfSpace 1) : knotCollarOpen p hp :=
    ⟨knotBoundaryCollar p hp (q.1,⟨q.2.val 0,q.2.property⟩),mem_range_self _⟩
  have hj : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ j := fun q ↦
    IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : knotCollarOpen p hp → Exterior p hp))
      (knotBoundaryCollar_local p hp q) (isLocalDiffeomorph_subtype_val _)
      ((knotBoundaryCollar_local p hp).contMDiff.continuous.subtype_mk _).continuousAt
  apply hj.diffeomorphOfBijective
  constructor
  · intro x y he
    have hh := (knotBoundaryCollar_isOpenEmbedding p hp).injective (congrArg Subtype.val he)
    refine Prod.ext ?_ ?_
    · exact congrArg (fun z : (Circle × Circle) × ℝ≥0 ↦ z.1) hh
    apply Subtype.ext
    ext i
    fin_cases i
    exact congrArg (fun z : (Circle × Circle) × ℝ≥0 ↦ (z.2 : ℝ)) hh
  · rintro ⟨_,⟨⟨u,t⟩,rfl⟩⟩
    refine ⟨(u,EuclideanHalfSpace.normalRay t),Subtype.ext (congrArg (knotBoundaryCollar p hp) ?_)⟩
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    exact (EuclideanHalfSpace.normalRay_coe_apply _).trans (max_eq_left t.property)

@[simp] theorem knotCollarDiffeomorph_apply_coe (p : ℕ) (hp : Odd p)
    (q : (Circle × Circle) × EuclideanHalfSpace 1) :
    (knotCollarDiffeomorph p hp q).val = knotBoundaryCollar p hp (q.1,⟨q.2.val 0,q.2.property⟩) := rfl

/-- The original angular parametrization of the surviving satellite torus is smooth
as a map into the compact exterior with boundary. -/
theorem knotBoundary_smooth (p : ℕ) (hp : Odd p) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡∂ 3) ∞ (knotBoundary p hp) := by
  let j (q : (Circle × Circle) × EuclideanHalfSpace 1) :=
    knotBoundaryCollar p hp (q.1,⟨q.2.val 0,q.2.property⟩)
  let zeroSlice (q : Circle × Circle) : (Circle × Circle) × EuclideanHalfSpace 1 := (q,0)
  have he : (knotBoundary p hp : (Circle × Circle) → Exterior p hp) = j ∘ zeroSlice :=
    funext fun q ↦ (knotBoundaryCollar_zero p hp q).symm
  have hz : ContMDiff ((𝓡 1).prod (𝓡 1)) (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ∞ zeroSlice :=
    contMDiff_id.prodMk contMDiff_const
  rw [he]
  exact ((knotBoundaryCollar_local p hp).contMDiff : ContMDiff _ _ ∞ j).comp hz

/-- On the exterior bank of the pants attachment, the actual longitude lift
in the signed chart and the nonnegative normal coordinate give smooth coordinates. -/
theorem annulusExteriorBank_local (p : ℕ) (hp : Odd p) :
    IsLocalDiffeomorph (((𝓡 1).prod 𝓘(ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) ∞
      (fun q : (Circle × ℝ) × EuclideanHalfSpace 1 ↦
        knotBoundaryCollar p hp ((q.1.1,Circle.exp (q.1.2 - 1/2)),⟨q.2.val 0,q.2.property⟩)) := by
  let d : ℝ ≃ₘ[ℝ] ℝ := {
    toFun := fun t ↦ t - 1/2, invFun := fun t ↦ t + 1/2
    left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp
    contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
    contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  have h : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ (fun t : ℝ ↦ Circle.exp (t - 1/2)) :=
    fun t ↦ (d.isLocalDiffeomorph t).comp (hg := TauCeti.isLocalDiffeomorphAt_circleExp _)
  have hprod := ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap h).prodMap
    (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
  exact fun q ↦ (hprod q).comp (hg := knotBoundaryCollar_local p hp _)

end ExoticS4.KnotBar.Satellite.MarkedSatellite
