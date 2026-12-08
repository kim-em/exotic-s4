import ExoticS4.Paper.Manifold.SatelliteGluedExterior
import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Geometry.Manifold.Orientation.Glue
import TauCeti.Geometry.Manifold.Orientation.OpenSubset

/-!
# Orientations of the native satellite exteriors

The selected bicollar charts express the inclusion of each closed sphere exterior as a
composition of regular maps, including at its boundary tori. Each bank of the signed gluing
strip is connected, so the two native orientations can be signed consistently across the torus.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.ExteriorComparison

open private TauCeti.IsBicollar.sideChart TauCeti.IsBicollar.collarChart
  TauCeti.IsBicollar.mem_collarChart_target TauCeti.IsBicollar.collarChart_symm_apply
  TauCeti.IsBicollar.coe_collarPiece from TauCeti.Geometry.Manifold.Boundary.BicollarSide

/-- The actual closed side of a smooth bicollar has a full-rank inclusion at every point. -/
theorem sideInclusion_regular {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 (n+1)) ∞ M] [IsManifold (𝓡 n) ∞ N]
    {f : N → M} {b : N × ℝ → M} {C : Set M} (hb : IsBicollar f b)
    (hbd : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n+1)) ∞ b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (ho : IsOpen (C \ range f)) (x : C) :
    letI := hb.sideChartedSpace (n := n) hC ho
    IsManifold (𝓡∂ (n+1)) ∞ C → IsRegularPoint (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : C → M) x := by
  let := hb.sideChartedSpace (n := n) hC ho
  intro hS
  by_cases hx : (x : M) ∈ range f
  · let A := chartAt (EuclideanHalfSpace (n+1)) x
    let B := chartAt (EuclideanSpace ℝ (Fin n)) hx.choose
    let L := (euclideanHalfSpaceBoundaryNormalEquiv n).symm
    let E := extChartAt (𝓡∂ (n+1)) x
    have ha : A = TauCeti.IsBicollar.collarChart (n := n) hC hb hx.choose := by
      change TauCeti.IsBicollar.sideChart hb hC ho x = _
      rw [TauCeti.IsBicollar.sideChart,dite_eq_left hx]
    have hB : (L (E x)).1 ∈ B.target := by
      have h := A.map_source (mem_chart_source _ x)
      rw [ha] at h
      simpa [L,E,extChartAt_coe,← ha] using TauCeti.IsBicollar.mem_collarChart_target hb hC hx.choose h
    let g := Prod.map B.symm (id : ℝ → ℝ)
    have hg : IsRegularPoint ((𝓡 n).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) g (L (E x)) := by
      apply IsLocalDiffeomorphAt.isRegularPoint (n := ∞) _ (by simp)
      have hB' : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ B.symm (L (E x)).1 :=
        isLocalDiffeomorphAt_of_eqOn (Φ := (B.toPartialDiffeomorph (IsManifold.chart_mem_maximalAtlas hx.choose)).symm) hB (fun _ _ ↦ rfl)
      exact hB'.prodMap
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph _)
    have hE : IsRegularPoint (𝓡∂ (n+1)) (𝓡 (n+1)) E x :=
      (isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).surjective
    have hL : IsRegularPoint (𝓡∂ (n+1)) ((𝓡 n).prod 𝓘(ℝ)) (L ∘ E) x := by
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact (L.isRegularPoint (E x)).comp hE
    have hg' : IsRegularPoint (𝓡∂ (n+1)) ((𝓡 n).prod 𝓘(ℝ)) (g ∘ (L ∘ E)) x := hg.comp (g := L ∘ E) hL
    have h : IsRegularPoint (𝓡∂ (n+1)) (𝓡 (n+1)) (b ∘ (g ∘ (L ∘ E))) x :=
      ((hbd _).isRegularPoint (by simp)).comp (g := g ∘ (L ∘ E)) hg'
    apply h.congr_of_eventuallyEq
    filter_upwards [chart_source_mem_nhds (EuclideanHalfSpace (n+1)) x] with w hw
    have hval := congrArg (fun c : C ↦ (c : M)) (A.left_inv hw)
    symm
    change b (B.symm (L (E w)).1,(L (E w)).2) = (w : M)
    conv_rhs => rw [← hval]
    rw [ha,TauCeti.IsBicollar.collarChart_symm_apply,TauCeti.IsBicollar.coe_collarPiece]
    simp [E,L,← ha,A,B]
  · exact (sideInclusion_local hb hC ho x hS (by rwa [hb.interior_sideChartedSpace hC ho])).isRegularPoint (by simp)


open private ExoticS4.KnotBar.Satellite.FourPlat.collars_local
  ExoticS4.KnotBar.Satellite.NormalFraming.halveBicollar_torus from ExoticS4.Paper.Manifold.SatelliteExteriorAtlas

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

private def sphereOrientation : TauCeti.Manifold.Orientation (𝓡 3) CompanionSphere (Fin 3) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.sphereOrientation

/-- The selected four-plat exterior inherits the sphere orientation up to both boundary tori. -/
def linkOrientation : TauCeti.Manifold.Orientation (𝓡∂ 3) FourPlat.Exterior (Fin 3) := by
  apply sphereOrientation.pullback (FourPlat.exteriorInSphere_smooth.of_le (by simp)) _ (by simp)
  intro x
  let := torusChartedSpace
  let : IsManifold (𝓡 2) ∞ (Circle × Circle) :=
    isManifold_prodEuclideanChartedSpace (n := 1) (m := 1) ∞
  apply (isRegularPoint_iff_isInvertible_mfderiv rfl).mp
  apply sideInclusion_regular
  · exact ExoticS4.KnotBar.Satellite.FourPlat.collars_local
  · exact FourPlat.exteriorIsManifold

/-- The selected companion exterior inherits the sphere orientation up to its peripheral torus. -/
def companionOrientation (p : ℕ) (hp : Odd p) :
    TauCeti.Manifold.Orientation (𝓡∂ 3) (MarkedSatellite.Companion p hp) (Fin 3) := by
  apply sphereOrientation.pullback ((MarkedSatellite.companionInSphere_smooth p hp).of_le (by simp)) _ (by simp)
  intro x
  let := torusChartedSpace
  let : IsManifold (𝓡 2) ∞ (Circle × Circle) :=
    isManifold_prodEuclideanChartedSpace (n := 1) (m := 1) ∞
  apply (isRegularPoint_iff_isInvertible_mfderiv rfl).mp
  apply sideInclusion_regular
  · exact ExoticS4.KnotBar.Satellite.NormalFraming.halveBicollar_torus (companionTube (companionKnot p hp)).peripheralTube_smooth
  · exact MarkedSatellite.companionIsManifold p hp

end ExoticS4.KnotBar.Satellite.ExteriorComparison

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.ExteriorAtlas

open TauCeti.Manifold.Orientation
open private Piece Piece.seam Piece.link Piece.companion Piece.rec Source incl incl_open incl_local incl_cover
  left_ne_right left_overlap right_overlap left_bank_eq right_bank_eq linkOpen companionOpen middleOpen
  midBank midBank_local leftBank leftBank_local rightBank rightBank_local Bank bankDepths StripModel
  from ExoticS4.Paper.Manifold.SatelliteGluedExterior

private abbrev Ori (X : Type*) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] :=
  TauCeti.Manifold.Orientation (𝓡∂ 3) X (Fin 3)

private def carry {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) X] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) 1 X]
    {f : X → M} (hf : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ f) (o : Ori X) (x : X) :=
  _root_.Orientation.map (Fin 3) ((hf x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    (o.orientationAt x)

private theorem matchBank {X Y M : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) X] [ChartedSpace (EuclideanHalfSpace 3) Y]
    [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) 1 X] [IsManifold (𝓡∂ 3) 1 Y]
    {f : X → M} {g : Y → M} (hf : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ f)
    (hg : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ g)
    {l : Bank → X} {r : Bank → Y} (hl : IsLocalDiffeomorph StripModel (𝓡∂ 3) ∞ l)
    (hr : IsLocalDiffeomorph StripModel (𝓡∂ 3) ∞ r)
    (h : ∀ q, f (l q) = g (r q)) (ox : Ori X) (oy : Ori Y) :
    ∃ o : Ori Y, ∀ q, carry hf ox (l q) = carry hg o (r q) := by
  let : PreconnectedSpace bankDepths := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hc : Fintype.card (Fin 3) = Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) := by
    simp [Module.finrank_prod]
  let oA := ox.pullback (hl.contMDiff.of_le (by simp)) (hl.isInvertible_mfderiv (by simp)) hc
  obtain ⟨o,he⟩ : ∃ o : Ori Y, oA = o.pullback (hr.contMDiff.of_le (by simp)) (hr.isInvertible_mfderiv (by simp)) hc := by
    rcases oA.eq_or_eq_neg (oy.pullback (hr.contMDiff.of_le (by simp)) (hr.isInvertible_mfderiv (by simp)) hc) with h | h
    · exact ⟨oy,h⟩
    · exact ⟨-oy,by rw [pullback_neg]; exact h⟩
  refine ⟨o,fun q ↦ ?_⟩
  apply map_orientationAt_eq_of_comp_eventuallyEq hf hg (oP := oA)
    (isOrientationPreservingAt_pullback _ _ _ _ q)
  · rw [he]; exact isOrientationPreservingAt_pullback _ _ _ _ q
  · exact (hl q).mdifferentiableAt (by simp)
  · exact (hr q).mdifferentiableAt (by simp)
  · exact Filter.Eventually.of_forall h

section Cover
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    {J : Type*} {U : J → Type*} [∀ j, TopologicalSpace (U j)] [∀ j, ChartedSpace (EuclideanHalfSpace 3) (U j)]
    [∀ j, IsManifold (𝓡∂ 3) 1 (U j)] (f : ∀ j, U j → M)
    (hf : ∀ j, IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (f j)) (o : ∀ j, Ori (U j))
    (cover : ∀ z, ∃ i x, f i x = z)

private def atCover (z : M) : _root_.Orientation ℝ (TangentSpace (𝓡∂ 3) z) (Fin 3) :=
  carry (hf (cover z).choose) (o _) (cover z).choose_spec.choose

private def orientCover (agree : ∀ i j x y, f i x = f j y → carry (hf i) (o i) x = carry (hf j) (o j) y) :
    Ori M := by
  apply TauCeti.Manifold.Orientation.ofVectorBundleOrientation (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation (by simp)
  refine ⟨atCover f hf o cover,fun z ↦ ?_⟩
  obtain ⟨i,x,rfl⟩ := cover z
  apply (hf i x).eventually_mapOrientation_eq (o i) (atCover f hf o cover)
  refine Filter.Eventually.of_forall fun y ↦ ⟨(hf i y).mfderivToContinuousLinearEquiv (by simp),rfl,?_⟩
  exact agree _ _ _ _ (cover (f i y)).choose_spec.choose_spec.symm

end Cover

/-- The selected link and companion exteriors glue to an oriented smooth satellite
exterior. Their signs on each connected bank are chosen to agree with the signed torus strip. -/
theorem exists_exteriorOrientation (p : ℕ) (hp : Odd p) : Nonempty (TauCeti.Manifold.Orientation (𝓡∂ 3) (Exterior p hp) (Fin 3)) := by
  let m := ExteriorComparison.linkOrientation.restrict middleOpen
  obtain ⟨ol,hL⟩ := matchBank (incl_local p hp Piece.seam) (incl_local p hp Piece.link)
    (midBank_local false) leftBank_local (left_bank_eq p hp) m (ExteriorComparison.linkOrientation.restrict linkOpen)
  obtain ⟨or',hR⟩ := matchBank (incl_local p hp Piece.seam) (incl_local p hp Piece.companion)
    (midBank_local true) (rightBank_local p hp) (right_bank_eq p hp) m
    ((ExteriorComparison.companionOrientation p hp).restrict (companionOpen p hp))
  let o : (j : Piece) → Ori (Source p hp j)
    | Piece.link => ol
    | Piece.companion => or'
    | Piece.seam => m
  have L (x : Source p hp Piece.seam) (y : Source p hp Piece.link) (h : incl p hp Piece.seam x = incl p hp Piece.link y) :
      carry (incl_local p hp Piece.seam) m x = carry (incl_local p hp Piece.link) ol y := by
    obtain ⟨q,rfl,rfl⟩ := left_overlap p hp h
    exact hL q
  have R (x : Source p hp Piece.seam) (y : Source p hp Piece.companion) (h : incl p hp Piece.seam x = incl p hp Piece.companion y) :
      carry (incl_local p hp Piece.seam) m x = carry (incl_local p hp Piece.companion) or' y := by
    obtain ⟨q,rfl,rfl⟩ := right_overlap p hp h
    exact hR q
  refine ⟨orientCover (incl p hp) (incl_local p hp) o (incl_cover p hp) ?_⟩
  intro i j x y h
  by_cases hij : i = j
  · subst j; obtain rfl := (incl_open p hp i).injective h; rfl
  cases i <;> cases j
  case link.companion => exact (left_ne_right p hp _ _ h).elim
  case companion.link => exact (left_ne_right p hp _ _ h.symm).elim
  case seam.link => exact L _ _ h
  case seam.companion => exact R _ _ h
  case link.seam => exact (L _ _ h.symm).symm
  case companion.seam => exact (R _ _ h.symm).symm
  all_goals contradiction

end ExoticS4.KnotBar.Satellite.MarkedSatellite.ExteriorAtlas
