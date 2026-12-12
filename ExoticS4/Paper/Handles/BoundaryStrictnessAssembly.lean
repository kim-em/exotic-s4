/-
Paper X, Corollary 8.4, Theorem 8.5(1)–(3), & Section 13 four-seam replacement chain:
fiber-to-strictness bridge, composable `SewnCofibers` chains, first-jet transfer, and
`CubePageEstimateData` / `CleavedPolygonPackage` assembly wiring (C10/C11).
-/
import ExoticS4.Paper.Handles.RadialThreeCuffTests
import ExoticS4.Paper.Handles.CleavedPolygonAssembly
import ExoticS4.Paper.DetectionAssemblyWiring

/-!
# Handle-Boundary Strictness, Theorem 8.5, and Section 13 Seam-Replacement Chain Assembly

This module bridges the fiberwise cuff-splitting, graph-filtration, first-jet telescope,
and full-cofiber sewing machinery into `PolygonData`, `CleavedPolygonPackage`,
`PageEstimateData`, and `CubePageEstimateData` (Paper X, Sections 8 & 13):

1. **Corollary 8.4 & Theorem 8.5(1)–(2) positive module towers (`PositiveModuleTower`,
   `AlgebraPositiveTower`)**:
   Packages the two-sided outer/inner module filtrations of `PositiveComparison.ofModuleFiltrations`
   and specializes to single-object algebra functors `DGCat.ofAlgebra A → D`, building
   `Handles.PositiveComparison classicalToHandle` (`PolygonData.handlePositive`),
   `jetToSlot` strictness (`PolygonData.thm_8_5_1`, including factored `J_e → C_e → E_e`),
   and `classicalToSeam` strictness (`PolygonData.thm_8_5_2`).
2. **Theorem 8.5(3) fiber-to-strictness bridge (`CuffConeCoordinates`,
   `TestedCuffCone.ofThreeCuff`, `.ofMarkedFibers`, `.ofCuffJets`, `.ofDenseFiber`,
   `.ofRadialConstantCuffs`, `MarkedFiberFiltrationInputs`, `RadialThreeCuffFiltrationInputs`,
   `FullBoundaryFiltration.ofMarkedFibers`, `.ofCuffJets`, `.ofRadialThreeCuff`,
   `LocalizedBoundary.ofMarkedFibers`, `.ofRadialThreeCuff`)**:
   Connects `CuffFiberDescent.cuff_split_tested_of_markedFibers`,
   `BoundaryDensity.cuff_split_of_jets`, `BoundaryDefect.cuff_split_on_fiber`,
   `RadialCuffSplitting.constantCuff_split_tested`, and
   `RadialThreeCuffTests.threeCuff_tested_cohGE` directly into `TestedCuffCone`,
   `FullBoundaryFiltration`, and `LocalizedBoundary.strict`.
3. **First-jet transfer & composable `SeamReplacementChain` (`SeamReplacementStep`,
   `SeamReplacementChain`, `FirstJet.placedNext_quasiIso_comp`)**:
   Proves that invertibility of `FirstJet.placedNext` at the marked object yields a closed
   bidegree `(2, -2)` two-sided homotopy inverse and therefore transfers unconditionally across
   any dg functor and any finite seam chain; defines inductively composable
   `SeamReplacementChain`s (`nil | single | cons`, `append`), propagating strictness, exterior
   slot retention (`Retains`), and first-jet localization transfer uniformly.
4. **Section 13 five-seam tower & `CubePageEstimateData` / `CleavedPolygonPackage` wiring**:
   Packages the 5-step tower (`f1Axis`, `f1Cuff`, `f2Zero`, `f2One`, `f2Two`) into
   `Section13SeamChainData`, provides direct constructors `PageEstimateData.ofSeamChain`,
   `CubePageEstimateData.ofSeamChain`, `CubePageEstimateData.ofSeamChains`, and
   `CleavedPolygonPackage.ofBoundaryStrictness`, and derives `f12_strict`, `f2R_strict`,
   `sector_strict`, Theorem 13.1, and `scalFin_injective`.
-/

noncomputable section

namespace ExoticS4.Handles

open CategoryTheory DGCat GComplex Matrix Spikes.FullBoundaryPants TauCeti
open scoped MatrixGroups PowerSeries TensorProduct

/-! ### Section 1: Positive module towers for Corollary 8.4 & Theorem 8.5(1)–(2) -/

section PositiveTowers

variable {k : Type} [Field k] {C D E : DGCat k}

/-- Two-sided outer and inner module filtrations on the left and right cofibers of a dg functor
`F : C → D`, indexed by graph mark count `p` and coefficient degree `n` with relative bound
`n - p` (Paper X, Proposition 8.3, Corollary 8.4, Theorem 8.5(1)–(2); X l.5155–5174,
5388–5405, 5525–5539). -/
structure PositiveModuleTower (F : C.DGFunctor D) where
  /-- Left graph layer at object `a`, mark count `p`, and coefficient degree `n`. -/
  leftLayer : C.Obj → ℕ → ℕ → C.LeftModule
  /-- Right graph layer at object `a`, mark count `p`, and coefficient degree `n`. -/
  rightLayer : C.Obj → ℕ → ℕ → C.RightModule
  /-- Relative lower bound `n - p` on every left graph layer. -/
  leftLayerBound : ∀ a p n, (leftLayer a p n).HasRelativeBound ((n : ℤ) - p)
  /-- Relative lower bound `n - p` on every right graph layer. -/
  rightLayerBound : ∀ a p n, (rightLayer a p n).HasRelativeBound ((n : ℤ) - p)
  /-- Outer filtration of each left cofiber by positive mark count `p + 1`. -/
  leftOuter : ∀ a, (F.leftCofiber a).Filtration
  /-- Outer filtration of each right cofiber by positive mark count `p + 1`. -/
  rightOuter : ∀ a, (F.rightCofiber a).Filtration
  /-- Inner filtration of each left outer layer by excess degree `n`. -/
  leftInner : ∀ a p, ((leftOuter a).layer p).Filtration
  /-- Inner filtration of each right outer layer by excess degree `n`. -/
  rightInner : ∀ a p, ((rightOuter a).layer p).Filtration
  /-- Identification of left inner layers at the graph index `(p + 1, 2(p + 1) + n)`. -/
  leftIndex : ∀ a p n, (leftInner a p).layer n = leftLayer a (p + 1) (2 * (p + 1) + n)
  /-- Identification of right inner layers at the graph index `(p + 1, 2(p + 1) + n)`. -/
  rightIndex : ∀ a p n, (rightInner a p).layer n = rightLayer a (p + 1) (2 * (p + 1) + n)

/-- Build `PositiveComparison F` from `PositiveModuleTower F` via
`PositiveComparison.ofModuleFiltrations`. -/
def PositiveModuleTower.toPositiveComparison {F : C.DGFunctor D}
    (T : PositiveModuleTower F) : PositiveComparison F :=
  PositiveComparison.ofModuleFiltrations T.leftLayer T.rightLayer
    T.leftLayerBound T.rightLayerBound T.leftOuter T.rightOuter
    T.leftInner T.rightInner T.leftIndex T.rightIndex

/-- Strictness of `F` from `PositiveModuleTower F` (Corollary 8.4 / Theorem 8.5(1)–(2)). -/
theorem PositiveModuleTower.strict {F : C.DGFunctor D} (T : PositiveModuleTower F) :
    F.IsStrict :=
  T.toPositiveComparison.strict

/-- Single-object specialization of `PositiveModuleTower` for an algebra-to-dg-category
functor `F : DGCat.ofAlgebra A → D`. Directly supplies `PolygonData.handlePositive`
(for `classicalToHandle : S_H → R_H`, Corollary 8.4), `PolygonData.thm_8_5_1`
(for `jetToSlot e : J_e → E_e`, Theorem 8.5(1)), and `PolygonData.thm_8_5_2`
(for `classicalToSeam i : S_i → R_i`, Theorem 8.5(2)). -/
structure AlgebraPositiveTower {A : Type} [CommRing A] [Algebra k A]
    (F : (DGCat.ofAlgebra (k := k) A).DGFunctor D) where
  /-- Left graph layer at mark count `p` and coefficient degree `n`. -/
  leftLayer : ℕ → ℕ → (DGCat.ofAlgebra (k := k) A).LeftModule
  /-- Right graph layer at mark count `p` and coefficient degree `n`. -/
  rightLayer : ℕ → ℕ → (DGCat.ofAlgebra (k := k) A).RightModule
  /-- Relative lower bound `n - p` on every left graph layer. -/
  leftLayerBound : ∀ p n, (leftLayer p n).HasRelativeBound ((n : ℤ) - p)
  /-- Relative lower bound `n - p` on every right graph layer. -/
  rightLayerBound : ∀ p n, (rightLayer p n).HasRelativeBound ((n : ℤ) - p)
  /-- Outer module filtration on `F.leftCofiber ()`. -/
  leftOuter : (F.leftCofiber ()).Filtration
  /-- Outer module filtration on `F.rightCofiber ()`. -/
  rightOuter : (F.rightCofiber ()).Filtration
  /-- Inner module filtration on each left outer layer. -/
  leftInner : ∀ p, (leftOuter.layer p).Filtration
  /-- Inner module filtration on each right outer layer. -/
  rightInner : ∀ p, (rightOuter.layer p).Filtration
  /-- Identification of left inner layers at `(p + 1, 2(p + 1) + n)`. -/
  leftIndex : ∀ p n, (leftInner p).layer n = leftLayer (p + 1) (2 * (p + 1) + n)
  /-- Identification of right inner layers at `(p + 1, 2(p + 1) + n)`. -/
  rightIndex : ∀ p n, (rightInner p).layer n = rightLayer (p + 1) (2 * (p + 1) + n)

/-- Promote a single-object `AlgebraPositiveTower` to a general `PositiveModuleTower`. -/
def AlgebraPositiveTower.toPositiveModuleTower {A : Type} [CommRing A] [Algebra k A]
    {F : (DGCat.ofAlgebra (k := k) A).DGFunctor D} (T : AlgebraPositiveTower F) :
    PositiveModuleTower F where
  leftLayer _ := T.leftLayer
  rightLayer _ := T.rightLayer
  leftLayerBound _ := T.leftLayerBound
  rightLayerBound _ := T.rightLayerBound
  leftOuter _ := T.leftOuter
  rightOuter _ := T.rightOuter
  leftInner _ := T.leftInner
  rightInner _ := T.rightInner
  leftIndex _ := T.leftIndex
  rightIndex _ := T.rightIndex

/-- Construct `PositiveComparison F` directly from `AlgebraPositiveTower F`, discharging
`PolygonData.handlePositive` (Corollary 8.4). -/
def AlgebraPositiveTower.toPositiveComparison {A : Type} [CommRing A] [Algebra k A]
    {F : (DGCat.ofAlgebra (k := k) A).DGFunctor D} (T : AlgebraPositiveTower F) :
    PositiveComparison F :=
  T.toPositiveModuleTower.toPositiveComparison

/-- Strictness of `F : DGCat.ofAlgebra A → D` from `AlgebraPositiveTower F`, discharging
`PolygonData.cor_8_4`, `PolygonData.thm_8_5_1`, and `PolygonData.thm_8_5_2`. -/
theorem AlgebraPositiveTower.strict {A : Type} [CommRing A] [Algebra k A]
    {F : (DGCat.ofAlgebra (k := k) A).DGFunctor D} (T : AlgebraPositiveTower F) :
    F.IsStrict :=
  T.toPositiveComparison.strict

/-- Every feasible positive graph layer (`p > 0`, `2p ≤ n`) of an `AlgebraPositiveTower`
has relative lower bound `1` (Corollary 8.4, X l.5391–5393). -/
theorem AlgebraPositiveTower.positive_layer_bound {A : Type} [CommRing A] [Algebra k A]
    {F : (DGCat.ofAlgebra (k := k) A).DGFunctor D} (T : AlgebraPositiveTower F)
    {p n : ℕ} (hp : 0 < p) (hn : 2 * p ≤ n) :
    (T.leftLayer p n).HasRelativeBound 1 ∧ (T.rightLayer p n).HasRelativeBound 1 :=
  ⟨fun M hM => (T.leftLayerBound p n M hM).mono (positive_degree hp hn),
   fun L hL => (T.rightLayerBound p n L hL).mono (positive_degree hp hn)⟩

/-- Zero left module over a dg category `C`, used to pad infeasible `(p, n)` indices when
building `PositiveComparison` directly from inner module bounds. -/
private def zeroLeftModule (C : DGCat k) : C.LeftModule where
  obj _ := GComplex.ofModule (k := k) PUnit
  act _ _ :=
    { f := 0
      comm := LinearMap.ext fun _ => rfl
      deg_le := fun _ _ _ _ => zero_mem _ }
  id_act _ _ := rfl
  act_act _ _ _ _ _ _ := rfl

/-- Zero right module over a dg category `C`, used to pad infeasible `(p, n)` indices. -/
private def zeroRightModule (C : DGCat k) : C.RightModule where
  obj _ := GComplex.ofModule (k := k) PUnit
  act _ _ :=
    { f := 0
      comm := LinearMap.ext fun _ => rfl
      deg_le := fun _ _ _ _ => zero_mem _ }
  act_id _ _ := rfl
  act_act _ _ _ _ _ _ := rfl

private theorem zeroLeftModule_hasRelativeBound (C : DGCat k) (d : ℤ) :
    (zeroLeftModule C).HasRelativeBound d := by
  intro T _
  exact (DGCat.barTensor_acyclic T (zeroLeftModule C) fun _ => by
    intro ξ
    obtain ⟨x, hx, rfl⟩ := (GComplex.ofModule (k := k) PUnit).exists_cls ξ
    exact ((GComplex.ofModule (k := k) PUnit).cls_eq_zero_iff_exists x hx).2 ⟨0, rfl⟩).cohGE d

private theorem zeroRightModule_hasRelativeBound (C : DGCat k) (d : ℤ) :
    (zeroRightModule C).HasRelativeBound d := by
  intro T _
  exact (DGCat.barTensor_acyclic_right (zeroRightModule C) T fun _ => by
    intro ξ
    obtain ⟨x, hx, rfl⟩ := (GComplex.ofModule (k := k) PUnit).exists_cls ξ
    exact ((GComplex.ofModule (k := k) PUnit).cls_eq_zero_iff_exists x hx).2 ⟨0, rfl⟩).cohGE d

/-- Construct `PositiveComparison F` directly from outer/inner module filtrations whose inner
layers satisfy the positive graph bound `p + 1 + n = (2(p + 1) + n) - (p + 1)`, automatically
padding infeasible indices `(p, n)` with the zero module. -/
def PositiveComparison.ofInnerBounds {F : C.DGFunctor D}
    (leftOuter : ∀ a, (F.leftCofiber a).Filtration)
    (rightOuter : ∀ a, (F.rightCofiber a).Filtration)
    (leftInner : ∀ a p, ((leftOuter a).layer p).Filtration)
    (rightInner : ∀ a p, ((rightOuter a).layer p).Filtration)
    (hLeft : ∀ a p n, ((leftInner a p).layer n).HasRelativeBound ((p : ℤ) + 1 + n))
    (hRight : ∀ a p n, ((rightInner a p).layer n).HasRelativeBound ((p : ℤ) + 1 + n)) :
    PositiveComparison F :=
  PositiveComparison.ofModuleFiltrations
    (fun a p n => if 0 < p ∧ 2 * p ≤ n then (leftInner a (p - 1)).layer (n - 2 * p)
      else zeroLeftModule C)
    (fun a p n => if 0 < p ∧ 2 * p ≤ n then (rightInner a (p - 1)).layer (n - 2 * p)
      else zeroRightModule C)
    (fun a p n => by
      split_ifs with h
      · have heq : ((p - 1 : ℕ) : ℤ) + 1 + ((n - 2 * p : ℕ) : ℤ) = (n : ℤ) - p := by omega
        exact heq ▸ hLeft a (p - 1) (n - 2 * p)
      · exact zeroLeftModule_hasRelativeBound C ((n : ℤ) - p))
    (fun a p n => by
      split_ifs with h
      · have heq : ((p - 1 : ℕ) : ℤ) + 1 + ((n - 2 * p : ℕ) : ℤ) = (n : ℤ) - p := by omega
        exact heq ▸ hRight a (p - 1) (n - 2 * p)
      · exact zeroRightModule_hasRelativeBound C ((n : ℤ) - p))
    leftOuter rightOuter leftInner rightInner
    (fun a p n => by
      split_ifs with h
      · rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      · exfalso
        exact h ⟨Nat.succ_pos p, Nat.le_add_right _ _⟩)
    (fun a p n => by
      split_ifs with h
      · rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      · exfalso
        exact h ⟨Nat.succ_pos p, Nat.le_add_right _ _⟩)

/-- Strictness of a factored comparison `F.comp G` from two `PositiveComparison`s when `F` is
surjective on objects, covering Theorem 8.5(1)'s factored slot map `J_e → C_e → E_e`
(X l.5454–5470). -/
theorem PositiveComparison.comp_strict {F : C.DGFunctor D} {G : D.DGFunctor E}
    (PF : PositiveComparison F) (hsurj : Function.Surjective F.obj) (PG : PositiveComparison G) :
    (F.comp G).IsStrict :=
  PF.strict.comp hsurj PG.strict

/-- Strictness of a factored algebra-to-collar-to-slot map `J_e → C_e → E_e` where both
factors carry `AlgebraPositiveTower`s (Theorem 8.5(1), X l.5454–5470). -/
theorem slot_strict_of_collar_towers {J Cring : Type} [CommRing J] [Algebra k J]
    [CommRing Cring] [Algebra k Cring]
    (jetToCollar : (DGCat.ofAlgebra (k := k) J).DGFunctor (DGCat.ofAlgebra (k := k) Cring))
    (collarToSlot : (DGCat.ofAlgebra (k := k) Cring).DGFunctor D)
    (P₁ : AlgebraPositiveTower jetToCollar) (P₂ : AlgebraPositiveTower collarToSlot) :
    (jetToCollar.comp collarToSlot).IsStrict :=
  P₁.toPositiveComparison.comp_strict (fun () => ⟨(), rfl⟩) P₂.toPositiveComparison

end PositiveTowers

/-! ### Section 2: Fiber-to-strictness bridges for Theorem 8.5(3) -/

section FiberToStrictness

variable {k : Type} [Field k]

/-- The geometric coordinate presentation of the exceptional `(1, 2)` cuff-cone layer in
degrees `0, 1, 2` (Paper X l.5591–5605), prior to supplying the splitting witness of the
simultaneous holonomy difference. -/
structure CuffConeCoordinates (E : GComplex k) where
  /-- The coefficient vector space after the local module test. -/
  coefficient : Type
  [add : AddCommGroup coefficient]
  [module : Module k coefficient]
  /-- Transport automorphism along the first oriented edge of the framed pants. -/
  A : coefficient ≃ₗ[k] coefficient
  /-- Transport automorphism along the second oriented edge of the framed pants. -/
  B : coefficient ≃ₗ[k] coefficient
  /-- Read the three suspended cuff edges in total degree zero. -/
  shiftedEdges : E.V →ₗ[k] coefficient × coefficient × coefficient
  /-- Read the pants edges and suspended cuff vertices in degree one. -/
  edgesAndShiftedVertices : E.V →ₗ[k] (coefficient × coefficient) ×
    (coefficient × coefficient × coefficient)
  /-- Read the pants vertex in total degree two. -/
  vertex : E.V →ₗ[k] coefficient
  /-- Vanishing in negative total degrees. -/
  below : ∀ h q, h + q < 0 → E.deg h q = ⊥
  /-- Degree-zero elements are determined by their shifted cuff edges. -/
  zeroDetect : ∀ h q, h + q = 0 → ∀ x ∈ E.deg h q, shiftedEdges x = 0 → x = 0
  /-- Degree-zero differential agrees with `(cuffToPants, -cuffBoundary)`. -/
  zeroFace : ∀ h q, h + q = 0 → ∀ x ∈ E.deg h q,
    let (u, v, w) := shiftedEdges x
    edgesAndShiftedVertices (E.d x) =
      (cuffToPants A.toLinearMap u v w, -cuffBoundary A.toLinearMap B.toLinearMap u v w)
  /-- Degree-one differential agrees with the pants-and-vertex boundary. -/
  oneFace : ∀ h q, h + q = 1 → ∀ x ∈ E.deg h q,
    let ((g, h'), (p, q', r)) := edgesAndShiftedVertices x
    vertex (E.d x) = (A g - g) + (B h' - h') + (p + q' + r)

attribute [instance] CuffConeCoordinates.add CuffConeCoordinates.module

/-- Upgrade `CuffConeCoordinates E` to a `TestedCuffCone E` by supplying a `k`-linear left
inverse of the simultaneous holonomy difference `(A - 1, B - 1)`. -/
def CuffConeCoordinates.toTestedCuffCone {E : GComplex k} (C : CuffConeCoordinates E)
    (leftInverse : C.coefficient × C.coefficient →ₗ[k] C.coefficient)
    (split : ∀ x, leftInverse (C.A x - x, C.B x - x) = x) : TestedCuffCone E where
  coefficient := C.coefficient
  A := C.A
  B := C.B
  shiftedEdges := C.shiftedEdges
  edgesAndShiftedVertices := C.edgesAndShiftedVertices
  vertex := C.vertex
  below := C.below
  zero_detect := C.zeroDetect
  zero_face := C.zeroFace
  one_face := C.oneFace
  leftInverse := leftInverse
  split := split

/-- Canonical `CuffConeCoordinates` on the cellular three-cuff complex `ThreeCuff.complex A B`
for any pair of linear automorphisms `A, B : V ≃ₗ[k] V` (X l.5591–5614). -/
def CuffConeCoordinates.ofThreeCuff {V : Type} [AddCommGroup V] [Module k V]
    (A B : V ≃ₗ[k] V) :
    CuffConeCoordinates (ThreeCuff.complex A.toLinearMap B.toLinearMap) where
  coefficient := V
  A := A
  B := B
  shiftedEdges :=
    { toFun := fun g => g.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  edgesAndShiftedVertices :=
    { toFun := fun g => (g.2.1, g.1.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  vertex :=
    { toFun := fun g => g.2.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  below h q hneg := by
    rw [eq_bot_iff]
    rintro ⟨⟨x, p⟩, ⟨e, t⟩⟩ hx
    obtain ⟨hx0, hp0, he0, ht0⟩ :=
      (ThreeCuff.complex_deg A.toLinearMap B.toLinearMap h q x p e t).mp hx
    rw [Submodule.mem_bot]
    refine Prod.ext (Prod.ext (hx0 (by omega)) (hp0 (by omega)))
      (Prod.ext (he0 (by omega)) (ht0 (by omega)))
  zeroDetect h q hzero := by
    rintro ⟨⟨x, p⟩, ⟨e, t⟩⟩ hx hshift
    obtain ⟨_, hp0, he0, ht0⟩ :=
      (ThreeCuff.complex_deg A.toLinearMap B.toLinearMap h q x p e t).mp hx
    change x = 0 at hshift
    exact Prod.ext (Prod.ext hshift (hp0 (by omega))) (Prod.ext (he0 (by omega)) (ht0 (by omega)))
  zeroFace _ _ _ := by
    rintro ⟨⟨x, p⟩, ⟨e, t⟩⟩ _
    have hd := ThreeCuff.complex_d A.toLinearMap B.toLinearMap x p e t
    exact Prod.ext (congrArg (fun g => g.2.1) hd) (congrArg (fun g => g.1.2) hd)
  oneFace _ _ _ := by
    rintro ⟨⟨x, p⟩, ⟨e, t⟩⟩ _
    have hd := ThreeCuff.complex_d A.toLinearMap B.toLinearMap x p e t
    refine (congrArg (fun g => g.2.2) hd).trans ?_
    change (p.1 + p.2.1 + p.2.2) + ((A e.1 - e.1) + (B e.2 - e.2)) =
      (A e.1 - e.1) + (B e.2 - e.2) + (p.1 + p.2.1 + p.2.2)
    abel

/-- Canonical `TestedCuffCone` on `ThreeCuff.complex A.toLinearMap B.toLinearMap` from any
splitting of `(A - 1, B - 1)`. -/
def TestedCuffCone.ofThreeCuff {V : Type} [AddCommGroup V] [Module k V]
    (A B : V ≃ₗ[k] V) (leftInverse : V × V →ₗ[k] V)
    (split : ∀ x, leftInverse (A x - x, B x - x) = x) :
    TestedCuffCone (ThreeCuff.complex A.toLinearMap B.toLinearMap) :=
  (CuffConeCoordinates.ofThreeCuff A B).toTestedCuffCone leftInverse split

/-- Lift an `R`-linear automorphism `A : W ≃ₗ[R] W` to a `k`-linear automorphism of
`T ⊗[R] W` along a `k`-algebra `R` and scalar tower `k → R → T`. -/
def lTensorEquiv {R W T : Type} [CommRing R] [Algebra k R]
    [AddCommGroup W] [Module R W]
    [AddCommGroup T] [Module R T] [Module k T] [IsScalarTower k R T]
    (A : W ≃ₗ[R] W) : (T ⊗[R] W) ≃ₗ[k] (T ⊗[R] W) :=
  (LinearEquiv.ofLinearMap (A.toLinearMap.lTensor T) (A.symm.toLinearMap.lTensor T)
    (by
      rw [← LinearMap.lTensor_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.lTensor_id])
    (by
      rw [← LinearMap.lTensor_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.lTensor_id])).restrictScalars k

/-- Bridge from `CuffFiberDescent.cuff_split_tested_of_markedFibers` to `TestedCuffCone` on the
cellular three-cuff complex `ThreeCuff.complex` over a finite projective affine chart stage
(Paper X l.5620–5644). -/
def TestedCuffCone.ofMarkedFibers {R W T : Type} [CommRing R] [Algebra k R]
    [AddCommGroup W] [Module R W] [Module.Finite R W] [Module.Projective R W]
    [AddCommGroup T] [Module R T] [Module k T] [IsScalarTower k R T]
    (A B : W ≃ₗ[R] W)
    (F : ∀ (I : Ideal R) [I.IsMaximal],
      HasDenseCuffFiber A.toLinearMap B.toLinearMap (AlgebraicClosure I.ResidueField)) :
    TestedCuffCone (ThreeCuff.complex (lTensorEquiv (k := k) (T := T) A).toLinearMap
      (lTensorEquiv (k := k) (T := T) B).toLinearMap) :=
  let hsplit := cuff_split_tested_of_markedFibers A.toLinearMap B.toLinearMap F T
  TestedCuffCone.ofThreeCuff (lTensorEquiv (k := k) (T := T) A)
    (lTensorEquiv (k := k) (T := T) B) (hsplit.choose.restrictScalars k) hsplit.choose_spec

/-- Bridge from `CuffFiberDescent.cuff_split_tested_of_markedFibers` to `TestedCuffCone E` on
any complex carrying `CuffConeCoordinates` with coefficient space `T ⊗[R] W`. -/
def CuffConeCoordinates.toTestedCuffConeOfMarkedFibers {E : GComplex k}
    {R W T : Type} [CommRing R] [Algebra k R]
    [AddCommGroup W] [Module R W] [Module.Finite R W] [Module.Projective R W]
    [AddCommGroup T] [Module R T] [Module k T] [IsScalarTower k R T]
    (coords : CuffConeCoordinates E)
    (equiv : coords.coefficient ≃ₗ[k] (T ⊗[R] W))
    (A B : W ≃ₗ[R] W)
    (hA : ∀ x, equiv (coords.A x) = A.toLinearMap.lTensor T (equiv x))
    (hB : ∀ x, equiv (coords.B x) = B.toLinearMap.lTensor T (equiv x))
    (F : ∀ (I : Ideal R) [I.IsMaximal],
      HasDenseCuffFiber A.toLinearMap B.toLinearMap (AlgebraicClosure I.ResidueField)) :
    TestedCuffCone E :=
  let hsplit := cuff_split_tested_of_markedFibers A.toLinearMap B.toLinearMap F T
  let s : (T ⊗[R] W) × (T ⊗[R] W) →ₗ[k] (T ⊗[R] W) := hsplit.choose.restrictScalars k
  coords.toTestedCuffCone
    (equiv.symm.toLinearMap.comp (s.comp (equiv.toLinearMap.prodMap equiv.toLinearMap)))
    fun x => by
      change equiv.symm (hsplit.choose (equiv (coords.A x - x), equiv (coords.B x - x))) = x
      rw [map_sub, map_sub, hA x, hB x, hsplit.choose_spec (equiv x), equiv.symm_apply_apply]

/-- Bridge from `BoundaryDensity.cuff_split_of_jets` (finite-jet density on a rational
coefficient stage of the degree-two annular defect) to `TestedCuffCone` on `ThreeCuff.complex`
(Paper X l.5615–5644). -/
def TestedCuffCone.ofCuffJets {C : DGCat k} {one : C.Obj}
    (D : Annular.DefectRealization C one) (invariants : D.InvariantsVanish)
    (W : ComoduleCat k (ArcGroup.PGL2Arc k)) (ι : W ⟶ D.cuffCoefficient)
    (hι : Function.Injective ι) (a b : ArcGroup.PGL2Arc k →ₐ[k] k)
    (A B : W ≃ₗ[k] W)
    (hA : A.toLinearMap = Annular.DefectRealization.cuffHolonomy W a)
    (hB : B.toLinearMap = Annular.DefectRealization.cuffHolonomy W b)
    (hdense : ∀ N, Annular.DefectRealization.CuffJetPairDense a b N) :
    TestedCuffCone (ThreeCuff.complex A.toLinearMap B.toLinearMap) :=
  let hsplit := Annular.DefectRealization.cuff_split_of_jets D invariants W ι hι a b hdense
  TestedCuffCone.ofThreeCuff A B hsplit.choose fun x => by
    change hsplit.choose (A.toLinearMap x - x, B.toLinearMap x - x) = x
    rw [hA, hB]
    exact hsplit.choose_spec x

/-- Bridge from `BoundaryDensity.cuff_split_of_jets` to `TestedCuffCone E` on any complex
with `CuffConeCoordinates`. -/
def CuffConeCoordinates.toTestedCuffConeOfCuffJets {E : GComplex k} {C : DGCat k} {one : C.Obj}
    (coords : CuffConeCoordinates E)
    (D : Annular.DefectRealization C one) (invariants : D.InvariantsVanish)
    (W : ComoduleCat k (ArcGroup.PGL2Arc k)) (ι : W ⟶ D.cuffCoefficient)
    (hι : Function.Injective ι) (a b : ArcGroup.PGL2Arc k →ₐ[k] k)
    (equiv : coords.coefficient ≃ₗ[k] W)
    (hA : ∀ x, equiv (coords.A x) = Annular.DefectRealization.cuffHolonomy W a (equiv x))
    (hB : ∀ x, equiv (coords.B x) = Annular.DefectRealization.cuffHolonomy W b (equiv x))
    (hdense : ∀ N, Annular.DefectRealization.CuffJetPairDense a b N) :
    TestedCuffCone E :=
  let hsplit := Annular.DefectRealization.cuff_split_of_jets D invariants W ι hι a b hdense
  coords.toTestedCuffCone
    (equiv.symm.toLinearMap.comp (hsplit.choose.comp (equiv.toLinearMap.prodMap equiv.toLinearMap)))
    fun x => by
      change equiv.symm (hsplit.choose (equiv (coords.A x - x), equiv (coords.B x - x))) = x
      rw [map_sub, map_sub, hA x, hB x, hsplit.choose_spec (equiv x), equiv.symm_apply_apply]

/-- Bridge from `BoundaryDefect.cuff_split_on_fiber` and `cuff_mem_fixed_of_dense` (including
density produced by `CuffKernelSplitting.cuffPairDense_of_matrixKernels` or
`BoundaryDensity.cuffPairDense_of_jets`) to `TestedCuffCone` on `ThreeCuff.complex`
(Paper X l.5615–5644). -/
def TestedCuffCone.ofDenseFiber {C : DGCat k} {one : C.Obj}
    (D : Annular.DefectRealization C one) (invariants : D.InvariantsVanish)
    (W : ComoduleCat k (ArcGroup.PGL2Arc k)) (ι : W ⟶ D.cuffCoefficient)
    (hι : Function.Injective ι) (a b : ArcGroup.PGL2Arc k →ₐ[k] k)
    (A B : W ≃ₗ[k] W)
    (hA : A.toLinearMap = Annular.DefectRealization.cuffHolonomy W a)
    (hB : B.toLinearMap = Annular.DefectRealization.cuffHolonomy W b)
    (hdense : Annular.DefectRealization.CuffPairDense a b) :
    TestedCuffCone (ThreeCuff.complex A.toLinearMap B.toLinearMap) :=
  let hsplit := D.cuff_split_on_fiber invariants W ι hι a b
    (fun _ => Annular.DefectRealization.cuff_mem_fixed_of_dense W hdense)
  TestedCuffCone.ofThreeCuff A B hsplit.choose fun x => by
    change hsplit.choose (A.toLinearMap x - x, B.toLinearMap x - x) = x
    rw [hA, hB]
    exact hsplit.choose_spec x

/-- Conjugation by `a ∈ SL₂(R)` on the traceless adjoint stage is invertible with inverse
`adjointCuffTransport a⁻¹`. -/
def adjointCuffTransportEquiv {R : Type} [CommRing R] (a : SpecialLinearGroup (Fin 2) R) :
    AdjointCuffStage R ≃ₗ[R] AdjointCuffStage R :=
  LinearEquiv.ofLinearMap (adjointCuffTransport a) (adjointCuffTransport a⁻¹)
    (LinearMap.ext fun x => Subtype.ext <| by
      change (a.val * ((↑(a⁻¹) : Matrix (Fin 2) (Fin 2) R) * x.val *
        (↑((a⁻¹)⁻¹) : Matrix (Fin 2) (Fin 2) R))) * (↑(a⁻¹) : Matrix (Fin 2) (Fin 2) R) = x.val
      have h1 : a.val * (↑(a⁻¹) : Matrix (Fin 2) (Fin 2) R) = 1 :=
        congrArg (fun g : SpecialLinearGroup (Fin 2) R => g.val) (mul_inv_cancel a)
      rw [inv_inv, ← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one])
    (LinearMap.ext fun x => Subtype.ext <| by
      change ((↑(a⁻¹) : Matrix (Fin 2) (Fin 2) R) * (a.val * x.val *
        (↑(a⁻¹) : Matrix (Fin 2) (Fin 2) R))) * (↑((a⁻¹)⁻¹) : Matrix (Fin 2) (Fin 2) R) = x.val
      have h1 : (↑(a⁻¹) : Matrix (Fin 2) (Fin 2) R) * a.val = 1 :=
        congrArg (fun g : SpecialLinearGroup (Fin 2) R => g.val) (inv_mul_cancel a)
      rw [inv_inv, ← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one])

/-- Constant cuff transport on the radial weight-one stage is a linear automorphism with
inverse `B.constantCuffTransport a⁻¹`. -/
def constantCuffTransportEquiv {C : DGCat k} {one : C.Obj}
    {D : Annular.DefectRealization C one} (B : Annular.RadialBoundary D)
    (a : SpecialLinearGroup (Fin 2) k) :
    B.weightOneCuffStage ≃ₗ[k] B.weightOneCuffStage :=
  B.adjoint.trans ((adjointCuffTransportEquiv a).trans B.adjoint.symm)

theorem constantCuffTransportEquiv_toLinearMap {C : DGCat k} {one : C.Obj}
    {D : Annular.DefectRealization C one} (B : Annular.RadialBoundary D)
    (a : SpecialLinearGroup (Fin 2) k) :
    (constantCuffTransportEquiv B a).toLinearMap = B.constantCuffTransport a :=
  rfl

/-- Bridge from `RadialCuffSplitting.constantCuff_split_tested` /
`RadialThreeCuffTests.threeCuff_tested_cohGE` to `TestedCuffCone` on the tested cellular
three-cuff complex `ThreeCuff.complex ((B.constantCuffTransport a).lTensor T) ...`
(Paper X l.4721–4742, 5591–5614, 5638–5644). -/
def TestedCuffCone.ofRadialConstantCuffs [Invertible (2 : k)] {C : DGCat k} {one : C.Obj}
    {D : Annular.DefectRealization C one} (B : Annular.RadialBoundary D)
    (a b : SpecialLinearGroup (Fin 2) k)
    (h : IsUnit ((Characters.SL2.tr a ^ 2 + Characters.SL2.tr b ^ 2 +
      Characters.SL2.tr (a * b) ^ 2 - 4) ^ 2 -
      Characters.SL2.tr a ^ 2 * Characters.SL2.tr b ^ 2 * Characters.SL2.tr (a * b) ^ 2))
    (T : Type) [AddCommGroup T] [Module k T] :
    TestedCuffCone (ThreeCuff.complex ((B.constantCuffTransport a).lTensor T)
      ((B.constantCuffTransport b).lTensor T)) :=
  let hsplit := B.constantCuff_split_tested a b h T
  TestedCuffCone.ofThreeCuff
    (lTensorEquiv (k := k) (T := T) (constantCuffTransportEquiv B a))
    (lTensorEquiv (k := k) (T := T) (constantCuffTransportEquiv B b))
    hsplit.choose hsplit.choose_spec

/-- Consistency check: `TestedCuffCone.ofRadialConstantCuffs.cohGE` recovers the tested
three-cuff estimate `RadialBoundary.threeCuff_tested_cohGE`. -/
theorem testedCuffCone_ofRadialConstantCuffs_cohGE [Invertible (2 : k)] {C : DGCat k}
    {one : C.Obj} {D : Annular.DefectRealization C one} (B : Annular.RadialBoundary D)
    (a b : SpecialLinearGroup (Fin 2) k)
    (h : IsUnit ((Characters.SL2.tr a ^ 2 + Characters.SL2.tr b ^ 2 +
      Characters.SL2.tr (a * b) ^ 2 - 4) ^ 2 -
      Characters.SL2.tr a ^ 2 * Characters.SL2.tr b ^ 2 * Characters.SL2.tr (a * b) ^ 2))
    (T : Type) [AddCommGroup T] [Module k T] :
    (ThreeCuff.complex ((B.constantCuffTransport a).lTensor T)
      ((B.constantCuffTransport b).lTensor T)).CohGE 1 :=
  (TestedCuffCone.ofRadialConstantCuffs B a b h T).cohGE

/-- Over a field, `GComplex.QuasiIsomorphic` is transitive (via `QuasiIsomorphic.toHom` from
`CleavedPolygonAssembly`). -/
theorem quasiIsomorphic_trans {A B C : GComplex k}
    (h₁ : GComplex.QuasiIsomorphic A B) (h₂ : GComplex.QuasiIsomorphic B C) :
    GComplex.QuasiIsomorphic A C :=
  ⟨A, GComplex.Hom.id A, h₂.toHom.comp h₁.toHom,
    (GComplex.Hom.id A).quasiIso_of_bijective Function.bijective_id,
    GComplex.Hom.QuasiIso.comp h₂.toHom_quasiIso h₁.toHom_quasiIso⟩

/-- Replace the exceptional `(0, 0)` layer of a `DoubleFiltered` complex by any
quasi-isomorphic model `E₀`, leaving every non-exceptional layer unchanged. -/
theorem doubleFiltered_replaceZeroZero {A E₀ : GComplex k} {g : ℕ → ℕ → GComplex k}
    (h : GComplex.DoubleFiltered A g) (h₀ : GComplex.QuasiIsomorphic E₀ (g 0 0)) :
    GComplex.DoubleFiltered A (fun p n => if p = 0 ∧ n = 0 then E₀ else g p n) := by
  obtain ⟨F, ⟨F₀, h00, h0n⟩, hp⟩ := h
  refine ⟨F, ⟨F₀, ?_, fun n => ?_⟩, fun p => ?_⟩
  · simpa using quasiIsomorphic_trans h₀ h00
  · simpa using h0n n
  · simpa using hp p

/-- Assemble a `FullBoundaryFiltration f` when the exceptional `(0, 0)` associated layers on
both sides are quasi-isomorphic to complexes carrying `TestedCuffCone`s, while every
non-exceptional layer `(p, n) ≠ (0, 0)` satisfies the positive graph bound `p + n`
(Theorem 8.5(3), X l.5587–5644, 5714–5715). -/
def FullBoundaryFiltration.ofExceptionalModel {C D : DGCat k} {f : C.DGFunctor D}
    (leftLayer : C.Obj → C.RightModule → ℕ → ℕ → GComplex k)
    (rightLayer : C.Obj → C.LeftModule → ℕ → ℕ → GComplex k)
    (leftFiltration : ∀ a T, T.CohGE 0 →
      GComplex.DoubleFiltered (DGCat.barTensor T (f.leftCofiber a)) (leftLayer a T))
    (rightFiltration : ∀ a T, T.CohGE 0 →
      GComplex.DoubleFiltered (DGCat.barTensor (f.rightCofiber a) T) (rightLayer a T))
    (leftModel : C.Obj → (T : C.RightModule) → T.CohGE 0 → GComplex k)
    (rightModel : C.Obj → (T : C.LeftModule) → T.CohGE 0 → GComplex k)
    (leftQI : ∀ a T (hT : T.CohGE 0),
      GComplex.QuasiIsomorphic (leftModel a T hT) (leftLayer a T 0 0))
    (rightQI : ∀ a T (hT : T.CohGE 0),
      GComplex.QuasiIsomorphic (rightModel a T hT) (rightLayer a T 0 0))
    (leftCuff : ∀ a T (hT : T.CohGE 0), TestedCuffCone (leftModel a T hT))
    (rightCuff : ∀ a T (hT : T.CohGE 0), TestedCuffCone (rightModel a T hT))
    (leftOrdinary : ∀ a T, T.CohGE 0 → ∀ p n, (p, n) ≠ (0, 0) →
      (leftLayer a T p n).CohGE ((p : ℤ) + n))
    (rightOrdinary : ∀ a T, T.CohGE 0 → ∀ p n, (p, n) ≠ (0, 0) →
      (rightLayer a T p n).CohGE ((p : ℤ) + n)) :
    FullBoundaryFiltration f where
  leftLayer a T p n :=
    if p = 0 ∧ n = 0 then
      @dite _ (T.CohGE 0) (Classical.propDecidable _)
        (fun hT => leftModel a T hT) (fun _ => leftLayer a T 0 0)
    else leftLayer a T p n
  rightLayer a T p n :=
    if p = 0 ∧ n = 0 then
      @dite _ (T.CohGE 0) (Classical.propDecidable _)
        (fun hT => rightModel a T hT) (fun _ => rightLayer a T 0 0)
    else rightLayer a T p n
  leftFiltration a T hT := by
    have hrep := doubleFiltered_replaceZeroZero (leftFiltration a T hT) (leftQI a T hT)
    have hfun :
        (fun p n => if p = 0 ∧ n = 0 then leftModel a T hT else leftLayer a T p n) =
        (fun p n => if p = 0 ∧ n = 0 then
          @dite _ (T.CohGE 0) (Classical.propDecidable _)
            (fun hT' => leftModel a T hT') (fun _ => leftLayer a T 0 0)
        else leftLayer a T p n) := by
      funext p n
      by_cases h : p = 0 ∧ n = 0 <;> simp [h, hT]
    rwa [← hfun]
  rightFiltration a T hT := by
    have hrep := doubleFiltered_replaceZeroZero (rightFiltration a T hT) (rightQI a T hT)
    have hfun :
        (fun p n => if p = 0 ∧ n = 0 then rightModel a T hT else rightLayer a T p n) =
        (fun p n => if p = 0 ∧ n = 0 then
          @dite _ (T.CohGE 0) (Classical.propDecidable _)
            (fun hT' => rightModel a T hT') (fun _ => rightLayer a T 0 0)
        else rightLayer a T p n) := by
      funext p n
      by_cases h : p = 0 ∧ n = 0 <;> simp [h, hT]
    rwa [← hfun]
  leftCuff a T hT := by
    simpa only [and_self, ↓reduceIte, ↓reduceDIte, hT] using leftCuff a T hT
  rightCuff a T hT := by
    simpa only [and_self, ↓reduceIte, ↓reduceDIte, hT] using rightCuff a T hT
  leftOrdinary a T hT p n hne := by
    have hnot : ¬(p = 0 ∧ n = 0) := fun ⟨hp, hn⟩ => hne (Prod.ext hp hn)
    simpa only [hnot, ↓reduceIte] using leftOrdinary a T hT p n hne
  rightOrdinary a T hT p n hne := by
    have hnot : ¬(p = 0 ∧ n = 0) := fun ⟨hp, hn⟩ => hne (Prod.ext hp hn)
    simpa only [hnot, ↓reduceIte] using rightOrdinary a T hT p n hne

/-- Bundled marked-geometric-fiber filtration inputs for a full-boundary comparison `f : C → D`,
comparing the exceptional `(0, 0)` layer on both sides to the cellular three-cuff complex over
a finite projective affine chart stage `W` with dense maximal geometric fibers
(`CuffFiberDescent.cuff_split_tested_of_markedFibers`, Theorem 8.5(3), X l.5587–5644). -/
structure MarkedFiberFiltrationInputs {C D : DGCat k} (f : C.DGFunctor D) where
  /-- Affine chart ring on which the finite projective coefficient stage lives. -/
  chart : Type
  [chartRing : CommRing chart]
  [chartAlg : Algebra k chart]
  /-- Finite projective coefficient stage over `chart`. -/
  stage : Type
  [stageAdd : AddCommGroup stage]
  [stageMod : Module chart stage]
  [stageFinite : Module.Finite chart stage]
  [stageProj : Module.Projective chart stage]
  /-- First oriented cuff transport automorphism on `stage`. -/
  A : stage ≃ₗ[chart] stage
  /-- Second oriented cuff transport automorphism on `stage`. -/
  B : stage ≃ₗ[chart] stage
  /-- Density of the marked cuff pair on every maximal geometric fiber of `chart`. -/
  denseFibers : ∀ (I : Ideal chart) [I.IsMaximal],
    HasDenseCuffFiber A.toLinearMap B.toLinearMap (AlgebraicClosure I.ResidueField)
  /-- Associated layers of the left cofiber double filtration. -/
  leftLayer : C.Obj → C.RightModule → ℕ → ℕ → GComplex k
  /-- Associated layers of the right cofiber double filtration. -/
  rightLayer : C.Obj → C.LeftModule → ℕ → ℕ → GComplex k
  /-- Exhaustive double filtration on each tested left cofiber. -/
  leftFiltration : ∀ a T, T.CohGE 0 →
    GComplex.DoubleFiltered (DGCat.barTensor T (f.leftCofiber a)) (leftLayer a T)
  /-- Exhaustive double filtration on each tested right cofiber. -/
  rightFiltration : ∀ a T, T.CohGE 0 →
    GComplex.DoubleFiltered (DGCat.barTensor (f.rightCofiber a) T) (rightLayer a T)
  /-- Local chart-module test factor for the exceptional left `(0, 0)` layer. -/
  leftCoeff : C.Obj → C.RightModule → Type
  [leftCoeffAdd : ∀ a T, AddCommGroup (leftCoeff a T)]
  [leftCoeffMod : ∀ a T, Module chart (leftCoeff a T)]
  [leftCoeffKMod : ∀ a T, Module k (leftCoeff a T)]
  [leftCoeffTower : ∀ a T, IsScalarTower k chart (leftCoeff a T)]
  /-- Local chart-module test factor for the exceptional right `(0, 0)` layer. -/
  rightCoeff : C.Obj → C.LeftModule → Type
  [rightCoeffAdd : ∀ a T, AddCommGroup (rightCoeff a T)]
  [rightCoeffMod : ∀ a T, Module chart (rightCoeff a T)]
  [rightCoeffKMod : ∀ a T, Module k (rightCoeff a T)]
  [rightCoeffTower : ∀ a T, IsScalarTower k chart (rightCoeff a T)]
  /-- Quasi-isomorphism identifying the exceptional left `(0, 0)` layer with `ThreeCuff.complex`. -/
  leftQI : ∀ a T, T.CohGE 0 →
    GComplex.QuasiIsomorphic
      (ThreeCuff.complex (lTensorEquiv (k := k) (T := leftCoeff a T) A).toLinearMap
        (lTensorEquiv (k := k) (T := leftCoeff a T) B).toLinearMap)
      (leftLayer a T 0 0)
  /-- Quasi-isomorphism identifying the right `(0, 0)` layer with `ThreeCuff.complex`. -/
  rightQI : ∀ a T, T.CohGE 0 →
    GComplex.QuasiIsomorphic
      (ThreeCuff.complex (lTensorEquiv (k := k) (T := rightCoeff a T) A).toLinearMap
        (lTensorEquiv (k := k) (T := rightCoeff a T) B).toLinearMap)
      (rightLayer a T 0 0)
  /-- Graph lower bound `p + n` on every non-exceptional left layer `(p, n) ≠ (0, 0)`. -/
  leftOrdinary : ∀ a T, T.CohGE 0 → ∀ p n, (p, n) ≠ (0, 0) →
    (leftLayer a T p n).CohGE ((p : ℤ) + n)
  /-- Graph lower bound `p + n` on every non-exceptional right layer `(p, n) ≠ (0, 0)`. -/
  rightOrdinary : ∀ a T, T.CohGE 0 → ∀ p n, (p, n) ≠ (0, 0) →
    (rightLayer a T p n).CohGE ((p : ℤ) + n)

attribute [instance] MarkedFiberFiltrationInputs.chartRing MarkedFiberFiltrationInputs.chartAlg
  MarkedFiberFiltrationInputs.stageAdd MarkedFiberFiltrationInputs.stageMod
  MarkedFiberFiltrationInputs.stageFinite MarkedFiberFiltrationInputs.stageProj
  MarkedFiberFiltrationInputs.leftCoeffAdd MarkedFiberFiltrationInputs.leftCoeffMod
  MarkedFiberFiltrationInputs.leftCoeffKMod MarkedFiberFiltrationInputs.leftCoeffTower
  MarkedFiberFiltrationInputs.rightCoeffAdd MarkedFiberFiltrationInputs.rightCoeffMod
  MarkedFiberFiltrationInputs.rightCoeffKMod MarkedFiberFiltrationInputs.rightCoeffTower

/-- Assemble `FullBoundaryFiltration f` from `MarkedFiberFiltrationInputs f` via
`CuffFiberDescent.cuff_split_tested_of_markedFibers`. -/
def FullBoundaryFiltration.ofMarkedFibers {C D : DGCat k} {f : C.DGFunctor D}
    (I : MarkedFiberFiltrationInputs f) : FullBoundaryFiltration f :=
  FullBoundaryFiltration.ofExceptionalModel I.leftLayer I.rightLayer I.leftFiltration
    I.rightFiltration
    (fun a T _ => ThreeCuff.complex (lTensorEquiv (k := k) (T := I.leftCoeff a T) I.A).toLinearMap
      (lTensorEquiv (k := k) (T := I.leftCoeff a T) I.B).toLinearMap)
    (fun a T _ => ThreeCuff.complex (lTensorEquiv (k := k) (T := I.rightCoeff a T) I.A).toLinearMap
      (lTensorEquiv (k := k) (T := I.rightCoeff a T) I.B).toLinearMap)
    I.leftQI I.rightQI
    (fun a T _ => TestedCuffCone.ofMarkedFibers (k := k) (T := I.leftCoeff a T)
      I.A I.B I.denseFibers)
    (fun a T _ => TestedCuffCone.ofMarkedFibers (k := k) (T := I.rightCoeff a T)
      I.A I.B I.denseFibers)
    I.leftOrdinary I.rightOrdinary

/-- Direct strictness of `f` from `MarkedFiberFiltrationInputs f` (Theorem 8.5(3)). -/
theorem MarkedFiberFiltrationInputs.strict {C D : DGCat k} {f : C.DGFunctor D}
    (I : MarkedFiberFiltrationInputs f) : f.IsStrict :=
  (FullBoundaryFiltration.ofMarkedFibers I).strict

/-- Bundled radial-three-cuff filtration inputs for `f : C → D`, comparing the exceptional
`(0, 0)` layer on both sides to the tested radial three-cuff complex
(`RadialThreeCuffTests.threeCuff_tested_cohGE` / `RadialCuffSplitting.constantCuff_split_tested`,
Paper X l.4721–4742, 5591–5644). -/
structure RadialThreeCuffFiltrationInputs [Invertible (2 : k)] {C D : DGCat k}
    (f : C.DGFunctor D) where
  /-- Ambient annular dg category. -/
  annCat : DGCat k
  /-- Distinguished unit object of `annCat`. -/
  annUnit : annCat.Obj
  /-- Defect realization on `annCat`. -/
  defect : Annular.DefectRealization annCat annUnit
  /-- Radial boundary realization on `defect`. -/
  radial : Annular.RadialBoundary defect
  /-- First constant cuff holonomy in `SL₂(k)`. -/
  a : SpecialLinearGroup (Fin 2) k
  /-- Second constant cuff holonomy in `SL₂(k)`. -/
  b : SpecialLinearGroup (Fin 2) k
  /-- Invertibility of the pants reducibility divisor at `(a, b)`. -/
  nonreducible : IsUnit ((Characters.SL2.tr a ^ 2 + Characters.SL2.tr b ^ 2 +
    Characters.SL2.tr (a * b) ^ 2 - 4) ^ 2 -
    Characters.SL2.tr a ^ 2 * Characters.SL2.tr b ^ 2 * Characters.SL2.tr (a * b) ^ 2)
  /-- Associated layers of the left cofiber double filtration. -/
  leftLayer : C.Obj → C.RightModule → ℕ → ℕ → GComplex k
  /-- Associated layers of the right cofiber double filtration. -/
  rightLayer : C.Obj → C.LeftModule → ℕ → ℕ → GComplex k
  /-- Exhaustive double filtration on each tested left cofiber. -/
  leftFiltration : ∀ obj T, T.CohGE 0 →
    GComplex.DoubleFiltered (DGCat.barTensor T (f.leftCofiber obj)) (leftLayer obj T)
  /-- Exhaustive double filtration on each tested right cofiber. -/
  rightFiltration : ∀ obj T, T.CohGE 0 →
    GComplex.DoubleFiltered (DGCat.barTensor (f.rightCofiber obj) T) (rightLayer obj T)
  /-- Local `k`-module test factor for the exceptional left `(0, 0)` layer. -/
  leftCoeff : C.Obj → C.RightModule → Type
  [leftCoeffAdd : ∀ obj T, AddCommGroup (leftCoeff obj T)]
  [leftCoeffMod : ∀ obj T, Module k (leftCoeff obj T)]
  /-- Local `k`-module test factor for the exceptional right `(0, 0)` layer. -/
  rightCoeff : C.Obj → C.LeftModule → Type
  [rightCoeffAdd : ∀ obj T, AddCommGroup (rightCoeff obj T)]
  [rightCoeffMod : ∀ obj T, Module k (rightCoeff obj T)]
  /-- Quasi-isomorphism identifying the exceptional left `(0, 0)` layer with the radial cone. -/
  leftQI : ∀ obj T, T.CohGE 0 →
    GComplex.QuasiIsomorphic
      (ThreeCuff.complex ((radial.constantCuffTransport a).lTensor (leftCoeff obj T))
        ((radial.constantCuffTransport b).lTensor (leftCoeff obj T)))
      (leftLayer obj T 0 0)
  /-- Quasi-isomorphism identifying the exceptional right `(0, 0)` layer with the radial cone. -/
  rightQI : ∀ obj T, T.CohGE 0 →
    GComplex.QuasiIsomorphic
      (ThreeCuff.complex ((radial.constantCuffTransport a).lTensor (rightCoeff obj T))
        ((radial.constantCuffTransport b).lTensor (rightCoeff obj T)))
      (rightLayer obj T 0 0)
  /-- Graph lower bound `p + n` on every non-exceptional left layer `(p, n) ≠ (0, 0)`. -/
  leftOrdinary : ∀ obj T, T.CohGE 0 → ∀ p n, (p, n) ≠ (0, 0) →
    (leftLayer obj T p n).CohGE ((p : ℤ) + n)
  /-- Graph lower bound `p + n` on every non-exceptional right layer `(p, n) ≠ (0, 0)`. -/
  rightOrdinary : ∀ obj T, T.CohGE 0 → ∀ p n, (p, n) ≠ (0, 0) →
    (rightLayer obj T p n).CohGE ((p : ℤ) + n)

attribute [instance] RadialThreeCuffFiltrationInputs.leftCoeffAdd
  RadialThreeCuffFiltrationInputs.leftCoeffMod RadialThreeCuffFiltrationInputs.rightCoeffAdd
  RadialThreeCuffFiltrationInputs.rightCoeffMod

/-- Assemble `FullBoundaryFiltration f` from `RadialThreeCuffFiltrationInputs f` via
`RadialCuffSplitting.constantCuff_split_tested` / `RadialThreeCuffTests.threeCuff_tested_cohGE`. -/
def FullBoundaryFiltration.ofRadialThreeCuff [Invertible (2 : k)] {C D : DGCat k}
    {f : C.DGFunctor D} (I : RadialThreeCuffFiltrationInputs f) : FullBoundaryFiltration f :=
  FullBoundaryFiltration.ofExceptionalModel I.leftLayer I.rightLayer I.leftFiltration
    I.rightFiltration
    (fun obj T _ => ThreeCuff.complex ((I.radial.constantCuffTransport I.a).lTensor
        (I.leftCoeff obj T))
      ((I.radial.constantCuffTransport I.b).lTensor (I.leftCoeff obj T)))
    (fun obj T _ => ThreeCuff.complex ((I.radial.constantCuffTransport I.a).lTensor
        (I.rightCoeff obj T))
      ((I.radial.constantCuffTransport I.b).lTensor (I.rightCoeff obj T)))
    I.leftQI I.rightQI
    (fun obj T _ => TestedCuffCone.ofRadialConstantCuffs I.radial I.a I.b I.nonreducible
      (I.leftCoeff obj T))
    (fun obj T _ => TestedCuffCone.ofRadialConstantCuffs I.radial I.a I.b I.nonreducible
      (I.rightCoeff obj T))
    I.leftOrdinary I.rightOrdinary

/-- Direct strictness of `f` from `RadialThreeCuffFiltrationInputs f`. -/
theorem RadialThreeCuffFiltrationInputs.strict [Invertible (2 : k)] {C D : DGCat k}
    {f : C.DGFunctor D} (I : RadialThreeCuffFiltrationInputs f) : f.IsStrict :=
  (FullBoundaryFiltration.ofRadialThreeCuff I).strict

/-- Assemble `FullBoundaryFiltration f` directly from `BoundaryDensity.cuff_split_of_jets`
when each exceptional `(0, 0)` layer carries `CuffConeCoordinates` embedded into a
finite-jet-dense rational comodule stage of `defect.cuffCoefficient` (Paper X l.5615–5644). -/
def FullBoundaryFiltration.ofCuffJets {C D CAnn : DGCat k} {one : CAnn.Obj}
    {f : C.DGFunctor D} (defect : Annular.DefectRealization CAnn one)
    (invariants : defect.InvariantsVanish)
    (leftLayer : C.Obj → C.RightModule → ℕ → ℕ → GComplex k)
    (rightLayer : C.Obj → C.LeftModule → ℕ → ℕ → GComplex k)
    (leftFiltration : ∀ obj T, T.CohGE 0 →
      GComplex.DoubleFiltered (DGCat.barTensor T (f.leftCofiber obj)) (leftLayer obj T))
    (rightFiltration : ∀ obj T, T.CohGE 0 →
      GComplex.DoubleFiltered (DGCat.barTensor (f.rightCofiber obj) T) (rightLayer obj T))
    (leftCoords : ∀ obj T, T.CohGE 0 → CuffConeCoordinates (leftLayer obj T 0 0))
    (rightCoords : ∀ obj T, T.CohGE 0 → CuffConeCoordinates (rightLayer obj T 0 0))
    (leftStage : C.Obj → (T : C.RightModule) → T.CohGE 0 → ComoduleCat k (ArcGroup.PGL2Arc k))
    (leftEmbed : ∀ obj (T : C.RightModule) (hT : T.CohGE 0),
      leftStage obj T hT ⟶ defect.cuffCoefficient)
    (leftEmbedInj : ∀ obj (T : C.RightModule) (hT : T.CohGE 0),
      Function.Injective (leftEmbed obj T hT))
    (leftEquiv : ∀ obj (T : C.RightModule) (hT : T.CohGE 0),
      (leftCoords obj T hT).coefficient ≃ₗ[k] leftStage obj T hT)
    (leftPts : C.Obj → (T : C.RightModule) → T.CohGE 0 →
      (ArcGroup.PGL2Arc k →ₐ[k] k) × (ArcGroup.PGL2Arc k →ₐ[k] k))
    (leftReadA : ∀ obj (T : C.RightModule) (hT : T.CohGE 0) x,
      leftEquiv obj T hT ((leftCoords obj T hT).A x) =
        Annular.DefectRealization.cuffHolonomy (leftStage obj T hT) (leftPts obj T hT).1
          (leftEquiv obj T hT x))
    (leftReadB : ∀ obj (T : C.RightModule) (hT : T.CohGE 0) x,
      leftEquiv obj T hT ((leftCoords obj T hT).B x) =
        Annular.DefectRealization.cuffHolonomy (leftStage obj T hT) (leftPts obj T hT).2
          (leftEquiv obj T hT x))
    (leftDense : ∀ obj (T : C.RightModule) (hT : T.CohGE 0) N,
      Annular.DefectRealization.CuffJetPairDense (leftPts obj T hT).1 (leftPts obj T hT).2 N)
    (rightStage : C.Obj → (T : C.LeftModule) → T.CohGE 0 → ComoduleCat k (ArcGroup.PGL2Arc k))
    (rightEmbed : ∀ obj (T : C.LeftModule) (hT : T.CohGE 0),
      rightStage obj T hT ⟶ defect.cuffCoefficient)
    (rightEmbedInj : ∀ obj (T : C.LeftModule) (hT : T.CohGE 0),
      Function.Injective (rightEmbed obj T hT))
    (rightEquiv : ∀ obj (T : C.LeftModule) (hT : T.CohGE 0),
      (rightCoords obj T hT).coefficient ≃ₗ[k] rightStage obj T hT)
    (rightPts : C.Obj → (T : C.LeftModule) → T.CohGE 0 →
      (ArcGroup.PGL2Arc k →ₐ[k] k) × (ArcGroup.PGL2Arc k →ₐ[k] k))
    (rightReadA : ∀ obj (T : C.LeftModule) (hT : T.CohGE 0) x,
      rightEquiv obj T hT ((rightCoords obj T hT).A x) =
        Annular.DefectRealization.cuffHolonomy (rightStage obj T hT) (rightPts obj T hT).1
          (rightEquiv obj T hT x))
    (rightReadB : ∀ obj (T : C.LeftModule) (hT : T.CohGE 0) x,
      rightEquiv obj T hT ((rightCoords obj T hT).B x) =
        Annular.DefectRealization.cuffHolonomy (rightStage obj T hT) (rightPts obj T hT).2
          (rightEquiv obj T hT x))
    (rightDense : ∀ obj (T : C.LeftModule) (hT : T.CohGE 0) N,
      Annular.DefectRealization.CuffJetPairDense (rightPts obj T hT).1 (rightPts obj T hT).2 N)
    (leftOrdinary : ∀ obj T, T.CohGE 0 → ∀ p n, (p, n) ≠ (0, 0) →
      (leftLayer obj T p n).CohGE ((p : ℤ) + n))
    (rightOrdinary : ∀ obj T, T.CohGE 0 → ∀ p n, (p, n) ≠ (0, 0) →
      (rightLayer obj T p n).CohGE ((p : ℤ) + n)) :
    FullBoundaryFiltration f where
  leftLayer := leftLayer
  rightLayer := rightLayer
  leftFiltration := leftFiltration
  rightFiltration := rightFiltration
  leftCuff obj T hT :=
    (leftCoords obj T hT).toTestedCuffConeOfCuffJets defect invariants
      (leftStage obj T hT) (leftEmbed obj T hT) (leftEmbedInj obj T hT)
      (leftPts obj T hT).1 (leftPts obj T hT).2 (leftEquiv obj T hT)
      (leftReadA obj T hT) (leftReadB obj T hT) (leftDense obj T hT)
  rightCuff obj T hT :=
    (rightCoords obj T hT).toTestedCuffConeOfCuffJets defect invariants
      (rightStage obj T hT) (rightEmbed obj T hT) (rightEmbedInj obj T hT)
      (rightPts obj T hT).1 (rightPts obj T hT).2 (rightEquiv obj T hT)
      (rightReadA obj T hT) (rightReadB obj T hT) (rightDense obj T hT)
  leftOrdinary := leftOrdinary
  rightOrdinary := rightOrdinary

/-- Build `LocalizedBoundary B cuff markedJets` from marked geometric fiber tests
(`MarkedFiberFiltrationInputs`), discharging `LocalizedBoundary.strict` for Theorem 8.5(3)
(X l.5476–5487, 5587–5644). -/
def LocalizedBoundary.ofMarkedFibers {ι : Type} {S R : DGCat k} {pants : S.DGFunctor R}
    {E : Finset (Fin 3) → DGCat k} {placed : ∀ I, (E I).DGFunctor R}
    (B : BoundaryComparison S R pants placed) (cuff : ι → Fin 3)
    (markedJets : Fin 3 → ι → FirstJet (E Finset.univ))
    (SstarFirstJet SsharpFirstJet RFirstJet : DGCat k)
    (axisFirstJet : SstarFirstJet.DGFunctor SsharpFirstJet)
    (fullFirstJet : SsharpFirstJet.DGFunctor RFirstJet)
    (starJets : ι → FirstJet (B.Sstar Finset.univ))
    (sharpJets : ι → FirstJet (B.Ssharp Finset.univ))
    (pantsJets : ι → FirstJet R)
    (placedSource : ∀ i, (markedJets (cuff i) i).PreservedBy (sharpJets i)
      (B.fullToSharp Finset.univ))
    (axisSquare : FirstJetSquare (B.starToSharp Finset.univ) axisFirstJet starJets sharpJets)
    (fullSquare : FirstJetSquare (B.sharpToR Finset.univ) fullFirstJet sharpJets pantsJets)
    (sameMiddle : axisSquare.target = fullSquare.source)
    (axisStrict : axisFirstJet.IsStrict)
    (fibers : MarkedFiberFiltrationInputs fullFirstJet) :
    LocalizedBoundary B cuff markedJets where
  SstarFirstJet := SstarFirstJet
  SsharpFirstJet := SsharpFirstJet
  RFirstJet := RFirstJet
  axisFirstJet := axisFirstJet
  fullFirstJet := fullFirstJet
  starJets := starJets
  sharpJets := sharpJets
  pantsJets := pantsJets
  placed_source := placedSource
  axisSquare := axisSquare
  fullSquare := fullSquare
  sameMiddle := sameMiddle
  axisStrict := axisStrict
  filtration := FullBoundaryFiltration.ofMarkedFibers fibers

/-- Build `LocalizedBoundary B cuff markedJets` from `RadialThreeCuffFiltrationInputs`,
discharging `LocalizedBoundary.strict` for Theorem 8.5(3). -/
def LocalizedBoundary.ofRadialThreeCuff [Invertible (2 : k)] {ι : Type}
    {S R : DGCat k} {pants : S.DGFunctor R}
    {E : Finset (Fin 3) → DGCat k} {placed : ∀ I, (E I).DGFunctor R}
    (B : BoundaryComparison S R pants placed) (cuff : ι → Fin 3)
    (markedJets : Fin 3 → ι → FirstJet (E Finset.univ))
    (SstarFirstJet SsharpFirstJet RFirstJet : DGCat k)
    (axisFirstJet : SstarFirstJet.DGFunctor SsharpFirstJet)
    (fullFirstJet : SsharpFirstJet.DGFunctor RFirstJet)
    (starJets : ι → FirstJet (B.Sstar Finset.univ))
    (sharpJets : ι → FirstJet (B.Ssharp Finset.univ))
    (pantsJets : ι → FirstJet R)
    (placedSource : ∀ i, (markedJets (cuff i) i).PreservedBy (sharpJets i)
      (B.fullToSharp Finset.univ))
    (axisSquare : FirstJetSquare (B.starToSharp Finset.univ) axisFirstJet starJets sharpJets)
    (fullSquare : FirstJetSquare (B.sharpToR Finset.univ) fullFirstJet sharpJets pantsJets)
    (sameMiddle : axisSquare.target = fullSquare.source)
    (axisStrict : axisFirstJet.IsStrict)
    (radial : RadialThreeCuffFiltrationInputs fullFirstJet) :
    LocalizedBoundary B cuff markedJets where
  SstarFirstJet := SstarFirstJet
  SsharpFirstJet := SsharpFirstJet
  RFirstJet := RFirstJet
  axisFirstJet := axisFirstJet
  fullFirstJet := fullFirstJet
  starJets := starJets
  sharpJets := sharpJets
  pantsJets := pantsJets
  placed_source := placedSource
  axisSquare := axisSquare
  fullSquare := fullSquare
  sameMiddle := sameMiddle
  axisStrict := axisStrict
  filtration := FullBoundaryFiltration.ofRadialThreeCuff radial

/-- Build `LocalizedBoundary B cuff markedJets` from any `FullBoundaryFiltration fullFirstJet`
(including `FullBoundaryFiltration.ofCuffJets`, `.ofMarkedFibers`, or `.ofRadialThreeCuff`),
discharging `LocalizedBoundary.strict` for Theorem 8.5(3). -/
def LocalizedBoundary.ofFullBoundaryFiltration {ι : Type}
    {S R : DGCat k} {pants : S.DGFunctor R}
    {E : Finset (Fin 3) → DGCat k} {placed : ∀ I, (E I).DGFunctor R}
    (B : BoundaryComparison S R pants placed) (cuff : ι → Fin 3)
    (markedJets : Fin 3 → ι → FirstJet (E Finset.univ))
    (SstarFirstJet SsharpFirstJet RFirstJet : DGCat k)
    (axisFirstJet : SstarFirstJet.DGFunctor SsharpFirstJet)
    (fullFirstJet : SsharpFirstJet.DGFunctor RFirstJet)
    (starJets : ι → FirstJet (B.Sstar Finset.univ))
    (sharpJets : ι → FirstJet (B.Ssharp Finset.univ))
    (pantsJets : ι → FirstJet R)
    (placedSource : ∀ i, (markedJets (cuff i) i).PreservedBy (sharpJets i)
      (B.fullToSharp Finset.univ))
    (axisSquare : FirstJetSquare (B.starToSharp Finset.univ) axisFirstJet starJets sharpJets)
    (fullSquare : FirstJetSquare (B.sharpToR Finset.univ) fullFirstJet sharpJets pantsJets)
    (sameMiddle : axisSquare.target = fullSquare.source)
    (axisStrict : axisFirstJet.IsStrict)
    (filtration : FullBoundaryFiltration fullFirstJet) :
    LocalizedBoundary B cuff markedJets where
  SstarFirstJet := SstarFirstJet
  SsharpFirstJet := SsharpFirstJet
  RFirstJet := RFirstJet
  axisFirstJet := axisFirstJet
  fullFirstJet := fullFirstJet
  starJets := starJets
  sharpJets := sharpJets
  pantsJets := pantsJets
  placed_source := placedSource
  axisSquare := axisSquare
  fullSquare := fullSquare
  sameMiddle := sameMiddle
  axisStrict := axisStrict
  filtration := filtration

end FiberToStrictness

/-! ### Section 3: First-jet transfer & composable `SeamReplacementChain` (Section 13) -/

section FirstJetTransfer

variable {k : Type} [Field k] {C D E : DGCat k}

/-- If `j.placedNext F b (F.obj b) 0` is a quasi-isomorphism, then the placed first jet
`(F.map b b).f (j.cycle b)` admits a closed bidegree `(2, -2)` two-sided homotopy inverse
in `D.Hom (F.obj b) (F.obj b)` (Paper X l.6042–6063, 8003–8014). -/
theorem FirstJet.exists_homotopyInverse_of_placedNext_quasiIso (j : FirstJet C)
    (F : C.DGFunctor D) (b : C.Obj)
    (hqi : (j.placedNext F b (F.obj b) 0).QuasiIso) :
    ∃ u : (D.Hom (F.obj b) (F.obj b)).V,
      (D.Hom (F.obj b) (F.obj b)).d u = 0 ∧
      u ∈ (D.Hom (F.obj b) (F.obj b)).deg 2 (-2) ∧
      (∃ z₁, D.compL (F.obj b) (F.obj b) (F.obj b) ((F.map b b).f (j.cycle b)) u =
        D.id (F.obj b) + (D.Hom (F.obj b) (F.obj b)).d z₁) ∧
      (∃ z₂, D.compL (F.obj b) (F.obj b) (F.obj b) u ((F.map b b).f (j.cycle b)) =
        D.id (F.obj b) + (D.Hom (F.obj b) (F.obj b)).d z₂) := by
  let V := D.Hom (F.obj b) (F.obj b)
  let e : V.V := (F.map b b).f (j.cycle b)
  have heClosed : V.d e = 0 := (F.map b b).map_closed (j.closed b)
  let f := j.placedNext F b (F.obj b) 0
  have hidMem : D.id (F.obj b) ∈ (jetStage V 1).deg 2 (-2) := by
    change D.id (F.obj b) ∈ V.deg (2 - 2 * (1 : ℕ)) (-2 + 2 * (1 : ℕ))
    simpa using D.id_deg (F.obj b)
  obtain ⟨ξ, hξ⟩ := hqi.2 ((jetStage V 1).cls (D.id (F.obj b)) (D.id_closed (F.obj b)))
  let ξ' := (jetStage V 0).HProj (2, -2) ξ
  have hξ'Mem : ξ' ∈ (jetStage V 0).Hdeg 2 (-2) := (jetStage V 0).HProj_mem (2, -2) ξ
  have hξ'Map : f.mapH ξ' = (jetStage V 1).cls (D.id (F.obj b)) (D.id_closed (F.obj b)) := by
    change f.mapH ((jetStage V 0).HProj (2, -2) ξ) = _
    rw [GComplex.Hom.mapH_HProj, hξ, GComplex.HProj_cls]
    exact (jetStage V 1).cls_congr _ _ ((jetStage V 1).proj_of_mem (2, -2) hidMem)
  obtain ⟨u, huClosed, huDeg0, hclsU⟩ := (jetStage V 0).exists_cls_of_mem_Hdeg hξ'Mem
  have huDeg : u ∈ V.deg 2 (-2) := by
    simpa [jetStage] using huDeg0
  have heuSubClosed : V.d (D.compL (F.obj b) (F.obj b) (F.obj b) e u - D.id (F.obj b)) = 0 := by
    rw [map_sub, D.d_compL, heClosed, huClosed, map_zero, LinearMap.zero_apply, map_zero, add_zero,
      D.id_closed, sub_self]
  have heuClsZero : (jetStage V 1).cls
      (D.compL (F.obj b) (F.obj b) (F.obj b) e u - D.id (F.obj b)) heuSubClosed = 0 := by
    have heq : (jetStage V 1).cls (D.compL (F.obj b) (F.obj b) (F.obj b) e u)
        (f.map_closed huClosed) =
        (jetStage V 1).cls (D.id (F.obj b)) (D.id_closed (F.obj b)) := by
      rw [← hξ'Map, ← hclsU, f.mapH_cls]
      rfl
    have hsub : (jetStage V 1).cls
        (D.compL (F.obj b) (F.obj b) (F.obj b) e u - D.id (F.obj b)) heuSubClosed =
        (jetStage V 1).cls (D.compL (F.obj b) (F.obj b) (F.obj b) e u) (f.map_closed huClosed) -
        (jetStage V 1).cls (D.id (F.obj b)) (D.id_closed (F.obj b)) :=
      map_sub
        (Submodule.mkQ ((jetStage V 1).coboundaries.comap (jetStage V 1).cocycles.subtype))
        (⟨D.compL (F.obj b) (F.obj b) (F.obj b) e u, f.map_closed huClosed⟩ :
          (jetStage V 1).cocycles)
        (⟨D.id (F.obj b), D.id_closed (F.obj b)⟩ : (jetStage V 1).cocycles)
    rw [hsub, heq, sub_self]
  obtain ⟨z₁, hz₁⟩ := ((jetStage V 1).cls_eq_zero_iff_exists _ heuSubClosed).1 heuClsZero
  have hz₁' : D.compL (F.obj b) (F.obj b) (F.obj b) e u = D.id (F.obj b) + V.d z₁ :=
    sub_eq_iff_eq_add'.mp hz₁.symm
  have hueSubClosed : V.d (D.compL (F.obj b) (F.obj b) (F.obj b) u e - D.id (F.obj b)) = 0 := by
    rw [map_sub, D.d_compL, huClosed, heClosed, map_zero, LinearMap.zero_apply, map_zero, add_zero,
      D.id_closed, sub_self]
  have heueSub : D.compL (F.obj b) (F.obj b) (F.obj b) e
      (D.compL (F.obj b) (F.obj b) (F.obj b) u e - D.id (F.obj b)) =
      V.d (D.compL (F.obj b) (F.obj b) (F.obj b) z₁ e) := by
    rw [map_sub, ← D.compL_assoc, hz₁', map_add, LinearMap.add_apply, D.id_compL, D.compL_id,
      add_sub_cancel_left, D.d_compL, heClosed, map_zero, add_zero]
  have hueClsZero : (jetStage V 0).cls
      (D.compL (F.obj b) (F.obj b) (F.obj b) u e - D.id (F.obj b)) hueSubClosed = 0 := by
    apply hqi.1
    rw [map_zero, f.mapH_cls, GComplex.cls_eq_zero_iff_exists]
    exact ⟨D.compL (F.obj b) (F.obj b) (F.obj b) z₁ e, heueSub.symm⟩
  obtain ⟨z₂, hz₂⟩ := ((jetStage V 0).cls_eq_zero_iff_exists _ hueSubClosed).1 hueClsZero
  have hz₂' : D.compL (F.obj b) (F.obj b) (F.obj b) u e = D.id (F.obj b) + V.d z₂ :=
    sub_eq_iff_eq_add'.mp hz₂.symm
  exact ⟨u, huClosed, huDeg, ⟨z₁, hz₁'⟩, ⟨z₂, hz₂'⟩⟩

/-- **First-jet localization transfer across any dg functor**: if `j.placedNext F b (F.obj b) 0`
is a quasi-isomorphism, then for every dg functor `G : D → E`, every object `a' : E.Obj`,
and every telescope stage `r : ℕ`, `j.placedNext (F.comp G) b a' r` is a quasi-isomorphism
(Paper X l.7997–8014). -/
theorem FirstJet.placedNext_quasiIso_comp (j : FirstJet C) (F : C.DGFunctor D)
    (G : D.DGFunctor E) (b : C.Obj)
    (hqi : (j.placedNext F b (F.obj b) 0).QuasiIso) (a' : E.Obj) (r : ℕ) :
    (j.placedNext (F.comp G) b a' r).QuasiIso := by
  obtain ⟨u, huClosed, huDeg, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ :=
    j.exists_homotopyInverse_of_placedNext_quasiIso F b hqi
  let e' : (E.Hom (G.obj (F.obj b)) (G.obj (F.obj b))).V :=
    (G.map (F.obj b) (F.obj b)).f ((F.map b b).f (j.cycle b))
  let u' : (E.Hom (G.obj (F.obj b)) (G.obj (F.obj b))).V := (G.map (F.obj b) (F.obj b)).f u
  let z₁' : (E.Hom (G.obj (F.obj b)) (G.obj (F.obj b))).V := (G.map (F.obj b) (F.obj b)).f z₁
  let z₂' : (E.Hom (G.obj (F.obj b)) (G.obj (F.obj b))).V := (G.map (F.obj b) (F.obj b)).f z₂
  have hu'Closed : (E.Hom (G.obj (F.obj b)) (G.obj (F.obj b))).d u' = 0 :=
    (G.map (F.obj b) (F.obj b)).map_closed huClosed
  have hu'Deg : u' ∈ (E.Hom (G.obj (F.obj b)) (G.obj (F.obj b))).deg 2 (-2) :=
    (G.map (F.obj b) (F.obj b)).deg_le 2 (-2) huDeg
  have he'u' : E.compL (G.obj (F.obj b)) (G.obj (F.obj b)) (G.obj (F.obj b)) e' u' =
      E.id (G.obj (F.obj b)) + (E.Hom (G.obj (F.obj b)) (G.obj (F.obj b))).d z₁' := by
    calc E.compL (G.obj (F.obj b)) (G.obj (F.obj b)) (G.obj (F.obj b)) e' u'
        = (G.map (F.obj b) (F.obj b)).f
            (D.compL (F.obj b) (F.obj b) (F.obj b) ((F.map b b).f (j.cycle b)) u) :=
          (G.map_comp (F.obj b) (F.obj b) (F.obj b) u ((F.map b b).f (j.cycle b))).symm
      _ = (G.map (F.obj b) (F.obj b)).f
            (D.id (F.obj b) + (D.Hom (F.obj b) (F.obj b)).d z₁) :=
          congrArg (G.map (F.obj b) (F.obj b)).f hz₁
      _ = E.id (G.obj (F.obj b)) + (E.Hom (G.obj (F.obj b)) (G.obj (F.obj b))).d z₁' := by
          rw [map_add, G.map_id, (G.map (F.obj b) (F.obj b)).comm_apply]
  have hu'e' : E.compL (G.obj (F.obj b)) (G.obj (F.obj b)) (G.obj (F.obj b)) u' e' =
      E.id (G.obj (F.obj b)) + (E.Hom (G.obj (F.obj b)) (G.obj (F.obj b))).d z₂' := by
    calc E.compL (G.obj (F.obj b)) (G.obj (F.obj b)) (G.obj (F.obj b)) u' e'
        = (G.map (F.obj b) (F.obj b)).f
            (D.compL (F.obj b) (F.obj b) (F.obj b) u ((F.map b b).f (j.cycle b))) :=
          (G.map_comp (F.obj b) (F.obj b) (F.obj b) ((F.map b b).f (j.cycle b)) u).symm
      _ = (G.map (F.obj b) (F.obj b)).f
            (D.id (F.obj b) + (D.Hom (F.obj b) (F.obj b)).d z₂) :=
          congrArg (G.map (F.obj b) (F.obj b)).f hz₂
      _ = E.id (G.obj (F.obj b)) + (E.Hom (G.obj (F.obj b)) (G.obj (F.obj b))).d z₂' := by
          rw [map_add, G.map_id, (G.map (F.obj b) (F.obj b)).comm_apply]
  let inv : GComplex.Hom (jetStage (E.Hom a' (G.obj (F.obj b))) (r + 1))
      (jetStage (E.Hom a' (G.obj (F.obj b))) r) :=
    { f := E.compL a' (G.obj (F.obj b)) (G.obj (F.obj b)) u'
      comm := LinearMap.ext fun x => by
        change E.compL a' (G.obj (F.obj b)) (G.obj (F.obj b)) u'
            ((E.Hom a' (G.obj (F.obj b))).d x) =
          (E.Hom a' (G.obj (F.obj b))).d
            (E.compL a' (G.obj (F.obj b)) (G.obj (F.obj b)) u' x)
        rw [E.d_compL, hu'Closed, map_zero, LinearMap.zero_apply, zero_add,
          (E.Hom (G.obj (F.obj b)) (G.obj (F.obj b))).sgn_deg 2 (-2) u' hu'Deg]
        norm_num
      deg_le := fun h q x hx =>
        E.compL_mem a' (G.obj (F.obj b)) (G.obj (F.obj b)) hu'Deg hx (by omega) (by omega) }
  refine GComplex.Hom.quasiIso_of_inverse (j.placedNext (F.comp G) b a' r) inv ?_ ?_
  · intro x hx
    let x' : (E.Hom a' (G.obj (F.obj b))).V := x
    have hx' : (E.Hom a' (G.obj (F.obj b))).d x' = 0 := hx
    refine ⟨E.compL a' (G.obj (F.obj b)) (G.obj (F.obj b)) z₂' x', ?_⟩
    change E.compL a' (G.obj (F.obj b)) (G.obj (F.obj b)) u'
        (E.compL a' (G.obj (F.obj b)) (G.obj (F.obj b)) e' x') =
      x' + (E.Hom a' (G.obj (F.obj b))).d
        (E.compL a' (G.obj (F.obj b)) (G.obj (F.obj b)) z₂' x')
    rw [← E.compL_assoc, hu'e', map_add, LinearMap.add_apply, E.id_compL, E.d_compL, hx',
      map_zero, add_zero]
  · intro y hy
    let y' : (E.Hom a' (G.obj (F.obj b))).V := y
    have hy' : (E.Hom a' (G.obj (F.obj b))).d y' = 0 := hy
    refine ⟨E.compL a' (G.obj (F.obj b)) (G.obj (F.obj b)) z₁' y', ?_⟩
    change E.compL a' (G.obj (F.obj b)) (G.obj (F.obj b)) e'
        (E.compL a' (G.obj (F.obj b)) (G.obj (F.obj b)) u' y') =
      y' + (E.Hom a' (G.obj (F.obj b))).d
        (E.compL a' (G.obj (F.obj b)) (G.obj (F.obj b)) z₁' y')
    rw [← E.compL_assoc, he'u', map_add, LinearMap.add_apply, E.id_compL, E.d_compL, hy',
      map_zero, add_zero]

/-- Self-propagation of `FirstJet.placedNext` invertibility from `(F.obj b, 0)` to every object
`a : D.Obj` and every stage `r : ℕ`. -/
theorem FirstJet.placedNext_quasiIso_all (j : FirstJet C) (F : C.DGFunctor D) (b : C.Obj)
    (hqi : (j.placedNext F b (F.obj b) 0).QuasiIso) (a : D.Obj) (r : ℕ) :
    (j.placedNext F b a r).QuasiIso :=
  j.placedNext_quasiIso_comp F (DGFunctor.id D) b hqi a r

/-- A `FirstJetLocalization` makes every preserved placed first jet act by a quasi-isomorphism
on all shifted Hom complexes (Paper X l.5483–5487, 6042–6063, 8003–8014). -/
theorem FirstJet.placedNext_quasiIso_of_localization {ι : Type} {A B : DGCat k}
    {jets : ι → FirstJet A} {localizedJets : ι → FirstJet B} {loc : A.DGFunctor B}
    (hloc : FirstJetLocalization jets localizedJets loc)
    {j : FirstJet C} {F : C.DGFunctor B} {i : ι}
    (hpres : j.PreservedBy (localizedJets i) F) (b : C.Obj) (a : B.Obj) (r : ℕ) :
    (j.placedNext F b a r).QuasiIso := by
  have hmul : (j.placedNext F b a r).f = (localizedJets i).mul a (F.obj b) := by
    ext x
    change B.compL a (F.obj b) (F.obj b) ((F.map b b).f (j.cycle b)) x =
      B.compL a (F.obj b) (F.obj b) ((localizedJets i).cycle (F.obj b)) x
    rw [hpres b]
  have hinv := hloc.invertible i a (F.obj b)
  constructor
  · intro ξ₁ ξ₂ heq
    have hzero : (j.placedNext F b a r).mapH (ξ₁ - ξ₂) = 0 := by
      rw [map_sub, heq, sub_self]
    obtain ⟨x, hx, hcls⟩ := (jetStage (B.Hom a (F.obj b)) r).exists_cls (ξ₁ - ξ₂)
    rw [← hcls, GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists] at hzero
    obtain ⟨z, hz⟩ := hzero
    have hmz : (localizedJets i).mul a (F.obj b) x = (B.Hom a (F.obj b)).d z := by
      rw [← hmul]
      exact hz.symm
    obtain ⟨w, hw⟩ := hinv.2 x z hx hmz
    have hsub : ξ₁ - ξ₂ = 0 := by
      rw [← hcls, GComplex.cls_eq_zero_iff_exists]
      exact ⟨w, hw.symm⟩
    exact sub_eq_zero.mp hsub
  · intro η
    obtain ⟨y, hy, rfl⟩ := (jetStage (B.Hom a (F.obj b)) (r + 1)).exists_cls η
    obtain ⟨x, z, hx, hmx⟩ := hinv.1 y hy
    refine ⟨(jetStage (B.Hom a (F.obj b)) r).cls x hx, ?_⟩
    rw [GComplex.Hom.mapH_cls]
    apply GComplex.cls_eq_of_sub_eq_d
    change (B.Hom a (F.obj b)).d z = (j.placedNext F b a r).f x - y
    rw [hmul, hmx, add_sub_cancel_left]

/-- A `FirstJetSquare` makes any placed first jet preserved into the source or target jets
invertible on both localized ends of the square (Paper X l.5483–5487, 8003–8014). -/
theorem FirstJet.placedNext_quasiIso_of_firstJetSquare {ι : Type} {C' D' : DGCat k}
    {f : D.DGFunctor E} {g : C'.DGFunctor D'}
    {src : ι → FirstJet D} {tgt : ι → FirstJet E}
    (sq : FirstJetSquare f g src tgt)
    {j : FirstJet C} {F : C.DGFunctor D} {i : ι}
    (hpres : j.PreservedBy (src i) F) (b : C.Obj) :
    (∀ a r, (j.placedNext (F.comp sq.source) b a r).QuasiIso) ∧
    (∀ a r, (j.placedNext ((F.comp f).comp sq.target) b a r).QuasiIso) :=
  ⟨fun a r =>
      FirstJet.placedNext_quasiIso_of_localization sq.sourceLocalization
        (hpres.comp (sq.sourceLocalization.preserves i)) b a r,
   fun a r =>
      FirstJet.placedNext_quasiIso_of_localization sq.targetLocalization
        ((hpres.comp (sq.preserves i)).comp (sq.targetLocalization.preserves i)) b a r⟩

end FirstJetTransfer

section SeamReplacementChains

variable {k : Type} [Field k]

/-- A single seam-replacement step `A → B`: a sewn functor `arrow : A → B` backed by a strict
local seam comparison `localArrow : localSrc → localTgt` and a `SewnCofibers` full-cofiber
comparison (Paper X, Section 13, diagram (13.1), l.8017–8038). -/
structure SeamReplacementStep (A B : DGCat k) where
  /-- Source category of the local seam comparison. -/
  localSrc : DGCat k
  /-- Target category of the local seam comparison. -/
  localTgt : DGCat k
  /-- Local seam replacement functor. -/
  localArrow : localSrc.DGFunctor localTgt
  /-- Global sewn functor realizing the seam replacement. -/
  arrow : A.DGFunctor B
  /-- Strictness of the local seam replacement functor. -/
  localStrict : localArrow.IsStrict
  /-- Full-cofiber sewing comparison transporting strictness from `localArrow` to `arrow`. -/
  sewing : SewnCofibers localArrow arrow

/-- Every `SeamReplacementStep` yields a strict sewn functor via `SewnCofibers.strict`. -/
theorem SeamReplacementStep.strict {A B : DGCat k} (s : SeamReplacementStep A B) :
    s.arrow.IsStrict :=
  s.sewing.strict s.localStrict

/-- When a seam-replacement step retains an exterior slot `slot : Z → A`, the slot factors
through `s.sewing.exterior` in both `A` and `B` via `s.sewing.exterior_square`. -/
theorem SeamReplacementStep.retains_target_factor {Z A B : DGCat k}
    (s : SeamReplacementStep A B) {slot : Z.DGFunctor A}
    (hret : s.sewing.Retains slot) :
    ∃ place : Z.DGFunctor s.sewing.exterior,
      place.comp s.sewing.exteriorSource = slot ∧
      place.comp s.sewing.exteriorTarget = slot.comp s.arrow := by
  obtain ⟨place, hplace⟩ := hret
  refine ⟨place, hplace, ?_⟩
  rw [← s.sewing.exterior_square, ← hplace]
  rfl

/-- An inductively composable finite chain of seam-replacement steps from `A` to `B`.
Intermediate steps carry object surjectivity (as required by `DGFunctor.IsStrict.comp`),
while the terminal step needs no surjectivity (matching `f2Two` in `PageEstimateData`). -/
inductive SeamReplacementChain : DGCat k → DGCat k → Type 1 where
  /-- Empty zero-step chain (identity functor). -/
  | nil (A : DGCat k) : SeamReplacementChain A A
  /-- Single seam-replacement step (no surjectivity required). -/
  | single {A B : DGCat k} (step : SeamReplacementStep A B) : SeamReplacementChain A B
  /-- Prepend a surjective-on-objects seam-replacement step to an existing chain. -/
  | cons {A B C : DGCat k} (step : SeamReplacementStep A B)
      (surj : Function.Surjective step.arrow.obj)
      (rest : SeamReplacementChain B C) : SeamReplacementChain A C

namespace SeamReplacementChain

/-- Total composite dg functor `A → B` of a `SeamReplacementChain`. -/
def composite {A B : DGCat k} : SeamReplacementChain A B → A.DGFunctor B
  | .nil A => DGFunctor.id A
  | .single step => step.arrow
  | .cons step _ rest => step.arrow.comp rest.composite

/-- Number of seam-replacement steps in the chain. -/
def length {A B : DGCat k} : SeamReplacementChain A B → ℕ
  | .nil _ => 0
  | .single _ => 1
  | .cons _ _ rest => 1 + rest.length

/-- Compose two `SeamReplacementChain`s `A → B` and `B → C`, assuming the first chain's
composite functor is surjective on objects. -/
def append {A B C : DGCat k} :
    (c₁ : SeamReplacementChain A B) → SeamReplacementChain B C →
      Function.Surjective c₁.composite.obj → SeamReplacementChain A C
  | .nil _, c₂, _ => c₂
  | .single step, c₂, hsurj => .cons step hsurj c₂
  | .cons step hstep rest, c₂, hsurj =>
      .cons step hstep (rest.append c₂ (Function.Surjective.of_comp hsurj))

/-- The composite functor of `c₁.append c₂` equals `c₁.composite.comp c₂.composite`. -/
theorem composite_append {A B C : DGCat k} (c₁ : SeamReplacementChain A B)
    (c₂ : SeamReplacementChain B C) (hsurj : Function.Surjective c₁.composite.obj) :
    (c₁.append c₂ hsurj).composite = c₁.composite.comp c₂.composite := by
  induction c₁ with
  | nil A =>
    change c₂.composite = (DGFunctor.id A).comp c₂.composite
    cases c₂.composite
    rfl
  | single step => rfl
  | cons step hstep rest ih =>
    change step.arrow.comp (rest.append c₂ (Function.Surjective.of_comp hsurj)).composite =
      (step.arrow.comp rest.composite).comp c₂.composite
    rw [ih c₂ (Function.Surjective.of_comp hsurj)]
    rfl

/-- Appending seam chains adds their lengths. -/
theorem length_append {A B C : DGCat k} (c₁ : SeamReplacementChain A B)
    (c₂ : SeamReplacementChain B C) (hsurj : Function.Surjective c₁.composite.obj) :
    (c₁.append c₂ hsurj).length = c₁.length + c₂.length := by
  induction c₁ with
  | nil A => simp [append, length]
  | single step => rfl
  | cons step hstep rest ih =>
    simp only [append, length, ih c₂ (Function.Surjective.of_comp hsurj)]
    omega

/-- **Uniform strictness propagation**: the composite of any finite `SeamReplacementChain`
is strict (Paper X, Section 13, l.8017–8038). -/
theorem strict {A B : DGCat k} (c : SeamReplacementChain A B) : c.composite.IsStrict := by
  induction c with
  | nil A =>
    exact DGFunctor.IsStrict.of_isQuasiFullyFaithful fun a b =>
      (GComplex.Hom.id (A.Hom a b)).quasiIso_of_bijective Function.bijective_id
  | single step => exact step.strict
  | cons step hstep rest ih => exact step.strict.comp hstep ih

/-- Precomposing any `SeamReplacementChain` with a surjective quasi-equivalence (`F' → F₁^χ`)
preserves strictness (Paper X l.8080–8087, 8145–8153). -/
theorem strict_of_equiv_comp {Fp A B : DGCat k} (c : SeamReplacementChain A B)
    (e : Fp.DGFunctor A) (heSurj : Function.Surjective e.obj)
    (heEquiv : e.IsQuasiFullyFaithful) :
    (e.comp c.composite).IsStrict :=
  (DGFunctor.IsStrict.of_isQuasiFullyFaithful heEquiv).comp heSurj c.strict

/-- Transport strictness of `e.comp c.composite` across a `CommonSewing` square to a parallel
arrow `h` (generalizing `PageEstimate.sector_strict`, Paper X l.8147). -/
theorem strict_of_commonSewing {Fp A B : DGCat k} (c : SeamReplacementChain A B)
    (e : Fp.DGFunctor A) (heSurj : Function.Surjective e.obj)
    (heEquiv : e.IsQuasiFullyFaithful) {h : Fp.DGFunctor B}
    (diag : DGCat.DGFunctor.CommonSewing (e.comp c.composite) h) :
    h.IsStrict :=
  diag.toCommonDiagonal.strict_iff.mp (c.strict_of_equiv_comp e heSurj heEquiv)

/-- Inductive exterior slot retention: every seam-replacement step in `c` retains the image
of `slot : Z → A` through its unchanged exterior factor (Paper X l.7997–8014, 8031–8038). -/
def Retains {Z A B : DGCat k} :
    SeamReplacementChain A B → Z.DGFunctor A → Prop
  | .nil _, _ => True
  | .single step, slot => step.sewing.Retains slot
  | .cons step _ rest, slot => step.sewing.Retains slot ∧ rest.Retains (slot.comp step.arrow)

/-- Exterior slot retention composes cleanly across `SeamReplacementChain.append`. -/
theorem retains_append {Z A B C : DGCat k} (c₁ : SeamReplacementChain A B)
    (c₂ : SeamReplacementChain B C) (hsurj : Function.Surjective c₁.composite.obj)
    (slot : Z.DGFunctor A) :
    (c₁.append c₂ hsurj).Retains slot ↔
      c₁.Retains slot ∧ c₂.Retains (slot.comp c₁.composite) := by
  induction c₁ with
  | nil A =>
    have hcomp : slot.comp (DGFunctor.id A) = slot := by
      cases slot
      rfl
    simp [append, Retains, composite, hcomp]
  | single step => rfl
  | cons step hstep rest ih =>
    change (step.sewing.Retains slot ∧
        (rest.append c₂ (Function.Surjective.of_comp hsurj)).Retains (slot.comp step.arrow)) ↔
      (step.sewing.Retains slot ∧ rest.Retains (slot.comp step.arrow)) ∧
        c₂.Retains (slot.comp (step.arrow.comp rest.composite))
    rw [ih c₂ (Function.Surjective.of_comp hsurj) (slot.comp step.arrow)]
    have hassoc : (slot.comp step.arrow).comp rest.composite =
        slot.comp (step.arrow.comp rest.composite) := rfl
    rw [hassoc, and_assoc]

/-- **First-jet localization transfer across any finite `SeamReplacementChain`**: invertibility
of `j.placedNext slot b (slot.obj b) 0` transfers uniformly to `slot.comp c.composite` at
every target object `a'` and every telescope stage `r` (Paper X l.7997–8014). -/
theorem placedNext_quasiIso {Z A B : DGCat k} (c : SeamReplacementChain A B)
    (j : FirstJet Z) (slot : Z.DGFunctor A) (b : Z.Obj)
    (hqi : (j.placedNext slot b (slot.obj b) 0).QuasiIso) (a' : B.Obj) (r : ℕ) :
    (j.placedNext (slot.comp c.composite) b a' r).QuasiIso :=
  j.placedNext_quasiIso_comp slot c.composite b hqi a' r

end SeamReplacementChain

end SeamReplacementChains

end ExoticS4.Handles

/-! ### Section 4: Section 13 five-seam tower & `CubePageEstimateData` / `CleavedPolygonPackage` -/

namespace ExoticS4

open Handles

variable {k : Type} [Field k] [CharZero k]

/-- **Section 13 five-seam replacement tower** (`F₁^χ → F₁#^χ → F₂^χ → F₂^(0,χ) → F₂^(1,χ) → R_f^χ`,
Paper X, diagram (13.1), l.7972–8094).

Packages the five `SewnCofibers` seam replacements, the two incident exterior slots entering
through the fork `F'`, exterior slot retention across all five steps, and the sector
`CommonSewing` diagrams. Synthesizes the composable `SeamReplacementChain`s `chain12`,
`chain2R`, and `fullChain`, proving `f12_strict`, `f2R_strict`, `sector_strict`, and uniform
first-jet transfer without repeating the 5-step boilerplate in `PageEstimateData` or
`CubePageEstimateData`. -/
structure Section13SeamChainData {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
    (M : PolygonModule S) (R3o R3f Fp : DGCat k)
    (omit3f : R3f.DGFunctor M.Rf) (lower : Fp.DGFunctor R3f) (loc3 : R3o.DGFunctor R3f)
    (ordinarySlot : ∀ e, (S.slotAlg e).DGFunctor R3o) where
  /-- Sector factors `F₁^χ` of `F₁ = S_A ⊗_{J_a} F'` (X l.7982, 8068–8072). -/
  F1 : Bool → DGCat k
  /-- Intermediate algebra `F₁#^χ` for full collars at `A` (X l.8019–8023). -/
  F1sharp : Bool → DGCat k
  /-- Sector factors `F₂^χ` of `F₂ = R_A ⊗_{C_a} F'` (X l.7982, 8068–8072). -/
  F2 : Bool → DGCat k
  /-- Intermediate algebra after replacing neighboring pants 0 (X l.8024–8028). -/
  F2afterZero : Bool → DGCat k
  /-- Intermediate algebra after replacing neighboring pants 0 and 1. -/
  F2afterOne : Bool → DGCat k
  /-- Sector map `F' → F₁^χ`. -/
  toF1 : ∀ χ, Fp.DGFunctor (F1 χ)
  /-- `toF1 χ` is surjective on objects. -/
  toF1Surj : ∀ χ, Function.Surjective (toF1 χ).obj
  /-- Each `toF1 χ` is a quasi-equivalence (X l.8080–8087). -/
  toF1Equiv : ∀ χ, (toF1 χ).IsQuasiFullyFaithful
  /-- Replace transverse collars at seam 3 by full collars. -/
  f1Axis : ∀ χ, (F1 χ).DGFunctor (F1sharp χ)
  /-- Replace full collar extension at seam 3 by the pants algebra. -/
  f1Cuff : ∀ χ, (F1sharp χ).DGFunctor (F2 χ)
  /-- Full-cofiber comparison for the axis change at seam 3. -/
  f1AxisSewing : ∀ χ, SewnCofibers (M.boundaryFirstJet 3).axisFirstJet (f1Axis χ)
  /-- Full-cofiber comparison for the cuff change at seam 3. -/
  f1CuffSewing : ∀ χ, SewnCofibers (M.boundaryFirstJet 3).fullFirstJet (f1Cuff χ)
  /-- Axis and cuff sewing share the same intermediate seam. -/
  f1SameSeam : ∀ χ, (f1AxisSewing χ).target = (f1CuffSewing χ).source
  /-- `f1Axis χ` is surjective on objects. -/
  f1AxisSurj : ∀ χ, Function.Surjective (f1Axis χ).obj
  /-- `f1Cuff χ` is surjective on objects (so `f12 = f1Axis ∘ f1Cuff` is surjective). -/
  f1CuffSurj : ∀ χ, Function.Surjective (f1Cuff χ).obj
  /-- Replace neighboring pants 0. -/
  f2Zero : ∀ χ, (F2 χ).DGFunctor (F2afterZero χ)
  /-- Replace neighboring pants 1. -/
  f2One : ∀ χ, (F2afterZero χ).DGFunctor (F2afterOne χ)
  /-- Replace neighboring pants 2 to reach `R_f^χ`. -/
  f2Two : ∀ χ, (F2afterOne χ).DGFunctor (M.sectors.alg χ)
  /-- Full-cofiber comparison for replacement at seam 0. -/
  f2ZeroSewing : ∀ χ, SewnCofibers (M.boundaryFirstJet 0).fullFirstJet (f2Zero χ)
  /-- Full-cofiber comparison for replacement at seam 1. -/
  f2OneSewing : ∀ χ, SewnCofibers (M.boundaryFirstJet 1).fullFirstJet (f2One χ)
  /-- Full-cofiber comparison for replacement at seam 2. -/
  f2TwoSewing : ∀ χ, SewnCofibers (M.boundaryFirstJet 2).fullFirstJet (f2Two χ)
  /-- `f2Zero χ` is surjective on objects. -/
  f2ZeroSurj : ∀ χ, Function.Surjective (f2Zero χ).obj
  /-- `f2One χ` is surjective on objects. -/
  f2OneSurj : ∀ χ, Function.Surjective (f2One χ).obj
  /-- Two incident exterior slots entering through the fork `F'` (X l.7972–7979). -/
  forkSlot : ∀ j, (S.slotAlg (incidentSlots j)).DGFunctor Fp
  /-- Compatibility of `forkSlot` with `lower`. -/
  forkSlotLower : ∀ j, (forkSlot j).comp lower = (ordinarySlot (incidentSlots j)).comp loc3
  /-- Unified exterior slot retention across all five seam replacements. -/
  exteriorRetains : ∀ χ j,
    (f1AxisSewing χ).Retains ((forkSlot j).comp (toF1 χ)) ∧
    (f1CuffSewing χ).Retains (((forkSlot j).comp (toF1 χ)).comp (f1Axis χ)) ∧
    (f2ZeroSewing χ).Retains (((forkSlot j).comp (toF1 χ)).comp ((f1Axis χ).comp (f1Cuff χ))) ∧
    (f2OneSewing χ).Retains
      ((((forkSlot j).comp (toF1 χ)).comp ((f1Axis χ).comp (f1Cuff χ))).comp (f2Zero χ)) ∧
    (f2TwoSewing χ).Retains
      (((((forkSlot j).comp (toF1 χ)).comp ((f1Axis χ).comp (f1Cuff χ))).comp
        (f2Zero χ)).comp (f2One χ))
  /-- Common relative diagonal in each sector of diagram (13.1) (X l.7989–8001). -/
  diagram : ∀ χ, DGCat.DGFunctor.CommonSewing
    (((toF1 χ).comp ((f1Axis χ).comp (f1Cuff χ))).comp
      (((f2Zero χ).comp (f2One χ)).comp (f2Two χ)))
    ((lower.comp omit3f).comp (M.sectors.proj χ))

namespace Section13SeamChainData

variable {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {M : PolygonModule S} {R3o R3f Fp : DGCat k}
  {omit3f : R3f.DGFunctor M.Rf} {lower : Fp.DGFunctor R3f} {loc3 : R3o.DGFunctor R3f}
  {ordinarySlot : ∀ e, (S.slotAlg e).DGFunctor R3o}
  (T : Section13SeamChainData M R3o R3f Fp omit3f lower loc3 ordinarySlot)

/-- Step 1 of Change (1): axis replacement at seam 3 (`F₁^χ → F₁#^χ`). -/
def axisStep (χ : Bool) : SeamReplacementStep (T.F1 χ) (T.F1sharp χ) where
  localSrc := (M.boundaryFirstJet 3).SstarFirstJet
  localTgt := (M.boundaryFirstJet 3).SsharpFirstJet
  localArrow := (M.boundaryFirstJet 3).axisFirstJet
  arrow := T.f1Axis χ
  localStrict := (M.boundaryFirstJet 3).axisStrict
  sewing := T.f1AxisSewing χ

/-- Step 2 of Change (1): full cuff replacement at seam 3 (`F₁#^χ → F₂^χ`). -/
def cuffStep (χ : Bool) : SeamReplacementStep (T.F1sharp χ) (T.F2 χ) where
  localSrc := (M.boundaryFirstJet 3).SsharpFirstJet
  localTgt := (M.boundaryFirstJet 3).RFirstJet
  localArrow := (M.boundaryFirstJet 3).fullFirstJet
  arrow := T.f1Cuff χ
  localStrict := M.thm_8_5_3 3
  sewing := T.f1CuffSewing χ

/-- Step 1 of Change (2): seam-0 replacement (`F₂^χ → F₂^(0,χ)`). -/
def zeroStep (χ : Bool) : SeamReplacementStep (T.F2 χ) (T.F2afterZero χ) where
  localSrc := (M.boundaryFirstJet 0).SsharpFirstJet
  localTgt := (M.boundaryFirstJet 0).RFirstJet
  localArrow := (M.boundaryFirstJet 0).fullFirstJet
  arrow := T.f2Zero χ
  localStrict := M.thm_8_5_3 0
  sewing := T.f2ZeroSewing χ

/-- Step 2 of Change (2): seam-1 replacement (`F₂^(0,χ) → F₂^(1,χ)`). -/
def oneStep (χ : Bool) : SeamReplacementStep (T.F2afterZero χ) (T.F2afterOne χ) where
  localSrc := (M.boundaryFirstJet 1).SsharpFirstJet
  localTgt := (M.boundaryFirstJet 1).RFirstJet
  localArrow := (M.boundaryFirstJet 1).fullFirstJet
  arrow := T.f2One χ
  localStrict := M.thm_8_5_3 1
  sewing := T.f2OneSewing χ

/-- Step 3 of Change (2): seam-2 replacement (`F₂^(1,χ) → R_f^χ`). -/
def twoStep (χ : Bool) : SeamReplacementStep (T.F2afterOne χ) (M.sectors.alg χ) where
  localSrc := (M.boundaryFirstJet 2).SsharpFirstJet
  localTgt := (M.boundaryFirstJet 2).RFirstJet
  localArrow := (M.boundaryFirstJet 2).fullFirstJet
  arrow := T.f2Two χ
  localStrict := M.thm_8_5_3 2
  sewing := T.f2TwoSewing χ

/-- The two-step Change (1) seam chain `F₁^χ → F₁#^χ → F₂^χ`. -/
def chain12 (χ : Bool) : SeamReplacementChain (T.F1 χ) (T.F2 χ) :=
  .cons (T.axisStep χ) (T.f1AxisSurj χ) (.single (T.cuffStep χ))

/-- The three-step Change (2) seam chain `F₂^χ → F₂^(0,χ) → F₂^(1,χ) → R_f^χ`. -/
def chain2R (χ : Bool) : SeamReplacementChain (T.F2 χ) (M.sectors.alg χ) :=
  .cons (T.zeroStep χ) (T.f2ZeroSurj χ)
    (.cons (T.oneStep χ) (T.f2OneSurj χ) (.single (T.twoStep χ)))

/-- Surjectivity of `f12 = (chain12 χ).composite` on objects. -/
theorem f12_surj (χ : Bool) : Function.Surjective (T.chain12 χ).composite.obj :=
  (T.f1CuffSurj χ).comp (T.f1AxisSurj χ)

/-- The full five-step Section 13 seam-replacement chain `F₁^χ → R_f^χ`, formed by appending
`chain12` and `chain2R`. -/
def fullChain (χ : Bool) : SeamReplacementChain (T.F1 χ) (M.sectors.alg χ) :=
  (T.chain12 χ).append (T.chain2R χ) (T.f12_surj χ)

/-- `fullChain χ` has length 5. -/
theorem fullChain_length (χ : Bool) : (T.fullChain χ).length = 5 := by
  rw [fullChain, SeamReplacementChain.length_append]
  rfl

/-- Strictness of Change (1) (`f12 : F₁^χ → F₂^χ`) directly from `SeamReplacementChain.strict`. -/
theorem f12_strict (χ : Bool) : (T.chain12 χ).composite.IsStrict :=
  (T.chain12 χ).strict

/-- Strictness of Change (2) (`f2R : F₂^χ → R_f^χ`) directly from `SeamReplacementChain.strict`. -/
theorem f2R_strict (χ : Bool) : (T.chain2R χ).composite.IsStrict :=
  (T.chain2R χ).strict

/-- Strictness of the full five-step composite `F₁^χ → R_f^χ`. -/
theorem f1R_strict (χ : Bool) : (T.fullChain χ).composite.IsStrict :=
  (T.fullChain χ).strict

include T in
/-- Strictness of the lower sector arrow `(lower.comp omit3f).comp (M.sectors.proj χ)` via
`SeamReplacementChain.strict_of_commonSewing` (Paper X l.8147). -/
theorem sector_strict (χ : Bool) :
    ((lower.comp omit3f).comp (M.sectors.proj χ)).IsStrict := by
  refine (T.fullChain χ).strict_of_commonSewing (T.toF1 χ) (T.toF1Surj χ) (T.toF1Equiv χ) ?_
  have hcomp : (T.toF1 χ).comp (T.fullChain χ).composite =
      ((T.toF1 χ).comp ((T.f1Axis χ).comp (T.f1Cuff χ))).comp
        (((T.f2Zero χ).comp (T.f2One χ)).comp (T.f2Two χ)) := by
    rw [fullChain, SeamReplacementChain.composite_append]
    rfl
  exact hcomp ▸ T.diagram χ

/-- Unified chain-level exterior retention of both incident fork slots across all five steps. -/
theorem fullChain_retains (χ : Bool) (j : Fin 2) :
    (T.fullChain χ).Retains ((T.forkSlot j).comp (T.toF1 χ)) := by
  rw [fullChain, SeamReplacementChain.retains_append]
  obtain ⟨h1, h2, h3, h4, h5⟩ := T.exteriorRetains χ j
  exact ⟨⟨h1, h2⟩, ⟨h3, h4, h5⟩⟩

/-- First-jet localization transfer across the full five-step seam chain: if an incident fork
slot first jet is invertible on `F'`, then it remains invertible at every stage of the upper
path (`F₁^χ`, `F₂^χ`, and `R_f^χ`) at every object and every telescope stage `r`. -/
theorem forkSlot_placedNext_quasiIso_sector (χ : Bool) (j : Fin 2)
    (hqi : ((M.slotFirstJet (incidentSlots j)).placedNext (T.forkSlot j)
      (M.slotVacuum (incidentSlots j))
      ((T.forkSlot j).obj (M.slotVacuum (incidentSlots j))) 0).QuasiIso) :
    (∀ a r, ((M.slotFirstJet (incidentSlots j)).placedNext ((T.forkSlot j).comp (T.toF1 χ))
      (M.slotVacuum (incidentSlots j)) a r).QuasiIso) ∧
    (∀ a r, ((M.slotFirstJet (incidentSlots j)).placedNext
      (((T.forkSlot j).comp (T.toF1 χ)).comp (T.chain12 χ).composite)
      (M.slotVacuum (incidentSlots j)) a r).QuasiIso) ∧
    (∀ a r, ((M.slotFirstJet (incidentSlots j)).placedNext
      (((T.forkSlot j).comp (T.toF1 χ)).comp (T.fullChain χ).composite)
      (M.slotVacuum (incidentSlots j)) a r).QuasiIso) := by
  have hf1 : ∀ a r, ((M.slotFirstJet (incidentSlots j)).placedNext
      ((T.forkSlot j).comp (T.toF1 χ)) (M.slotVacuum (incidentSlots j)) a r).QuasiIso :=
    fun a r => (M.slotFirstJet (incidentSlots j)).placedNext_quasiIso_comp
      (T.forkSlot j) (T.toF1 χ) (M.slotVacuum (incidentSlots j)) hqi a r
  refine ⟨hf1, ?_, ?_⟩
  · intro a r
    exact (T.chain12 χ).placedNext_quasiIso (M.slotFirstJet (incidentSlots j))
      ((T.forkSlot j).comp (T.toF1 χ)) (M.slotVacuum (incidentSlots j)) (hf1 _ 0) a r
  · intro a r
    exact (T.fullChain χ).placedNext_quasiIso (M.slotFirstJet (incidentSlots j))
      ((T.forkSlot j).comp (T.toF1 χ)) (M.slotVacuum (incidentSlots j)) (hf1 _ 0) a r

end Section13SeamChainData

/-- Direct `PageEstimateData M` constructor assembling the entire Section 13 seam-replacement
sector from `Section13SeamChainData` (Paper X, Sections 11 & 13). -/
def PageEstimateData.ofSeamChain {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
    (M : PolygonModule S)
    (R3o : DGCat k) (pt3o : R3o.Obj) (omit3o : R3o.DGFunctor S.R)
    (kO3 : ((omit3o.restrictLeft S.Kmod).obj pt3o).V)
    (kO3Closed : ((omit3o.restrictLeft S.Kmod).obj pt3o).d kO3 = 0)
    (kO3Deg : kO3 ∈ ((omit3o.restrictLeft S.Kmod).obj pt3o).deg 0 0)
    (omit3oPt : omit3o.obj pt3o = S.pt)
    (kO3Eq : HEq kO3 S.kO)
    (pageGeometry : PageCalculation.PageTestGeometry R3o pt3o)
    (pageTests : PageCalculation.PageTestModel pageGeometry)
    (resK : CellResolution pageGeometry.test (omit3o.restrictLeft S.Kmod))
    (resCone : CellResolution pageGeometry.test
      (DGCat.LeftModule.cone ((omit3o.restrictLeft S.Kmod).ofElement pt3o kO3 kO3Closed kO3Deg)))
    (R3f : DGCat k) (omit3f : R3f.DGFunctor M.Rf) (omit3fSurj : Function.Surjective omit3f.obj)
    (Fp : DGCat k) (ptF : Fp.Obj)
    (lower : Fp.DGFunctor R3f) (lowerSurj : Function.Surjective lower.obj)
    (lowerStrict : lower.IsStrict) (lowerPt : omit3f.obj (lower.obj ptF) = M.ptf)
    (loc3 : R3o.DGFunctor R3f) (loc3Pt : loc3.obj pt3o = lower.obj ptF)
    (ordinarySlot : ∀ e, (S.slotAlg e).DGFunctor R3o)
    (ordinarySlotVacuum : ∀ e, (ordinarySlot e).comp omit3o = S.slotToR e)
    (ordinarySlotPt : ∀ e, (ordinarySlot e).obj (M.slotVacuum e) = pt3o)
    (localizedSlotVacuum : ∀ e, ((ordinarySlot e).comp loc3).comp omit3f =
      (S.slotToR e).comp M.vacuumToFinal)
    (invertedSlotJets : ∀ e a,
      ((M.slotFirstJet e).placedNext ((ordinarySlot e).comp loc3) (M.slotVacuum e) a 0).QuasiIso)
    (markedLocalization : DGCat.DGFunctor.MarkedInduction loc3
      ((omit3o.restrictLeft S.Kmod).ofElement pt3o kO3 kO3Closed kO3Deg)
      (loc3Pt.symm ▸ (omit3f.restrictLeft M.Kf).ofElement (lower.obj ptF)
        (M.Kf.elemAt lowerPt M.kOf) (M.Kf.elemAt_closed lowerPt M.kOf_closed)
        (M.Kf.elemAt_deg lowerPt M.kOf_deg)))
    (seamChain : Section13SeamChainData M R3o R3f Fp omit3f lower loc3 ordinarySlot) :
    PageEstimateData M where
  R3o := R3o
  pt3o := pt3o
  omit3o := omit3o
  kO3 := kO3
  kO3_closed := kO3Closed
  kO3_deg := kO3Deg
  omit3o_pt := omit3oPt
  kO3_eq := kO3Eq
  pageGeometry := pageGeometry
  pageTests := pageTests
  resK := resK
  resCone := resCone
  R3f := R3f
  omit3f := omit3f
  omit3f_surj := omit3fSurj
  Fp := Fp
  ptF := ptF
  lower := lower
  lower_surj := lowerSurj
  lower_strict := lowerStrict
  lower_pt := lowerPt
  loc3 := loc3
  loc3_pt := loc3Pt
  ordinarySlot := ordinarySlot
  ordinarySlot_vacuum := ordinarySlotVacuum
  ordinarySlot_pt := ordinarySlotPt
  localizedSlot_vacuum := localizedSlotVacuum
  invertedSlotJets := invertedSlotJets
  markedLocalization := markedLocalization
  F1 := seamChain.F1
  F2 := seamChain.F2
  toF1 := seamChain.toF1
  toF1_surj := seamChain.toF1Surj
  toF1_equiv := seamChain.toF1Equiv
  f12 χ := (seamChain.chain12 χ).composite
  f12_surj := seamChain.f12_surj
  f2R χ := (seamChain.chain2R χ).composite
  F1sharp := seamChain.F1sharp
  f1Axis := seamChain.f1Axis
  f1Cuff := seamChain.f1Cuff
  f1AxisSewing := seamChain.f1AxisSewing
  f1CuffSewing := seamChain.f1CuffSewing
  f1_same_seam := seamChain.f1SameSeam
  f12_eq _ := rfl
  f1Axis_surj := seamChain.f1AxisSurj
  F2afterZero := seamChain.F2afterZero
  F2afterOne := seamChain.F2afterOne
  f2Zero := seamChain.f2Zero
  f2One := seamChain.f2One
  f2Two := seamChain.f2Two
  f2ZeroSewing := seamChain.f2ZeroSewing
  f2OneSewing := seamChain.f2OneSewing
  f2TwoSewing := seamChain.f2TwoSewing
  f2R_eq _ := rfl
  f2Zero_surj := seamChain.f2ZeroSurj
  f2One_surj := seamChain.f2OneSurj
  forkSlot := seamChain.forkSlot
  fork_slot_lower := seamChain.forkSlotLower
  exterior_axis χ j := (seamChain.exteriorRetains χ j).1
  exterior_cuff χ j := (seamChain.exteriorRetains χ j).2.1
  exterior_zero χ j := (seamChain.exteriorRetains χ j).2.2.1
  exterior_one χ j := (seamChain.exteriorRetains χ j).2.2.2.1
  exterior_two χ j := (seamChain.exteriorRetains χ j).2.2.2.2
  diagram := seamChain.diagram

/-- Direct `CubePageEstimateData M` constructor assembling the Section 13 seam-replacement
sector from `Section13SeamChainData` together with C11 surgery-cube support inputs
(`CubeSupportInputs`, Paper X Sections 11 & 13). -/
def CubePageEstimateData.ofSeamChain {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
    (M : PolygonModule S)
    (R3o : DGCat k) (pt3o : R3o.Obj) (omit3o : R3o.DGFunctor S.R)
    (kO3 : ((omit3o.restrictLeft S.Kmod).obj pt3o).V)
    (kO3Closed : ((omit3o.restrictLeft S.Kmod).obj pt3o).d kO3 = 0)
    (kO3Deg : kO3 ∈ ((omit3o.restrictLeft S.Kmod).obj pt3o).deg 0 0)
    (omit3oPt : omit3o.obj pt3o = S.pt)
    (kO3Eq : HEq kO3 S.kO)
    (pageGeometry : PageCalculation.PageTestGeometry R3o pt3o)
    (nonpositiveR3o : R3o.NonpositiveHomological)
    (cubeInputs : ∀ T : R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.CubeSupportInputs pageGeometry (T.upperTruncation nonpositiveR3o n))
    (resK : CellResolution pageGeometry.test (omit3o.restrictLeft S.Kmod))
    (resCone : CellResolution pageGeometry.test
      (DGCat.LeftModule.cone ((omit3o.restrictLeft S.Kmod).ofElement pt3o kO3 kO3Closed kO3Deg)))
    (R3f : DGCat k) (omit3f : R3f.DGFunctor M.Rf) (omit3fSurj : Function.Surjective omit3f.obj)
    (Fp : DGCat k) (ptF : Fp.Obj)
    (lower : Fp.DGFunctor R3f) (lowerSurj : Function.Surjective lower.obj)
    (lowerStrict : lower.IsStrict) (lowerPt : omit3f.obj (lower.obj ptF) = M.ptf)
    (loc3 : R3o.DGFunctor R3f) (loc3Pt : loc3.obj pt3o = lower.obj ptF)
    (ordinarySlot : ∀ e, (S.slotAlg e).DGFunctor R3o)
    (ordinarySlotVacuum : ∀ e, (ordinarySlot e).comp omit3o = S.slotToR e)
    (ordinarySlotPt : ∀ e, (ordinarySlot e).obj (M.slotVacuum e) = pt3o)
    (localizedSlotVacuum : ∀ e, ((ordinarySlot e).comp loc3).comp omit3f =
      (S.slotToR e).comp M.vacuumToFinal)
    (invertedSlotJets : ∀ e a,
      ((M.slotFirstJet e).placedNext ((ordinarySlot e).comp loc3) (M.slotVacuum e) a 0).QuasiIso)
    (markedLocalization : DGCat.DGFunctor.MarkedInduction loc3
      ((omit3o.restrictLeft S.Kmod).ofElement pt3o kO3 kO3Closed kO3Deg)
      (loc3Pt.symm ▸ (omit3f.restrictLeft M.Kf).ofElement (lower.obj ptF)
        (M.Kf.elemAt lowerPt M.kOf) (M.Kf.elemAt_closed lowerPt M.kOf_closed)
        (M.Kf.elemAt_deg lowerPt M.kOf_deg)))
    (seamChain : Section13SeamChainData M R3o R3f Fp omit3f lower loc3 ordinarySlot) :
    CubePageEstimateData M where
  R3o := R3o
  pt3o := pt3o
  omit3o := omit3o
  kO3 := kO3
  kO3_closed := kO3Closed
  kO3_deg := kO3Deg
  omit3o_pt := omit3oPt
  kO3_eq := kO3Eq
  pageGeometry := pageGeometry
  nonpositiveR3o := nonpositiveR3o
  cubeInputs := cubeInputs
  resK := resK
  resCone := resCone
  R3f := R3f
  omit3f := omit3f
  omit3f_surj := omit3fSurj
  Fp := Fp
  ptF := ptF
  lower := lower
  lower_surj := lowerSurj
  lower_strict := lowerStrict
  lower_pt := lowerPt
  loc3 := loc3
  loc3_pt := loc3Pt
  ordinarySlot := ordinarySlot
  ordinarySlot_vacuum := ordinarySlotVacuum
  ordinarySlot_pt := ordinarySlotPt
  localizedSlot_vacuum := localizedSlotVacuum
  invertedSlotJets := invertedSlotJets
  markedLocalization := markedLocalization
  F1 := seamChain.F1
  F2 := seamChain.F2
  toF1 := seamChain.toF1
  toF1_surj := seamChain.toF1Surj
  toF1_equiv := seamChain.toF1Equiv
  f12 χ := (seamChain.chain12 χ).composite
  f12_surj := seamChain.f12_surj
  f2R χ := (seamChain.chain2R χ).composite
  F1sharp := seamChain.F1sharp
  f1Axis := seamChain.f1Axis
  f1Cuff := seamChain.f1Cuff
  f1AxisSewing := seamChain.f1AxisSewing
  f1CuffSewing := seamChain.f1CuffSewing
  f1_same_seam := seamChain.f1SameSeam
  f12_eq _ := rfl
  f1Axis_surj := seamChain.f1AxisSurj
  F2afterZero := seamChain.F2afterZero
  F2afterOne := seamChain.F2afterOne
  f2Zero := seamChain.f2Zero
  f2One := seamChain.f2One
  f2Two := seamChain.f2Two
  f2ZeroSewing := seamChain.f2ZeroSewing
  f2OneSewing := seamChain.f2OneSewing
  f2TwoSewing := seamChain.f2TwoSewing
  f2R_eq _ := rfl
  f2Zero_surj := seamChain.f2ZeroSurj
  f2One_surj := seamChain.f2OneSurj
  forkSlot := seamChain.forkSlot
  fork_slot_lower := seamChain.forkSlotLower
  exterior_axis χ j := (seamChain.exteriorRetains χ j).1
  exterior_cuff χ j := (seamChain.exteriorRetains χ j).2.1
  exterior_zero χ j := (seamChain.exteriorRetains χ j).2.2.1
  exterior_one χ j := (seamChain.exteriorRetains χ j).2.2.2.1
  exterior_two χ j := (seamChain.exteriorRetains χ j).2.2.2.2
  diagram := seamChain.diagram

/-- Direct `CubePageEstimateData M` constructor where BOTH the lower path `lower : F' → R̂₃`
(via `lowerChain : SeamReplacementChain Fp R3f`) and the upper five-step sector path
(via `Section13SeamChainData`) are supplied as composable `SeamReplacementChain`s, and
`invertedSlotJets` is discharged automatically from a `FirstJetLocalization` on `loc3`
(Paper X, Sections 11 & 13, l.7972–8094). -/
def CubePageEstimateData.ofSeamChains {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
    (M : PolygonModule S)
    (R3o : DGCat k) (pt3o : R3o.Obj) (omit3o : R3o.DGFunctor S.R)
    (kO3 : ((omit3o.restrictLeft S.Kmod).obj pt3o).V)
    (kO3Closed : ((omit3o.restrictLeft S.Kmod).obj pt3o).d kO3 = 0)
    (kO3Deg : kO3 ∈ ((omit3o.restrictLeft S.Kmod).obj pt3o).deg 0 0)
    (omit3oPt : omit3o.obj pt3o = S.pt)
    (kO3Eq : HEq kO3 S.kO)
    (pageGeometry : PageCalculation.PageTestGeometry R3o pt3o)
    (nonpositiveR3o : R3o.NonpositiveHomological)
    (cubeInputs : ∀ T : R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.CubeSupportInputs pageGeometry (T.upperTruncation nonpositiveR3o n))
    (resK : CellResolution pageGeometry.test (omit3o.restrictLeft S.Kmod))
    (resCone : CellResolution pageGeometry.test
      (DGCat.LeftModule.cone ((omit3o.restrictLeft S.Kmod).ofElement pt3o kO3 kO3Closed kO3Deg)))
    (R3f : DGCat k) (omit3f : R3f.DGFunctor M.Rf) (omit3fSurj : Function.Surjective omit3f.obj)
    (Fp : DGCat k) (ptF : Fp.Obj)
    (lowerChain : SeamReplacementChain Fp R3f)
    (lowerSurj : Function.Surjective lowerChain.composite.obj)
    (lowerPt : omit3f.obj (lowerChain.composite.obj ptF) = M.ptf)
    (loc3 : R3o.DGFunctor R3f) (loc3Pt : loc3.obj pt3o = lowerChain.composite.obj ptF)
    (ordinarySlot : ∀ e, (S.slotAlg e).DGFunctor R3o)
    (ordinarySlotVacuum : ∀ e, (ordinarySlot e).comp omit3o = S.slotToR e)
    (ordinarySlotPt : ∀ e, (ordinarySlot e).obj (M.slotVacuum e) = pt3o)
    (localizedSlotVacuum : ∀ e, ((ordinarySlot e).comp loc3).comp omit3f =
      (S.slotToR e).comp M.vacuumToFinal)
    (ordinaryJets : Fin 11 → FirstJet R3o)
    (localizedJets : Fin 11 → FirstJet R3f)
    (slotPreserved : ∀ e, (M.slotFirstJet e).PreservedBy (ordinaryJets e) (ordinarySlot e))
    (loc3FirstJets : FirstJetLocalization ordinaryJets localizedJets loc3)
    (markedLocalization : DGCat.DGFunctor.MarkedInduction loc3
      ((omit3o.restrictLeft S.Kmod).ofElement pt3o kO3 kO3Closed kO3Deg)
      (loc3Pt.symm ▸ (omit3f.restrictLeft M.Kf).ofElement (lowerChain.composite.obj ptF)
        (M.Kf.elemAt lowerPt M.kOf) (M.Kf.elemAt_closed lowerPt M.kOf_closed)
        (M.Kf.elemAt_deg lowerPt M.kOf_deg)))
    (seamChain : Section13SeamChainData M R3o R3f Fp omit3f lowerChain.composite loc3
      ordinarySlot) :
    CubePageEstimateData M :=
  CubePageEstimateData.ofSeamChain M R3o pt3o omit3o kO3 kO3Closed kO3Deg omit3oPt kO3Eq
    pageGeometry nonpositiveR3o cubeInputs resK resCone R3f omit3f omit3fSurj Fp ptF
    lowerChain.composite lowerSurj lowerChain.strict lowerPt loc3 loc3Pt ordinarySlot
    ordinarySlotVacuum ordinarySlotPt localizedSlotVacuum
    (fun e a => FirstJet.placedNext_quasiIso_of_localization loc3FirstJets
      ((slotPreserved e).comp (loc3FirstJets.preserves e)) (M.slotVacuum e) a 0)
    markedLocalization seamChain

/-- Construct `CleavedPolygonPackage S` (from `CleavedPolygonAssembly`) by discharging
`handlePositive` (Corollary 8.4), `thm_8_5_1` (Theorem 8.5(1)), `thm_8_5_2` (Theorem 8.5(2)),
and `boundaryFirstJet` (Theorem 8.5(3)) from `AlgebraPositiveTower`s and `LocalizedBoundary`s
built from marked geometric fiber / finite-jet / radial tests. -/
def CleavedPolygonPackage.ofBoundaryStrictness {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} (S : VacuumSewing G K pin)
    (annular : AnnularTheory k)
    (annularTie : AnnularComparison G.gl2 annular)
    (SH : Type) [CommRing SH] [Algebra k SH]
    (handleAlg : DGCat k)
    (classicalToHandle : (DGCat.ofAlgebra (k := k) SH).DGFunctor handleAlg)
    (handleTower : AlgebraPositiveTower classicalToHandle)
    (slotJet : Fin 11 → Type) [∀ e, CommRing (slotJet e)] [∀ e, Algebra k (slotJet e)]
    (jetToSlot : ∀ e, (DGCat.ofAlgebra (k := k) (slotJet e)).DGFunctor (S.slotAlg e))
    (slotTower : ∀ e, AlgebraPositiveTower (jetToSlot e))
    (seamClassical : Fin 8 → Type) [∀ i, CommRing (seamClassical i)]
    [∀ i, Algebra k (seamClassical i)]
    (classicalToSeam : ∀ i, (DGCat.ofAlgebra (k := k) (seamClassical i)).DGFunctor (S.seamAlg i))
    (seamTower : ∀ i, AlgebraPositiveTower (classicalToSeam i))
    (cuffAlgebra : Fin 4 → Finset (Fin 3) → DGCat k)
    (cuffPlacement : ∀ i I, (cuffAlgebra i I).DGFunctor (S.seamAlg (i.castLE (by decide))))
    (slotToCuffs : ∀ i j, (S.slotAlg (pantsSlot i j)).DGFunctor (cuffAlgebra i Finset.univ))
    (cuffOnVacuum : ∀ i j,
      ((slotToCuffs i j).comp (cuffPlacement i Finset.univ)).comp
        (S.seamToR (i.castLE (by decide))) = S.slotToR (pantsSlot i j))
    (slotFirstJet : ∀ e, FirstJet (S.slotAlg e))
    (slotVacuum : ∀ e, (S.slotAlg e).Obj)
    (slotVacEq : ∀ e, (S.slotToR e).obj (slotVacuum e) = S.pt)
    (slotHolonomy : Fin 8 × Fin 8 → S.sweeps.Word)
    (slotFirstCoeff : ∀ e,
      let a := slotVacuum e
      HEq (((S.slotToR e).map a a).mapH
        (((S.slotAlg e).Hom a a).cls ((slotFirstJet e).cycle a) ((slotFirstJet e).closed a)))
        (S.locEnd.mapH (S.sweeps.vacuumCoeff (slotHolonomy (polygonSlotSeams e)) 1)))
    (cuffFirstJet : ∀ i, Fin 3 → Unit → FirstJet (cuffAlgebra i Finset.univ))
    (cuffFirstJetPres : ∀ i j,
      (slotFirstJet (pantsSlot i j)).PreservedBy (cuffFirstJet i j ()) (slotToCuffs i j))
    (boundary : ∀ i, BoundaryComparison _ _ (classicalToSeam (i.castLE (by decide)))
      (cuffPlacement i))
    (boundaryFirstJet : ∀ i, LocalizedBoundary (boundary i)
      (fun _ : Unit => (0 : Fin 3)) (cuffFirstJet i))
    (cableOrdinaryTests : Set (MvPolynomial (Fin 2) k))
    (Rcab : (CableLegs.category cableOrdinaryTests).LeftModule)
    (cabUnit : (Rcab.obj ()).V)
    (cabUnitClosed : (Rcab.obj ()).d cabUnit = 0)
    (cabUnitDeg : cabUnit ∈ (Rcab.obj ()).deg 0 0)
    (cableCounit : CableCounit Rcab () cabUnit)
    (matchedActive : MatchedArcs.ActiveData k)
    (matchedTests : Set (MvPolynomial MatchedArcs.Coordinate k))
    [IsDomain (MatchedArcs.OrderZeroRing matchedActive
      (MatchedArcs.cableTests cableOrdinaryTests matchedTests))]
    (exteriorMinorMem : MatchedArcs.exteriorMinorTest matchedActive ∈
      MatchedArcs.ordinary (MatchedArcs.cableTests cableOrdinaryTests matchedTests))
    (ordinaryCleaved : PageCalculation.CleavedPolygonModel S.N Rcab ())
    (ordinaryJetAlg : DGCat k)
    (ordinaryJetFunctor : ordinaryJetAlg.DGFunctor ordinaryCleaved.matchAlg)
    (ordinaryJetSurj : Function.Surjective ordinaryJetFunctor.obj)
    (ordinaryJetStrict : ordinaryJetFunctor.IsStrict)
    (ordinaryHandleBound : ∀ e, (ordinaryCleaved.handle.left e).HasRelativeBound 0)
    (ordinaryPolygonBound :
      ∀ r, (ordinaryJetFunctor.restrictLeft (ordinaryCleaved.polygon.left r)).HasRelativeBound 0)
    (Rf : DGCat k)
    (vacuumToFinal : S.R.DGFunctor Rf)
    (ptf : Rf.Obj)
    (Nf : Rf.RightModule)
    (Kf : Rf.LeftModule)
    (kOf : (Kf.obj ptf).V)
    (kOfClosed : (Kf.obj ptf).d kOf = 0)
    (kOfDeg : kOf ∈ (Kf.obj ptf).deg 0 0)
    (fin : GComplex.Hom S.Wclv (DGCat.barTensor Nf Kf))
    (finalCleaved : PageCalculation.CleavedPolygonModel Nf Rcab ())
    (finalJetAlg : DGCat k)
    (finalJetFunctor : finalJetAlg.DGFunctor finalCleaved.matchAlg)
    (finalJetSurj : Function.Surjective finalJetFunctor.obj)
    (finalJetStrict : finalJetFunctor.IsStrict)
    (finalHandleBound : ∀ e, (finalCleaved.handle.left e).HasRelativeBound 0)
    (finalPolygonBound :
      ∀ c, (finalJetFunctor.restrictLeft (finalCleaved.polygon.left c)).HasRelativeBound 0)
    (v0 : GComplex.Hom
      (DGCat.barTensor
        (MatchedArcs.cableScalarModule matchedActive cableOrdinaryTests matchedTests true) Rcab)
      (cleavedRelativeSkeleton finalJetFunctor finalCleaved.polygon finalCleaved.handle Rcab
        ptf () 0))
    (v0ConeCohGE : (GComplex.cone v0).CohGE 0) :
    CleavedPolygonPackage S where
  annular := annular
  annularTie := annularTie
  SH := SH
  handleAlg := handleAlg
  classicalToHandle := classicalToHandle
  handlePositive := handleTower.toPositiveComparison
  slotJet := slotJet
  jetToSlot := jetToSlot
  thm_8_5_1 e := (slotTower e).strict
  seamClassical := seamClassical
  classicalToSeam := classicalToSeam
  thm_8_5_2 i := (seamTower i).strict
  cuffAlgebra := cuffAlgebra
  cuffPlacement := cuffPlacement
  slotToCuffs := slotToCuffs
  cuff_on_vacuum := cuffOnVacuum
  slotFirstJet := slotFirstJet
  slotVacuum := slotVacuum
  slot_vacuum := slotVacEq
  slotHolonomy := slotHolonomy
  slot_first_coefficient := slotFirstCoeff
  cuffFirstJet := cuffFirstJet
  cuff_first_jet := cuffFirstJetPres
  boundary := boundary
  boundaryFirstJet := boundaryFirstJet
  cableOrdinaryTests := cableOrdinaryTests
  Rcab := Rcab
  cabUnit := cabUnit
  cabUnit_closed := cabUnitClosed
  cabUnit_deg := cabUnitDeg
  cableCounit := cableCounit
  matchedActive := matchedActive
  matchedTests := matchedTests
  exteriorMinor_mem := exteriorMinorMem
  ordinaryCleaved := ordinaryCleaved
  ordinaryJetAlg := ordinaryJetAlg
  ordinaryJetFunctor := ordinaryJetFunctor
  ordinaryJet_surj := ordinaryJetSurj
  ordinaryJet_strict := ordinaryJetStrict
  ordinaryHandle_bound := ordinaryHandleBound
  ordinaryPolygon_bound := ordinaryPolygonBound
  Rf := Rf
  vacuumToFinal := vacuumToFinal
  ptf := ptf
  Nf := Nf
  Kf := Kf
  kOf := kOf
  kOf_closed := kOfClosed
  kOf_deg := kOfDeg
  fin := fin
  finalCleaved := finalCleaved
  finalJetAlg := finalJetAlg
  finalJetFunctor := finalJetFunctor
  finalJet_surj := finalJetSurj
  finalJet_strict := finalJetStrict
  finalHandle_bound := finalHandleBound
  finalPolygon_bound := finalPolygonBound
  v0 := v0
  v0_cone_cohGE := v0ConeCohGE

/-- **End-to-end Section 13 survival and scalar injection** from `CubePageEstimateData`
assembled via `CubePageEstimateData.ofSeamChain` (or `.ofSeamChains`) together with the
signed vacuum boundary `volume_fixes_kO`: recovers `f12_strict`, `f2R_strict`, `sector_strict`,
Theorem 11.1, Theorem 11.1_f, Theorem 13.1, and `scalFin_injective`. -/
theorem CubePageEstimateData.toPageEstimate_survival {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
    {M : PolygonModule S} (D : CubePageEstimateData M)
    (volumeFixes : ∃ v, (M.Kf.obj M.ptf).d v =
      M.Kf.actL M.ptf M.ptf (M.volume M.ptf) M.kOf - M.kOf) :
    let P : PageEstimate M := ⟨D.toPageEstimateData, volumeFixes⟩
    (∀ χ, (P.f12 χ).IsStrict) ∧
    (∀ χ, (P.f2R χ).IsStrict) ∧
    (∀ χ, ((P.lower.comp P.omit3f).comp (M.sectors.proj χ)).IsStrict) ∧
    M.Wfin.CohGE 0 ∧
    Function.Injective M.scalFin := by
  let P : PageEstimate M := ⟨D.toPageEstimateData, volumeFixes⟩
  exact ⟨P.f12_strict, P.f2R_strict, P.sector_strict, P.thm_13_1.1, P.scalFin_injective⟩

end ExoticS4
