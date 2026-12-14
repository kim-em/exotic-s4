import ExoticS4.Paper.Manifold.SatelliteTwoBankRimRectangleGlue
import ExoticS4.Paper.Manifold.SatelliteIntrinsicOpenPunctureWallLocal
import ExoticS4.Paper.Manifold.SatelliteFullOuterSeamSourceCalibration

/-!
# Transfer of a relative rim patch through the marked pants

Two embedded rectangles in one normalized pair of pants have the same
image if their boundary parametrizations agree and their open interior
images meet. The resulting comparison agrees with the original comparison
on the three cuff parametrizations and off the open patch. This applies to
the boundary marking of X, §2.2, lines 652–656 and §2.4, lines 864–883.
-/

open TauCeti Function Set Topology TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas StandardMarking SignedDepth DrilledTube

private abbrev PatchPlane := ℝ × ℝ
private abbrev PatchModel := 𝓘(ℝ, PatchPlane)
private abbrev PatchCylinder := (𝓡 1).prod 𝓘(ℝ, ℝ)
private abbrev IntrinsicBoundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

/-- The compact bar atlas used by its intrinsic boundary (X, lines 861–867). -/
local instance markedRimPatchBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- Smoothness of the compact bar atlas (X, §2.4, lines 861–867). -/
local instance markedRimPatchBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced smooth structure on the boundary of the compact bar
(X, §2.4, lines 861–867). -/
local instance markedRimPatchBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

open private openWallPantsInclusion_local from
  ExoticS4.Paper.Manifold.SatelliteIntrinsicOpenPunctureWallLocal

/-- The open patch in the marked surface corresponding to the interior
of a rectangle parametrized in one normalized pair of pants
(X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def markedRimPatch {a b l u : ℝ} (i : Fin 2)
    (f : ClosedRimRectangle a b l u → planarPants) : Set MarkedSurface :=
  (pantsInclusion i ∘ f) '' RimRectangleInterior a b l u

/-- An open interior image in the normalized pants remains open in the
marked surface (X, §2.2, lines 652–656). -/
theorem isOpen_markedRimPatch {a b l u : ℝ} (i : Fin 2)
    (f : ClosedRimRectangle a b l u → planarPants)
    (hf : IsOpen (f '' RimRectangleInterior a b l u)) : IsOpen (markedRimPatch i f) := by
  rw [markedRimPatch, Function.comp_def, ← image_image (pantsInclusion i) f]
  exact (isOpenEmbedding_pantsInclusion i).isOpenMap _ hf

/-- Replace the rectangle parametrization in one normalized pair of pants.
The resulting comparison carries the new rectangle to the old image
pointwise in the rectangle parameter, agrees with the original comparison
off the open patch, and preserves each cuff parametrization
(X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_markedRimPatchReplacement (p : ℕ) (hp : Odd p) (i : Fin 2)
    (B : MarkedSurface ≃ₜ IntrinsicBoundary p hp) {a b l u : ℝ}
    (old new : ClosedRimRectangle a b l u → planarPants)
    (ho : IsEmbedding old) (hn : IsEmbedding new)
    (hoo : IsOpen (old '' RimRectangleInterior a b l u))
    (hno : IsOpen (new '' RimRectangleInterior a b l u))
    (hboundary : ∀ q, q.val ∉ OpenRimRectangle a b l u → old q = new q)
    (hmeet : (old '' RimRectangleInterior a b l u ∩ new '' RimRectangleInterior a b l u).Nonempty) :
    ∃ B' : MarkedSurface ≃ₜ IntrinsicBoundary p hp,
      (∀ q, B' (pantsInclusion i (new q)) = B (pantsInclusion i (old q))) ∧
      EqOn B' B (markedRimPatch i old)ᶜ ∧
      ∀ j w, B' (markedCuff j w) = B (markedCuff j w) := by
  let f := pantsInclusion i ∘ old
  let g := pantsInclusion i ∘ new
  have hf : IsEmbedding f := (isOpenEmbedding_pantsInclusion i).isEmbedding.comp ho
  have hg : IsEmbedding g := (isOpenEmbedding_pantsInclusion i).isEmbedding.comp hn
  have hw : (f '' RimRectangleInterior a b l u ∩ g '' RimRectangleInterior a b l u).Nonempty := by
    obtain ⟨y, ⟨v, hv, he⟩, ⟨w, hw, hf'⟩⟩ := hmeet
    exact ⟨pantsInclusion i y, ⟨v, hv, congrArg (pantsInclusion i) he⟩,
      ⟨w, hw, congrArg (pantsInclusion i) hf'⟩⟩
  have hfixed : Disjoint (⋃ j : Fin 3, range (markedCuff j)) (markedRimPatch i old) := by
    refine disjoint_left.mpr ?_
    rintro y hy ⟨q, _, rfl⟩
    have hP : pantsInclusion i (old q) ∈ ⋃ j, range (pantsInclusion j) :=
      mem_iUnion_of_mem i (mem_range_self (old q))
    rw [pants_complement_cuffs] at hP
    exact hP hy
  obtain ⟨A, hA, hfA, hfar⟩ :=
    exists_ambient_rimRectangle_replacement f g hf hg
      (isOpen_markedRimPatch i old hoo) (isOpen_markedRimPatch i new hno)
      (fun q hq ↦ congrArg (pantsInclusion i) (hboundary q hq)) hw hfixed
  have fixedInv (x : MarkedSurface) (hx : A x = x) : A.symm x = x :=
    A.symm_apply_eq.mpr hx.symm
  let B' := A.symm.trans B
  refine ⟨B', ?_, ?_, ?_⟩
  · intro q
    change B (A.symm (g q)) = B (f q)
    rw [← congrFun hA q, Function.comp_apply, A.symm_apply_apply]
  · intro y hy
    exact congrArg B (fixedInv y (hfar y hy))
  · intro j w
    have h := hfA (mem_iUnion_of_mem j (mem_range_self w))
    exact congrArg B (fixedInv (markedCuff j w) h)

/-- A comparison is a local diffeomorphism at a point of the new rectangle
where the source and seam parametrizations are local diffeomorphisms in
common real coordinates (X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem markedRimPatch_local_of_param (p : ℕ) (hp : Odd p) (i : Fin 2) (e : Bool)
    {a b l u : ℝ} (B' : MarkedSurface ≃ₜ IntrinsicBoundary p hp)
    (new : ClosedRimRectangle a b l u → planarPants)
    (native : ClosedRimRectangle a b l u → fullOuterSeamDomain)
    (hEq : ∀ q, B' (pantsInclusion i (new q)) = fullOuterSeamMap p hp e (native q))
    {V : Opens PatchPlane} (ψ : V → ClosedRimRectangle a b l u) (v : V)
    (hnew : IsLocalDiffeomorphAt PatchModel 𝓘(ℝ, ℂ) ∞ (new ∘ ψ) v)
    (hnative : IsLocalDiffeomorphAt PatchModel PatchCylinder ∞ (native ∘ ψ) v) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ B' (pantsInclusion i (new (ψ v))) := by
  let G (q : V) := pantsInclusion i (new (ψ q))
  let T (q : V) := fullOuterSeamMap p hp e (native (ψ q))
  have hG : IsLocalDiffeomorphAt PatchModel 𝓘(ℝ, ℂ) ∞ G v :=
    hnew.comp (hg := openWallPantsInclusion_local i (new (ψ v)))
  have hT : IsLocalDiffeomorphAt PatchModel (𝓡 2) ∞ T v :=
    hnative.comp (hg := fullOuterSeamMap_local p hp e (native (ψ v)))
  have hBT : IsLocalDiffeomorphAt PatchModel (𝓡 2) ∞ (B' ∘ G) v :=
    hT.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ hEq (ψ q))
  exact IsLocalDiffeomorphAt.of_comp_right (f := B') (e := G) hBT hG

/-- A marked comparison with a prescribed parametrization on the closed rim
rectangle and prescribed values off its interior image and on the cuffs
(X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
structure MarkedRimPatchComparison (p : ℕ) (hp : Odd p) (i : Fin 2) (e : Bool)
    {a b l u : ℝ} (B : MarkedSurface ≃ₜ IntrinsicBoundary p hp)
    (old new : ClosedRimRectangle a b l u → planarPants)
    (native : ClosedRimRectangle a b l u → fullOuterSeamDomain) where
  /-- The homeomorphism from the marked surface to the intrinsic boundary. -/
  homeomorph : MarkedSurface ≃ₜ IntrinsicBoundary p hp
  /-- The prescribed outer seam parametrization throughout the closed rectangle. -/
  seam : ∀ q, homeomorph (pantsInclusion i (new q)) = fullOuterSeamMap p hp e (native q)
  /-- Agreement with the original comparison off the open patch. -/
  outside : EqOn homeomorph B (markedRimPatch i old)ᶜ
  /-- Pointwise agreement with the original comparison on all three cuff parametrizations. -/
  cuff : ∀ j w, homeomorph (markedCuff j w) = B (markedCuff j w)

variable {p : ℕ} {hp : Odd p} {i : Fin 2} {e : Bool} {a b l u : ℝ}
variable {B : MarkedSurface ≃ₜ IntrinsicBoundary p hp}
variable {old new : ClosedRimRectangle a b l u → planarPants}
variable {native : ClosedRimRectangle a b l u → fullOuterSeamDomain}

/-- The comparison is a local diffeomorphism at the preimage of a seam point
where both parametrizations have smooth local inverses
(X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem MarkedRimPatchComparison.local_of_param
    (C : MarkedRimPatchComparison p hp i e B old new native)
    {V : Opens PatchPlane} (ψ : V → ClosedRimRectangle a b l u) (v : V)
    (hnew : IsLocalDiffeomorphAt PatchModel 𝓘(ℝ, ℂ) ∞ (new ∘ ψ) v)
    (hnative : IsLocalDiffeomorphAt PatchModel PatchCylinder ∞ (native ∘ ψ) v) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ C.homeomorph
      (C.homeomorph.symm (fullOuterSeamMap p hp e (native (ψ v)))) := by
  rw [← C.seam (ψ v), C.homeomorph.symm_apply_apply]
  exact markedRimPatch_local_of_param p hp i e C.homeomorph new native C.seam ψ v hnew hnative

/-- If the original comparison sends the old rectangle to the prescribed seam
parametrization, a relative replacement sends the new rectangle to that same
parametrization (X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem nonempty_markedRimPatchComparison
    (ho : IsEmbedding old) (hn : IsEmbedding new)
    (hoo : IsOpen (old '' RimRectangleInterior a b l u))
    (hno : IsOpen (new '' RimRectangleInterior a b l u))
    (hboundary : ∀ q, q.val ∉ OpenRimRectangle a b l u → old q = new q)
    (hmeet : (old '' RimRectangleInterior a b l u ∩ new '' RimRectangleInterior a b l u).Nonempty)
    (hNative : ∀ q, B (pantsInclusion i (old q)) = fullOuterSeamMap p hp e (native q)) :
    Nonempty (MarkedRimPatchComparison p hp i e B old new native) := by
  obtain ⟨B', hpatch, hfar, hcuff⟩ :=
    exists_markedRimPatchReplacement p hp i B old new ho hn hoo hno hboundary hmeet
  exact ⟨⟨B', fun q ↦ (hpatch q).trans (hNative q), hfar, hcuff⟩⟩

/-- The rescaled radial boundary formula gives the prescribed outer seam
parametrization on the old rectangle, for either normalized pair of pants and
either end and for every winding and rounding parameter
(X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem nonempty_markedRimPatchComparison_of_rescaled
    (n : ℤ) (s : I) (E : ℂ ≃ₘ[ℝ] ℂ)
    (hB : ∀ z : planarPants, physicalBar p hp (B (pantsInclusion i z)).val =
      (radialRescaledPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) E).symm z.val)).val)
    (ho : IsEmbedding old) (hn : IsEmbedding new)
    (hoo : IsOpen (old '' RimRectangleInterior a b l u))
    (hno : IsOpen (new '' RimRectangleInterior a b l u))
    (hboundary : ∀ q, q.val ∉ OpenRimRectangle a b l u → old q = new q)
    (hmeet : (old '' RimRectangleInterior a b l u ∩ new '' RimRectangleInterior a b l u).Nonempty)
    (hnative : ∀ q, native q ∈
      (fullOuterSeamPantsReplacement p hp e (decide (i = 1)) n s E).source)
    (hOld : ∀ q, old q =
      fullOuterSeamPantsReplacement p hp e (decide (i = 1)) n s E (native q)) :
    Nonempty (MarkedRimPatchComparison p hp i e B old new native) := by
  apply nonempty_markedRimPatchComparison ho hn hoo hno hboundary hmeet
  intro q
  rw [hOld q]
  exact fullOuterSeamPantsReplacement_marks p hp e n s i E B hB (hnative q)

private theorem rimPatch_through_normalizedChart (J : OpenPartialHomeomorph PatchPlane planarPants)
    (f : ClosedRimRectangle a b l u → PatchPlane) (hf : IsEmbedding f)
    (hfo : IsOpen (f '' RimRectangleInterior a b l u)) (hJ : ∀ q, f q ∈ J.source) :
    IsEmbedding (J ∘ f) ∧ IsOpen ((J ∘ f) '' RimRectangleInterior a b l u) := by
  have he := hf.codRestrict J.source hJ
  refine ⟨IsEmbedding.subtypeVal.comp (J.toHomeomorphSourceTarget.isEmbedding.comp he), ?_⟩
  rw [Function.comp_def, ← image_image (J : PatchPlane → planarPants) f]
  apply J.isOpen_image_of_subset_source hfo
  rintro _ ⟨q, _, rfl⟩
  exact hJ q

/-- Transfer two pasted half-rectangle embeddings into a normalized pair of
pants by an open partial homeomorphism. The midpoint of the common edge has
the same image under both embeddings and lies in both interior images
(X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem nonempty_markedRimPatchComparison_of_twoBanks (hab : a < b) (hl : l < 0) (hu : 0 < u)
    (O N : RimRectangleBanks a b l u) (J : OpenPartialHomeomorph PatchPlane planarPants)
    (hJo : ∀ q, O.paste q ∈ J.source) (hJn : ∀ q, N.paste q ∈ J.source)
    (hboundary : ∀ q, q.val ∉ OpenRimRectangle a b l u → O.paste q = N.paste q)
    (hNative : ∀ q, B (pantsInclusion i (J (O.paste q))) =
      fullOuterSeamMap p hp e (native q)) :
    Nonempty (MarkedRimPatchComparison p hp i e B (J ∘ O.paste) (J ∘ N.paste) native) := by
  obtain ⟨ho, hoo⟩ := rimPatch_through_normalizedChart J O.paste
    O.paste_closedEmbedding.isEmbedding (O.paste_openInterior hl hu) hJo
  obtain ⟨hn, hno⟩ := rimPatch_through_normalizedChart J N.paste
    N.paste_closedEmbedding.isEmbedding (N.paste_openInterior hl hu) hJn
  let q : ClosedRimRectangle a b l u :=
    ⟨((a + b) / 2, 0), ⟨⟨by linarith, by linarith⟩, hl.le, hu.le⟩⟩
  have hq : q ∈ RimRectangleInterior a b l u :=
    ⟨⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩, hl, hu⟩
  have hmeet : ((J ∘ O.paste) '' RimRectangleInterior a b l u ∩
      (J ∘ N.paste) '' RimRectangleInterior a b l u).Nonempty :=
    ⟨J q.val, ⟨q, hq, congrArg J (O.paste_zero q rfl)⟩,
      ⟨q, hq, congrArg J (N.paste_zero q rfl)⟩⟩
  exact nonempty_markedRimPatchComparison ho hn hoo hno
    (fun q hq ↦ congrArg J (hboundary q hq)) hmeet hNative

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
