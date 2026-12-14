import ExoticS4.Paper.Manifold.SatelliteRimHalfRectanglePasting
import ExoticS4.Paper.Manifold.SatelliteIntrinsicOpenPunctureWallLocal
import ExoticS4.Paper.Manifold.SatelliteFullOuterSeamSourceCalibration
import ExoticS4.Paper.Manifold.SatelliteBoundaryComparisonGerm
import ExoticS4.Paper.Manifold.SatelliteCompactRimGerm

/-!
# Transfer of a relative rim patch through the marked pants

Given two rectangle embeddings into one normalized pair of pants that agree on
the boundary and whose interior images are open and intersect, transfer the
outer seam parametrization from the old rectangle to the new one. The resulting
comparison preserves the three cuff parametrizations pointwise and agrees with
the original comparison off the open patch. This applies to the boundary marking
of Paper X, §2.2, lines 652–656 and §2.4, lines 864–883.
-/

open TauCeti Function Set Filter Topology TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas StandardMarking SignedDepth DrilledTube

private abbrev PatchPlane := ℝ × ℝ
private abbrev PatchModel := 𝓘(ℝ, PatchPlane)
private abbrev PatchCylinder := (𝓡 1).prod 𝓘(ℝ, ℝ)
private abbrev IntrinsicBoundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))

/-- The compact bar atlas used by its intrinsic boundary (Paper X, §2.4, lines 861–867). -/
local instance markedRimPatchBarChartedSpace (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- Smoothness of the compact bar atlas (Paper X, §2.4, lines 861–867). -/
local instance markedRimPatchBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced smooth structure on the boundary of the compact bar
(Paper X, §2.4, lines 861–867). -/
local instance markedRimPatchBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

open private openWallPantsInclusion_local from
  ExoticS4.Paper.Manifold.SatelliteIntrinsicOpenPunctureWallLocal

/-- Given a rectangle parametrization in one normalized pair of pants, take the
image of its interior in the marked surface
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def markedRimPatch {a b l u : ℝ} (i : Fin 2)
    (f : ClosedRimRectangle a b l u → planarPants) : Set MarkedSurface :=
  (pantsInclusion i ∘ f) '' RimRectangleInterior a b l u

/-- Given an open interior image in the normalized pants, its image in the marked
surface is open (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem isOpen_markedRimPatch {a b l u : ℝ} (i : Fin 2)
    (f : ClosedRimRectangle a b l u → planarPants)
    (hf : IsOpen (f '' RimRectangleInterior a b l u)) : IsOpen (markedRimPatch i f) := by
  rw [markedRimPatch, Function.comp_def, ← image_image (pantsInclusion i) f]
  exact (isOpenEmbedding_pantsInclusion i).isOpenMap _ hf

/-- Given an embedded nondegenerate rim rectangle with open interior image,
the frontier of that open patch is exactly the image of its four sides
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem frontier_markedRimPatch {a b l u : ℝ} (hab : a < b) (hlu : l < u) (i : Fin 2)
    {old : ClosedRimRectangle a b l u → planarPants} (ho : IsEmbedding old)
    (hopen : IsOpen (markedRimPatch i old)) :
    frontier (markedRimPatch i old) =
      (pantsInclusion i ∘ old) '' (RimRectangleInterior a b l u)ᶜ := by
  let R := ClosedRimRectangle a b l u
  let S := RimRectangleInterior a b l u
  let : CompactSpace R := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let f := pantsInclusion i ∘ old
  have hf : IsEmbedding f := (isOpenEmbedding_pantsInclusion i).isEmbedding.comp ho
  have hclosed : IsClosedEmbedding f := ⟨hf, (isCompact_range hf.continuous).isClosed⟩
  have hval : (Subtype.val : R → ℝ × ℝ) '' S = OpenRimRectangle a b l u := by
    exact Subtype.coe_image_of_subset (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hclosure : closure S = univ := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hval, closure_prod_eq,
      closure_Ioo hab.ne, closure_Ioo hlu.ne]
    exact eq_univ_of_forall fun q ↦ q.property
  rw [frontier, hopen.interior_eq]
  change closure (f '' S) \ f '' S = f '' Sᶜ
  rw [hclosed.closure_image_eq, hclosure, ← image_sdiff hf.injective, compl_eq_univ_sdiff]

/-- Given a marked boundary homeomorphism and two rectangle embeddings in one normalized
pair of pants that agree on the boundary and whose interior images are open and intersect,
there is a homeomorphism sending the new rectangle to the original image with the same
parameters. It agrees with the original homeomorphism off the old interior image and at
every phase of each cuff (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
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

/-- Given a homeomorphism sending the new rectangle pointwise to the prescribed outer seam
parametrization, and a common parametrization by an open subset of the plane in which the
new rectangle and native seam domain maps are local diffeomorphisms at the chosen point,
the homeomorphism is a local diffeomorphism at the corresponding point of the marked surface
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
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

/-- Given an original marked boundary homeomorphism, old and new rectangle parametrizations,
and a map into the native seam domain, store a homeomorphism with the prescribed seam values
on the new rectangle and the original values off the old interior image and at every cuff phase
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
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

/-- Given relative agreement of the two parametrizations near a rectangle
point, the comparisons have the same ambient germ over its prescribed seam
image (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem MarkedRimPatchComparison.germEq_at_seam
    (C : MarkedRimPatchComparison p hp i e B old new native)
    (ho : IsEmbedding old)
    (hNative : ∀ q, B (pantsInclusion i (old q)) = fullOuterSeamMap p hp e (native q))
    {q : ClosedRimRectangle a b l u} (hnear : ∀ᶠ v in 𝓝 q, old v = new v) :
    BoundaryComparisonGermEq B C.homeomorph (fullOuterSeamMap p hp e (native q)) := by
  let : CompactSpace (ClosedRimRectangle a b l u) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let f := pantsInclusion i ∘ old
  have hf : IsEmbedding f := (isOpenEmbedding_pantsInclusion i).isEmbedding.comp ho
  have hpre : B.symm (fullOuterSeamMap p hp e (native q)) = f q := by
    rw [← hNative q, B.symm_apply_apply]
    rfl
  have hnew : C.homeomorph.symm (fullOuterSeamMap p hp e (native q)) = f q := by
    rw [← C.seam q, C.homeomorph.symm_apply_apply, ← hnear.self_of_nhds]
    rfl
  refine ⟨hpre.trans hnew.symm, hpre.symm ▸ ?_⟩
  apply compactRim_eventuallyEq hf C.outside.symm
  filter_upwards [hnear] with v hv
  exact (hNative v).trans (hv ▸ C.seam v).symm

/-- Given equal ambient germs over a seam point, the inverse comparisons
agree on a neighborhood of that point
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem BoundaryComparisonGermEq.symm_eventuallyEq
    {C : MarkedSurface ≃ₜ IntrinsicBoundary p hp} {y : IntrinsicBoundary p hp}
    (h : BoundaryComparisonGermEq B C y) : B.symm =ᶠ[𝓝 y] C.symm := by
  have hy : C (B.symm y) = y := by rw [h.1, C.apply_symm_apply]
  simpa only [hy] using homeomorph_symm_eventuallyEq (g := B) (h := C) h.2

/-- Given a marked comparison and a common parametrization by an open subset of the plane
in which the new rectangle and native seam domain maps are local diffeomorphisms at the
chosen point, the comparison is a local diffeomorphism at the preimage of the corresponding
seam point (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem MarkedRimPatchComparison.local_of_param
    (C : MarkedRimPatchComparison p hp i e B old new native)
    {V : Opens PatchPlane} (ψ : V → ClosedRimRectangle a b l u) (v : V)
    (hnew : IsLocalDiffeomorphAt PatchModel 𝓘(ℝ, ℂ) ∞ (new ∘ ψ) v)
    (hnative : IsLocalDiffeomorphAt PatchModel PatchCylinder ∞ (native ∘ ψ) v) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ C.homeomorph
      (C.homeomorph.symm (fullOuterSeamMap p hp e (native (ψ v)))) := by
  rw [← C.seam (ψ v), C.homeomorph.symm_apply_apply]
  exact markedRimPatch_local_of_param p hp i e C.homeomorph new native C.seam ψ v hnew hnative

/-- Given two rectangle embeddings in one normalized pair of pants that agree on the
boundary and whose interior images are open and intersect, and an original comparison
sending the old rectangle to the prescribed outer seam parametrization, the replacement
sends the new rectangle to that parametrization and retains the original values off the old
interior image and at every cuff phase (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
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

/-- Given a comparison satisfying the rescaled radial boundary formula on the chosen pair of
pants, and a native seam parametrization taking values in the source of the normalized pants
replacement and giving the old rectangle through that replacement, obtain the prescribed
seam values on the new rectangle. The rectangle embeddings must agree on the boundary
and have open, intersecting interior images. The comparison retains its values off the old
interior image and at every cuff phase (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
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

/-- Given a rectangle embedding into the source of a normalized pants
coordinate map, its image in the pants is embedded and its interior image
is open if the original interior image is open
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem rimPatch_comp_openPartialHomeomorph
    (J : OpenPartialHomeomorph PatchPlane planarPants)
    (f : ClosedRimRectangle a b l u → PatchPlane) (hf : IsEmbedding f)
    (hfo : IsOpen (f '' RimRectangleInterior a b l u)) (hJ : ∀ q, f q ∈ J.source) :
    IsEmbedding (J ∘ f) ∧ IsOpen ((J ∘ f) '' RimRectangleInterior a b l u) := by
  have he := hf.codRestrict J.source hJ
  refine ⟨IsEmbedding.subtypeVal.comp (J.toHomeomorphSourceTarget.isEmbedding.comp he), ?_⟩
  rw [Function.comp_def, ← image_image (J : PatchPlane → planarPants) f]
  apply J.isOpen_image_of_subset_source hfo
  rintro _ ⟨q, _, rfl⟩
  exact hJ q

/-- Given two pairs of half-rectangle embeddings that fix the common zero-depth edge,
preserve strict depth signs, and have relatively open images after removing the outer edges,
assume positive angular length and a depth interval straddling zero. Suppose the pasted maps
agree on the outer edges and take values in the source of an open partial homeomorphism into
one normalized pair of pants. The midpoint of the common edge witnesses intersection of their
interior images.
Given the prescribed outer seam parametrization on the old rectangle after composition, the
comparison transfers it to the new rectangle, preserving the values off the old interior image
and at every cuff phase (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem nonempty_markedRimPatchComparison_of_halfRectangles (hab : a < b) (hl : l < 0) (hu : 0 < u)
    (O N : RimHalfRectangleEmbeddings a b l u) (J : OpenPartialHomeomorph PatchPlane planarPants)
    (hJo : ∀ q, O.paste q ∈ J.source) (hJn : ∀ q, N.paste q ∈ J.source)
    (hboundary : ∀ q, q.val ∉ OpenRimRectangle a b l u → O.paste q = N.paste q)
    (hNative : ∀ q, B (pantsInclusion i (J (O.paste q))) =
      fullOuterSeamMap p hp e (native q)) :
    Nonempty (MarkedRimPatchComparison p hp i e B (J ∘ O.paste) (J ∘ N.paste) native) := by
  obtain ⟨ho, hoo⟩ := rimPatch_comp_openPartialHomeomorph J O.paste
    O.paste_closedEmbedding.isEmbedding (O.paste_openInterior hl hu) hJo
  obtain ⟨hn, hno⟩ := rimPatch_comp_openPartialHomeomorph J N.paste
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
