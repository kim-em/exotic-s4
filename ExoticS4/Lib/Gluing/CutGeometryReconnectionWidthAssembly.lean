module

public import ExoticS4.Lib.Gluing.CutGeometry
public import ExoticS4.Lib.Gluing.CollaredCut
public import ExoticS4.Lib.Gluing.CollarTransport
public import ExoticS4.Lib.Gluing.FaceApertures
public import ExoticS4.Lib.Gluing.ExteriorSubstitution
public import ExoticS4.Lib.Gluing.SweepGeometry
public import ExoticS4.Lib.Gluing.RedReconnection
public import ExoticS4.Lib.Gluing.SupportedReconnection
public import ExoticS4.Lib.Gluing.SweepWidth
public import ExoticS4.Lib.Gluing.SweepSegmentReading
public import ExoticS4.Lib.Gluing.ThomWidth
public import ExoticS4.Lib.Gluing.ThomFootOrientation
public import ExoticS4.Lib.Gluing.VacuumLiftExtension
public import ExoticS4.Lib.Gluing.TorusPairDisk
public import ExoticS4.Lib.Gluing.TorusPairsLift

/-!
# Cut geometry, collared transport, face apertures, reconnection, and Thom sweep-width assembly

This pure-library assembly unifies fifteen `ExoticS4.Lib.Gluing.*` leaf modules supporting
Paper F §§1–4 and Paper X §§2, 5, 8 into six integrated layers:

1. **Cut geometry, product collars, reading calculus, and collar transport**
   (`CutGeometry`, `CollaredCut`, `CollarTransport`, `VacuumLiftExtension`):
   functoriality of `SurfaceData.pullback` and `FramedLift.pullback` (via `FramedLift.ext_data`),
   bank partitions and `Filling.bankOrder` monotonicity, categorical laws for
   `ProductCollar.Reads`, involution symmetry of `reverseBand`, uniqueness of collared readings,
   and groupoid/pentagon homotopy laws for `BandTangle.transport`.
2. **Face apertures, nested substitution, and exterior cocone coherence**
   (`FaceApertures`, `ExteriorSubstitution`, `CutGeometry`):
   radial geometry of `Aperture.shell`, contravariance of `CutTangle.retained` under the
   fine-to-coarse aperture preorder `Apertures`, nerve equivalence discharge for every nested
   aperture comparison (including the nullary filling arrow `empty ≤ a`), chart-length and
   retained-lift compatibility, and contractibility obstructions generalizing `not_scalar`.
3. **Sweep geometry, red reconnection, supported reconnection, and lower-width factorization**
   (`SweepGeometry`, `RedReconnection`, `SupportedReconnection`):
   collar slice/slab/interior disjointness, equivalence and monotonicity calculus for
   `AgreeOutside` and `SameFace`, invariance of feet, width, transversality, determinants, and
   balance across an `IdentityBand`, explicit open-rectangle extraction from `exists_red_strip`,
   automatic existence of opposite-sign feet and protected reconnection strips at positive
   balanced cuts, and transitive chaining of supported lower-width factorizations.
4. **Thom homological degree, foot orientation calibration, sweep width, and segment readings**
   (`ThomWidth`, `ThomFootOrientation`, `SweepWidth`, `SweepSegmentReading`):
   pullback functoriality of `H₂`-vanishing, automatic evenness `2 ∣ width` and opposite-foot
   reconnection from `colorLift` without external balance hypotheses, boundary local-index
   agreement in collared readings, regularized `Segment` algebra (identity, shift, associativity,
   pole bounds, leading-term isolation, recut invariance), Verdier-quotient discharge of
   `SweepPerfectPage.leadingArrow` directly from `colorLift`, and matching-disk regularity.
5. **Vacuum lift extension, torus-pair disk reflection, and parallel torus-pairs transport**
   (`VacuumLiftExtension`, `TorusPairDisk`, `TorusPairsLift`, `CutGeometry`, `ThomWidth`):
   naturality, strict pullback recovery, and uniqueness of `FramedLift.extendVacuum`, symmetric
   extension across both negative and positive filling banks, strict reflection invariance of
   `TorusPairDisk.lift`, and equivalence-relation transport and `H₂`-vanishing of cap-supported
   `TorusPairsLift.placedLift`.
6. **Master unified assembly package and flagship cross-leaf certificates**
   (`CutGeometryReconnectionWidthPackage`):
   bundles all fifteen leaves into a single coherent geometric-algebraic package and proves
   simultaneous cross-leaf discharge theorems uniting cut/collar transport, aperture cocones,
   Thom-oriented foot balance, red reconnection, Verdier leading-arrow invertibility, and
   cap-supported torus-pair lifts.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Lib.Gluing.CutGeometryReconnectionWidthAssembly

open CategoryTheory CategoryTheory.Limits ContinuousMap Filter Metric Set Topology
open scoped ContDiff Manifold Topology Topology.Homotopy unitInterval

/-! ## Section 1: Cut geometry, product collars, reading calculus, and collar transport -/

section CutAndCollarTransport

/-! ### 1.1 Pullback functoriality of `SurfaceData` and `FramedLift` -/

/-- Pulling back a `SurfaceData` along the identity map is the identity. -/
theorem surfaceData_pullback_id {W : Type} (S : SurfaceData W) :
    S.pullback id = S := by
  cases S
  rfl

/-- Pulling back a `SurfaceData` respects function composition strictly. -/
theorem surfaceData_pullback_comp {W Y Z : Type} (S : SurfaceData W) (f : Y → W) (g : Z → Y) :
    (S.pullback f).pullback g = S.pullback (f ∘ g) := rfl

/-- Pulling back a `FramedLift` along the identity continuous map is strictly the identity,
certified via `FramedLift.ext_data` (`CutGeometry` + `VacuumLiftExtension`). -/
theorem framedLift_pullback_id {T : ThomModel} {W : Type} [TopologicalSpace W]
    {S : SurfaceData W} (L : FramedLift T S) :
    L.pullback (ContinuousMap.id W) = L :=
  FramedLift.ext_data (fun _ => rfl) rfl (fun _ _ => rfl)

/-- Pulling back a `FramedLift` respects composition of continuous maps strictly. -/
theorem framedLift_pullback_comp {T : ThomModel} {W Y Z : Type}
    [TopologicalSpace W] [TopologicalSpace Y] [TopologicalSpace Z]
    {S : SurfaceData W} (L : FramedLift T S) (f : C(Y, W)) (g : C(Z, Y)) :
    (L.pullback f).pullback g = L.pullback (f.comp g) :=
  FramedLift.ext_data (fun _ => rfl) rfl (fun _ _ => rfl)

/-- Pulling back the empty `FramedLift` along any continuous map yields the empty
`FramedLift` on the pulled-back surface. -/
theorem framedLift_pullback_empty {T : ThomModel} {W Y : Type}
    [TopologicalSpace W] [TopologicalSpace Y] {S : SurfaceData W}
    (hS : S.carrier = ∅) (f : C(Y, W)) :
    (FramedLift.empty T hS).pullback f =
      FramedLift.empty T (show (S.pullback f).carrier = ∅ by simp [SurfaceData.pullback, hS]) :=
  FramedLift.ext_data (fun _ => rfl) rfl (fun _ _ => rfl)

/-- The zero fiber of a `FramedLift` lies inside its open tube. -/
theorem framedLift_zero_fiber_subset_tube {T : ThomModel} {W : Type} [TopologicalSpace W]
    {S : SurfaceData W} (L : FramedLift T S) :
    L.collapse ⁻¹' {((0 : E2) : OnePoint E2)} ⊆ L.tube := by
  rw [L.zero_fiber]
  exact L.carrier_subset

/-- At time `0`, a pulled-back `FramedLift` path evaluates to `T.zero`. -/
theorem framedLift_pullback_path_zero {T : ThomModel} {W Y : Type}
    [TopologicalSpace W] [TopologicalSpace Y] {S : SurfaceData W}
    (L : FramedLift T S) (f : C(Y, W)) (y : Y) :
    (L.pullback f).path (0, y) = T.zero :=
  L.path.map_zero_left (f y)

/-- At time `1`, a pulled-back `FramedLift` path evaluates to the Thom sphere collapse. -/
theorem framedLift_pullback_path_one {T : ThomModel} {W Y : Type}
    [TopologicalSpace W] [TopologicalSpace Y] {S : SurfaceData W}
    (L : FramedLift T S) (f : C(Y, W)) (y : Y) :
    (L.pullback f).path (1, y) = T.sphere (L.collapse (f y)) :=
  L.path.map_one_left (f y)

/-! ### 1.2 Cut bank partitions, `bankOrder`, and `BankRestriction` matching -/

/-- The two closed banks of a cut cover the entire ambient manifold `X`. -/
theorem cut_bank_union_univ {X : ClosedSmooth4} (cut : Cut X) :
    cut.bank .neg ∪ cut.bank .pos = univ := by
  ext x
  simp only [mem_union, mem_univ, iff_true, Cut.bank, mem_ofPred_eq]
  exact le_total (cut.f x) 0

/-- The intersection of the two closed banks of a cut is exactly `cut.Face`. -/
theorem cut_bank_inter_eq_face {X : ClosedSmooth4} (cut : Cut X) :
    cut.bank .neg ∩ cut.bank .pos = cut.Face := by
  ext x
  simp only [mem_inter_iff, Cut.bank, Cut.Face, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- Every point of `cut.Face` lies in both banks of `cut`. -/
theorem cut_face_subset_bank {X : ClosedSmooth4} (cut : Cut X) (side : Cut.Side) :
    cut.Face ⊆ cut.bank side := by
  intro x hx
  have h0 : cut.f x = 0 := hx
  cases side <;> simp [Cut.bank, h0]

/-- The two closed face pieces of a seam cover the entire cutting face. -/
theorem seam_bank_union_univ {X : ClosedSmooth4} {cut : Cut X} (S : cut.Seam) :
    S.bank .neg ∪ S.bank .pos = univ := by
  ext x
  simp only [mem_union, mem_univ, iff_true, Cut.Seam.bank, mem_ofPred_eq]
  exact le_total (S.g x) 0

/-- The intersection of the two closed face pieces of a seam is exactly `S.carrier`. -/
theorem seam_bank_inter_eq_carrier {X : ClosedSmooth4} {cut : Cut X} (S : cut.Seam) :
    S.bank .neg ∩ S.bank .pos = S.carrier := by
  ext x
  simp only [mem_inter_iff, Cut.Seam.bank, Cut.Seam.carrier, mem_ofPred_eq]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- For positive collar width `w > 0`, the two displaced banks of a seam are disjoint. -/
theorem seam_displacedBank_disjoint {X : ClosedSmooth4} {cut : Cut X} (S : cut.Seam)
    {w : ℝ} (hw : 0 < w) :
    Disjoint (S.displacedBank w .neg) (S.displacedBank w .pos) := by
  rw [disjoint_left]
  intro x hneg hpos
  change S.g x ≤ -w at hneg
  change w ≤ S.g x at hpos
  linarith

/-- A displaced bank is contained in the corresponding undisplaced bank when `0 ≤ w`. -/
theorem seam_displacedBank_subset_bank {X : ClosedSmooth4} {cut : Cut X} (S : cut.Seam)
    {w : ℝ} (hw : 0 ≤ w) (side : Cut.Side) :
    S.displacedBank w side ⊆ S.bank side := by
  intro x hx
  cases side with
  | neg =>
    change S.g x ≤ -w at hx
    change S.g x ≤ 0
    linarith
  | pos =>
    change w ≤ S.g x at hx
    change 0 ≤ S.g x
    linarith

/-- The zero-width strip of a seam is exactly its carrier. -/
theorem seam_strip_zero_eq_carrier {X : ClosedSmooth4} {cut : Cut X} (S : cut.Seam) :
    S.strip 0 = S.carrier := by
  ext x
  simp only [Cut.Seam.strip, Cut.Seam.carrier, neg_zero, mem_ofPred_eq]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- Every positive-bank input chart precedes every non-positive-bank input chart in
`Filling.bankOrder`. -/
theorem bankOrder_pos_lt_neg {X : ClosedSmooth4} {o : X.Orientation} {H : FramedLink → Type}
    {c : SurfaceData X} (F : Filling H X o c) (cut : Cut X) (i j : Fin F.n)
    (hi : 0 < cut.f (F.chart ((F.bankOrder cut).val i) 0))
    (hj : cut.f (F.chart ((F.bankOrder cut).val j) 0) ≤ 0) :
    i < j := by
  have hlt : F.bankPosition cut ((F.bankOrder cut).val i) <
      F.bankPosition cut ((F.bankOrder cut).val j) := by
    unfold Filling.bankPosition
    rw [ite_eq_left hi, ite_eq_right (not_lt.mpr hj)]
    exact Nat.lt_of_lt_of_le ((F.bankOrder cut).val i).isLt (Nat.le_add_right _ _)
  exact ((F.bankOrder cut).property.lt_iff_lt).mp hlt

/-- Within the positive bank, `Filling.bankOrder` strictly preserves original chart indices. -/
theorem bankOrder_strictMono_pos {X : ClosedSmooth4} {o : X.Orientation} {H : FramedLink → Type}
    {c : SurfaceData X} (F : Filling H X o c) (cut : Cut X) {i j : Fin F.n}
    (hi : 0 < cut.f (F.chart ((F.bankOrder cut).val i) 0))
    (hj : 0 < cut.f (F.chart ((F.bankOrder cut).val j) 0))
    (hij : i < j) :
    (F.bankOrder cut).val i < (F.bankOrder cut).val j := by
  have hlt := (F.bankOrder cut).property hij
  change F.bankPosition cut ((F.bankOrder cut).val i) <
    F.bankPosition cut ((F.bankOrder cut).val j) at hlt
  unfold Filling.bankPosition at hlt
  rw [ite_eq_left hi, ite_eq_left hj] at hlt
  exact hlt

/-- Within the non-positive bank, `Filling.bankOrder` strictly preserves original chart indices. -/
theorem bankOrder_strictMono_neg {X : ClosedSmooth4} {o : X.Orientation} {H : FramedLink → Type}
    {c : SurfaceData X} (F : Filling H X o c) (cut : Cut X) {i j : Fin F.n}
    (hi : cut.f (F.chart ((F.bankOrder cut).val i) 0) ≤ 0)
    (hj : cut.f (F.chart ((F.bankOrder cut).val j) 0) ≤ 0)
    (hij : i < j) :
    (F.bankOrder cut).val i < (F.bankOrder cut).val j := by
  have hlt := (F.bankOrder cut).property hij
  change F.bankPosition cut ((F.bankOrder cut).val i) <
    F.bankPosition cut ((F.bankOrder cut).val j) at hlt
  unfold Filling.bankPosition at hlt
  rw [ite_eq_right (not_lt.mpr hi), ite_eq_right (not_lt.mpr hj)] at hlt
  exact Nat.lt_of_add_lt_add_left hlt

/-- If two bank lifts agree pointwise on collapse and path along the cutting face and the first
matches a cut tangle `t`, then the second also matches `t`. -/
theorem bankRestriction_matches_of_face_eq {X : ClosedSmooth4} {H : FramedLink → Type}
    {cut : Cut X} {side : Cut.Side} {T : ThomModel}
    {B : Filling.BankRestriction (H := H) cut side} {L₁ L₂ : B.Lift T} {t : CutTangle cut T}
    (h₁ : B.Matches L₁ t)
    (hc : ∀ x, L₂.collapse (B.includeFace x) = L₁.collapse (B.includeFace x))
    (hp : ∀ s x, L₂.path (s, B.includeFace x) = L₁.path (s, B.includeFace x)) :
    B.Matches L₂ t :=
  ⟨h₁.1, fun x => (hc x).trans (h₁.2.1 x), fun s x => (hp s x).trans (h₁.2.2 s x)⟩

/-- Both bank restrictions of a transverse filling match the same `CutTangle.ofFilling` and
therefore agree pointwise on collapse and full Thom path along `cut.Face`. -/
theorem restrictBank_both_match_and_agree {X : ClosedSmooth4} {o : X.Orientation}
    {H : FramedLink → Type} {c : SurfaceData X} {F : Filling H X o c} {cut : Cut X}
    (h : F.TransverseAt cut) {T : ThomModel}
    (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X))) :
    let Bneg := F.restrictBank h .neg
    let Bpos := F.restrictBank h .pos
    let Lneg := F.restrictBankLift h T L .neg
    let Lpos := F.restrictBankLift h T L .pos
    Bneg.Matches Lneg (CutTangle.ofFilling h L) ∧
    Bpos.Matches Lpos (CutTangle.ofFilling h L) ∧
    (∀ x, Lneg.collapse (Bneg.includeFace x) = Lpos.collapse (Bpos.includeFace x)) ∧
    (∀ s x, Lneg.path (s, Bneg.includeFace x) = Lpos.path (s, Bpos.includeFace x)) := by
  refine ⟨Filling.BankRestriction.restrict_matches h L .neg,
    Filling.BankRestriction.restrict_matches h L .pos, ?_, ?_⟩
  · intro x
    rfl
  · intro s x
    rfl

/-! ### 1.3 Categorical calculus of `ProductCollar.Reads`, `reverseBand`, and `Reading` -/

/-- `ProductCollar.Reads` is reflexive along the identity continuous map. -/
theorem reads_refl {T : ThomModel} {Y : Type} [TopologicalSpace Y]
    {A : SurfaceData Y} (L : FramedLift T A) :
    Cut.Seam.ProductCollar.Reads (ContinuousMap.id Y) L L :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- `ProductCollar.Reads` composes functorially along continuous maps. -/
theorem reads_comp {T : ThomModel} {Y W Z : Type}
    [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace Z]
    {A : SurfaceData Y} {B : SurfaceData W} {C : SurfaceData Z}
    {f : C(W, Y)} {g : C(Z, W)}
    {L₁ : FramedLift T A} {L₂ : FramedLift T B} {L₃ : FramedLift T C}
    (hf : Cut.Seam.ProductCollar.Reads f L₁ L₂)
    (hg : Cut.Seam.ProductCollar.Reads g L₂ L₃) :
    Cut.Seam.ProductCollar.Reads (f.comp g) L₁ L₃ where
  surface_eq := by
    have hs : (A.pullback f).pullback g = C := by
      rw [hf.surface_eq]
      exact hg.surface_eq
    exact hs
  collapse_eq z := (hf.collapse_eq (g z)).trans (hg.collapse_eq z)
  path_eq t z := (hf.path_eq t (g z)).trans (hg.path_eq t z)

/-- Every `FramedLift.pullback` is canonically read by its source lift. -/
theorem reads_pullback {T : ThomModel} {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W]
    {A : SurfaceData Y} (L : FramedLift T A) (f : C(W, Y)) :
    Cut.Seam.ProductCollar.Reads f L (L.pullback f) :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- If `L₁` reads `L₂` along `f`, then the zero fiber of `L₂` is the `f`-preimage of the
zero fiber of `L₁`. -/
theorem reads_zero_fiber_preimage {T : ThomModel} {Y W : Type}
    [TopologicalSpace Y] [TopologicalSpace W] {A : SurfaceData Y} {B : SurfaceData W}
    {f : C(W, Y)} {L₁ : FramedLift T A} {L₂ : FramedLift T B}
    (h : Cut.Seam.ProductCollar.Reads f L₁ L₂) :
    L₂.collapse ⁻¹' {((0 : E2) : OnePoint E2)} =
      f ⁻¹' (L₁.collapse ⁻¹' {((0 : E2) : OnePoint E2)}) := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, h.collapse_eq x]

/-- The negative end depth is strictly smaller than the positive end depth. -/
theorem endDepth_neg_lt_pos {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    (C : S.ProductCollar) :
    (C.endDepth .neg : ℝ) < (C.endDepth .pos : ℝ) := by
  simp only [Cut.Seam.ProductCollar.endDepth]
  linarith [C.width_pos]

/-- `halfDepth .neg` fixes the negative end of the collar. -/
theorem halfDepth_neg_endDepth_neg {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    (C : S.ProductCollar) :
    C.halfDepth .neg (C.endDepth .neg) = C.endDepth .neg := by
  apply Subtype.ext
  simp [Cut.Seam.ProductCollar.halfDepth, Cut.Seam.ProductCollar.endDepth]

/-- `halfDepth .pos` fixes the positive end of the collar. -/
theorem halfDepth_pos_endDepth_pos {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    (C : S.ProductCollar) :
    C.halfDepth .pos (C.endDepth .pos) = C.endDepth .pos := by
  apply Subtype.ext
  simp [Cut.Seam.ProductCollar.halfDepth, Cut.Seam.ProductCollar.endDepth]

/-- `halfBand .neg` fixes the negative end face of the collar strip. -/
theorem halfBand_neg_endInBand_neg {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    (C : S.ProductCollar) (x : S.carrier) :
    C.halfBand .neg (C.endInBand .neg x) = C.endInBand .neg x := by
  exact Prod.ext rfl (halfDepth_neg_endDepth_neg C)

/-- `halfBand .pos` fixes the positive end face of the collar strip. -/
theorem halfBand_pos_endInBand_pos {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    (C : S.ProductCollar) (x : S.carrier) :
    C.halfBand .pos (C.endInBand .pos x) = C.endInBand .pos x := by
  exact Prod.ext rfl (halfDepth_pos_endDepth_pos C)

/-- `mapDepth` preserves the identity reparametrization. -/
theorem mapDepth_id {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam} (C : S.ProductCollar) :
    C.mapDepth C (ContinuousMap.id I) = ContinuousMap.id _ := by
  ext z
  · rfl
  · simp [Cut.Seam.ProductCollar.mapDepth]

/-- `mapDepth` is strictly functorial under composition of interval reparametrizations. -/
theorem mapDepth_comp {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    (C D E : S.ProductCollar) (f : C(I, I)) (g : C(I, I)) :
    (D.mapDepth E g).comp (C.mapDepth D f) = C.mapDepth E (g.comp f) := by
  ext z
  · rfl
  · simp [Cut.Seam.ProductCollar.mapDepth]

/-- `reverseBand` is a strict involution on the joining strip. -/
theorem reverseBand_involutive {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    (C : S.ProductCollar) (z : S.carrier × Icc (-C.width) C.width) :
    C.reverseBand (C.reverseBand z) = z := by
  cases z with
  | mk x d =>
    apply Prod.ext
    · rfl
    · change C.depthParam (σ (C.depthParam.symm (C.depthParam (σ (C.depthParam.symm d))))) = d
      simp [unitInterval.symm_symm]

/-- Composing `reverseBand` with itself gives the identity continuous map. -/
theorem reverseBand_comp_self {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    (C : S.ProductCollar) :
    C.reverseBand.comp C.reverseBand = ContinuousMap.id _ :=
  ContinuousMap.ext (reverseBand_involutive C)

/-- `reverseBand` sends the negative end of the strip to the positive end. -/
theorem reverseBand_endInBand_neg {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    (C : S.ProductCollar) (x : S.carrier) :
    C.reverseBand (C.endInBand .neg x) = C.endInBand .pos x := by
  apply Prod.ext
  · rfl
  · change C.depthParam (σ (C.depthParam.symm (C.endDepth .neg))) = C.endDepth .pos
    rw [← C.depthParam_zero, Homeomorph.symm_apply_apply, unitInterval.symm_zero, C.depthParam_one]

/-- `reverseBand` sends the positive end of the strip to the negative end. -/
theorem reverseBand_endInBand_pos {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    (C : S.ProductCollar) (x : S.carrier) :
    C.reverseBand (C.endInBand .pos x) = C.endInBand .neg x := by
  apply Prod.ext
  · rfl
  · change C.depthParam (σ (C.depthParam.symm (C.endDepth .pos))) = C.endDepth .neg
    rw [← C.depthParam_one, Homeomorph.symm_apply_apply, unitInterval.symm_one, C.depthParam_zero]

/-- Reversed lift reading along `reverseBand` is symmetric: if `a` reads `b` through
`reverseBand`, then `b` reads `a` through `reverseBand`. -/
theorem reads_reverseBand_symm {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    (C : S.ProductCollar) {T : ThomModel} {p q : S.LiftedEndpoints T}
    {a : C.BandTangle p q} {b : C.BandTangle q p}
    (h : Cut.Seam.ProductCollar.Reads C.reverseBand a.lift b.lift) :
    Cut.Seam.ProductCollar.Reads C.reverseBand b.lift a.lift where
  surface_eq := by
    rw [← h.surface_eq, surfaceData_pullback_comp]
    have hcomp : (⇑C.reverseBand ∘ ⇑C.reverseBand) = id := funext (reverseBand_involutive C)
    rw [hcomp, surfaceData_pullback_id]
  collapse_eq z := by
    rw [← h.collapse_eq (C.reverseBand z), reverseBand_involutive]
  path_eq t z := by
    rw [← h.path_eq t (C.reverseBand z), reverseBand_involutive]

/-- The empty band is a product band. -/
theorem isProduct_emptyBand {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    (C : S.ProductCollar) (T : ThomModel) :
    (C.emptyBand T).IsProduct :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- Stacking the empty band with itself produces the empty band. -/
theorem stacks_emptyBand {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    (C : S.ProductCollar) (T : ThomModel) :
    C.Stacks (C.emptyBand T) (C.emptyBand T) (C.emptyBand T) :=
  ⟨⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩⟩

/-- The empty band is self-reversed under `reverseBand`. -/
theorem reads_reverseBand_emptyBand {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    (C : S.ProductCollar) (T : ThomModel) :
    Cut.Seam.ProductCollar.Reads C.reverseBand (C.emptyBand T).lift (C.emptyBand T).lift :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- Two cut tangles sharing the same product-collared reading have identical normal collapses
and full Thom paths at every point of `cut.Face`. -/
theorem reading_unique_collapse_and_path {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    (C : S.ProductCollar) {T : ThomModel} {t₁ t₂ : CutTangle cut T}
    {p : S.LiftedEndpoints T} {neg : S.PieceTangle .neg p} {pos : S.PieceTangle .pos p}
    (h₁ : C.Reading t₁ p neg pos) (h₂ : C.Reading t₂ p neg pos) :
    (∀ x, t₁.lift.collapse x = t₂.lift.collapse x) ∧
    (∀ s x, t₁.lift.path (s, x) = t₂.lift.path (s, x)) := by
  constructor
  · intro x
    rcases C.cover x with ⟨z, rfl⟩ | ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact (h₁.negative.collapse_eq z).trans (h₂.negative.collapse_eq z).symm
    · exact (h₁.identityBand.collapse_eq z).trans (h₂.identityBand.collapse_eq z).symm
    · exact (h₁.positive.collapse_eq z).trans (h₂.positive.collapse_eq z).symm
  · intro s x
    exact C.path_eq_of_restrictions t₁.lift t₂.lift
      (fun u z => (h₁.negative.path_eq u z).trans (h₂.negative.path_eq u z).symm)
      (fun u z => (h₁.identityBand.path_eq u z).trans (h₂.identityBand.path_eq u z).symm)
      (fun u z => (h₁.positive.path_eq u z).trans (h₂.positive.path_eq u z).symm) s x

/-- If a product-collared reading has empty endpoint profile `p.ends.points = ∅`, then the
tangle carrier is disjoint from the entire joining strip `range C.placeBand`. -/
theorem reading_disjoint_strip_of_empty_profile {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    (C : S.ProductCollar) {T : ThomModel} {t : CutTangle cut T}
    {p : S.LiftedEndpoints T} {neg : S.PieceTangle .neg p} {pos : S.PieceTangle .pos p}
    (h : C.Reading t p neg pos) (he : p.ends.points = ∅) :
    Disjoint t.surface.carrier (range C.placeBand) := by
  rw [disjoint_left]
  rintro x hx ⟨z, rfl⟩
  have hne := Cut.Seam.ProductCollar.Reading.nonempty_profile C h z hx
  rw [he] at hne
  exact Finset.not_nonempty_empty hne

/-! ### 1.4 Groupoid and pentagon homotopy laws for `BandTangle.transport` -/

/-- Stacking with a product band on the left leaves transport homotopic to the right band. -/
theorem transport_homotopic_left_unit {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    {C : S.ProductCollar} {T : ThomModel} {p q : S.LiftedEndpoints T}
    {e : C.BandTangle p p} {a ab : C.BandTangle p q}
    (he : e.IsProduct) (hstack : C.Stacks e a ab) :
    ab.transport.Homotopic a.transport := by
  rw [hstack.transport_eq, e.transport_of_product he]
  exact Path.Homotopic.refl_trans a.transport

/-- Stacking with a product band on the right leaves transport homotopic to the left band. -/
theorem transport_homotopic_right_unit {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    {C : S.ProductCollar} {T : ThomModel} {p q : S.LiftedEndpoints T}
    {a ab : C.BandTangle p q} {e : C.BandTangle q q}
    (he : e.IsProduct) (hstack : C.Stacks a e ab) :
    ab.transport.Homotopic a.transport := by
  rw [hstack.transport_eq, e.transport_of_product he]
  exact Path.Homotopic.trans_refl a.transport

/-- Left cancellation: a reversed band stacked before the original band contracts to the
constant path at the terminal endpoint lift (`CollarTransport` + `reads_reverseBand_symm`). -/
theorem transport_cancel_left {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    {C : S.ProductCollar} {T : ThomModel} {p q : S.LiftedEndpoints T}
    {a : C.BandTangle p q} {b : C.BandTangle q p} {ba : C.BandTangle q q}
    (hstack : C.Stacks b a ba)
    (hrev : Cut.Seam.ProductCollar.Reads C.reverseBand a.lift b.lift) :
    ba.transport.Homotopic (Path.refl q.lift.path.toContinuousMap) := by
  exact hstack.transport_cancel (reads_reverseBand_symm C hrev)

/-- Double reversal recovers the exact original transport path. -/
theorem transport_double_reversal {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    {C : S.ProductCollar} {T : ThomModel} {p q : S.LiftedEndpoints T}
    {a c : C.BandTangle p q} {b : C.BandTangle q p}
    (hab : Cut.Seam.ProductCollar.Reads C.reverseBand a.lift b.lift)
    (hbc : Cut.Seam.ProductCollar.Reads C.reverseBand b.lift c.lift) :
    c.transport = a.transport := by
  rw [b.transport_of_reversal c hbc, a.transport_of_reversal b hab, Path.symm_symm]

/-- Stacking preserves relative homotopy equivalence of transport paths. -/
theorem transport_stack_congr {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    {C : S.ProductCollar} {T : ThomModel} {p q r : S.LiftedEndpoints T}
    {a₁ a₂ : C.BandTangle p q} {b₁ b₂ : C.BandTangle q r}
    {ab₁ ab₂ : C.BandTangle p r}
    (h₁ : C.Stacks a₁ b₁ ab₁) (h₂ : C.Stacks a₂ b₂ ab₂)
    (ha : a₁.transport.Homotopic a₂.transport) (hb : b₁.transport.Homotopic b₂.transport) :
    ab₁.transport.Homotopic ab₂.transport := by
  rw [h₁.transport_eq, h₂.transport_eq]
  exact ha.hcomp hb

/-- Four-fold stacking reassociation coherence (leftmost `((a·b)·c)·d` to rightmost
`a·(b·(c·d))`) relative to both endpoint lifts. -/
theorem transport_quad_assoc {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    {C : S.ProductCollar} {T : ThomModel} {p q r s u : S.LiftedEndpoints T}
    {a : C.BandTangle p q} {b : C.BandTangle q r}
    {c : C.BandTangle r s} {d : C.BandTangle s u}
    {ab : C.BandTangle p r} {abc : C.BandTangle p s} {left : C.BandTangle p u}
    {cd : C.BandTangle r u} {bcd : C.BandTangle q u} {right : C.BandTangle p u}
    (hab : C.Stacks a b ab) (habc : C.Stacks ab c abc) (hleft : C.Stacks abc d left)
    (hcd : C.Stacks c d cd) (hbcd : C.Stacks b cd bcd) (hright : C.Stacks a bcd right) :
    left.transport.Homotopic right.transport := by
  rw [hleft.transport_eq, habc.transport_eq, hab.transport_eq,
    hright.transport_eq, hbcd.transport_eq, hcd.transport_eq]
  have h1 : ((a.transport.trans b.transport).trans c.transport).trans d.transport
      |>.Homotopic ((a.transport.trans b.transport).trans (c.transport.trans d.transport)) :=
    Path.Homotopic.trans_assoc (a.transport.trans b.transport) c.transport d.transport
  have h2 : ((a.transport.trans b.transport).trans (c.transport.trans d.transport))
      |>.Homotopic (a.transport.trans (b.transport.trans (c.transport.trans d.transport))) :=
    Path.Homotopic.trans_assoc a.transport b.transport (c.transport.trans d.transport)
  exact h1.trans h2

/-- Reparametrizing a band and reversing it yields a transport path homotopic to the reversed
transport of the original band. -/
theorem transport_reparam_reversal {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam}
    {C D : S.ProductCollar} {T : ThomModel} {p q : S.LiftedEndpoints T}
    (a : C.BandTangle p q) (b : D.BandTangle p q) (bRev : D.BandTangle q p)
    (f : C(I, I)) (h₀ : f 0 = 0) (h₁ : f 1 = 1)
    (hrep : Cut.Seam.ProductCollar.Reads (D.mapDepth C f) a.lift b.lift)
    (hrev : Cut.Seam.ProductCollar.Reads D.reverseBand b.lift bRev.lift) :
    bRev.transport.Homotopic a.transport.symm := by
  rw [b.transport_of_reversal bRev hrev]
  exact (a.transport_of_reparam b f h₀ h₁ hrep).symm₂

/-- Bundled collared cut, product-collar reading, and transport-cancellation package uniting
`CutGeometry`, `CollaredCut`, and `CollarTransport`. -/
structure CollaredCutTransportPackage {X : ClosedSmooth4} (cut : Cut X) (T : ThomModel) where
  /-- The separating seam in `cut.Face`. -/
  seam : cut.Seam
  /-- Product collar coordinates around `seam`. -/
  collar : seam.ProductCollar
  /-- Ambient cut tangle in `cut.Face`. -/
  tangle : CutTangle cut T
  /-- Prescribed lifted endpoints on `seam`. -/
  sourceEnds : seam.LiftedEndpoints T
  /-- Target lifted endpoints for a band across the collar. -/
  targetEnds : seam.LiftedEndpoints T
  /-- Negative-bank piece tangle. -/
  negPiece : seam.PieceTangle .neg sourceEnds
  /-- Positive-bank piece tangle. -/
  posPiece : seam.PieceTangle .pos sourceEnds
  /-- Product-collared reading of `tangle` on the two banks and identity band. -/
  reading : collar.Reading tangle sourceEnds negPiece posPiece
  /-- Forward band tangle across the collar. -/
  band : collar.BandTangle sourceEnds targetEnds
  /-- Reversed partner band across the collar. -/
  revBand : collar.BandTangle targetEnds sourceEnds
  /-- Reversal reading certificate. -/
  isReversal : Cut.Seam.ProductCollar.Reads collar.reverseBand band.lift revBand.lift
  /-- Stacked round-trip band tangle. -/
  roundTrip : collar.BandTangle sourceEnds sourceEnds
  /-- Stacking certificate for `band` followed by `revBand`. -/
  roundTripStacks : collar.Stacks band revBand roundTrip

namespace CollaredCutTransportPackage

/-- The canonical vacuum collared-cut transport package on any seam and collar. -/
def vacuum {X : ClosedSmooth4} {cut : Cut X} (S : cut.Seam) (C : S.ProductCollar)
    (T : ThomModel) : CollaredCutTransportPackage cut T where
  seam := S
  collar := C
  tangle := CutTangle.empty T
  sourceEnds := Cut.Seam.LiftedEndpoints.empty S T
  targetEnds := Cut.Seam.LiftedEndpoints.empty S T
  negPiece := Cut.Seam.PieceTangle.empty S .neg T
  posPiece := Cut.Seam.PieceTangle.empty S .pos T
  reading := C.empty_reading T
  band := C.emptyBand T
  revBand := C.emptyBand T
  isReversal := reads_reverseBand_emptyBand C T
  roundTrip := C.emptyBand T
  roundTripStacks := stacks_emptyBand C T

/-- Joint certificate of a `CollaredCutTransportPackage`: the round-trip transport contracts
to the constant path, the reversed band has inverse transport, and any strip intersection
forces nonempty endpoint profile. -/
theorem transport_and_profile_certificate {X : ClosedSmooth4} {cut : Cut X} {T : ThomModel}
    (P : CollaredCutTransportPackage cut T) :
    P.roundTrip.transport.Homotopic (Path.refl P.sourceEnds.lift.path.toContinuousMap) ∧
    P.revBand.transport = P.band.transport.symm ∧
    (∀ z, P.collar.placeBand z ∈ P.tangle.surface.carrier →
      P.sourceEnds.ends.points.Nonempty) :=
  ⟨P.roundTripStacks.transport_cancel P.isReversal,
    P.band.transport_of_reversal P.revBand P.isReversal,
    fun z hz => Cut.Seam.ProductCollar.Reading.nonempty_profile P.collar P.reading z hz⟩

end CollaredCutTransportPackage

end CutAndCollarTransport

/-! ## Section 2: Face apertures, nested substitution, and exterior cocone coherence -/

section FaceAperturesAndExteriorSubstitution

open scoped Simplicial

/-! ### 2.1 Radial shell geometry and contravariance of `CutTangle.retained` -/

/-- Every `InputPoint` lies in the closed unit ball of `E4`. -/
theorem inputPoint_mem_closedBall (z : CutTangle.InputPoint) :
    z.val ∈ closedBall (0 : E4) 1 := by
  simpa only [mem_closedBall, dist_zero_right] using
    (z.property.2.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))

/-- The cut height vanishes at every point parametrized by an `InputChart`. -/
theorem inputChart_point_height_zero {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
    (c : CutTangle.InputChart o cut) (z : CutTangle.InputPoint) :
    cut.f (c.point z).val = 0 :=
  (c.point z).property

/-- An `InputChart` is injective on `InputPoint`s, by orientation chart injectivity on the
closed unit ball. -/
theorem inputChart_point_injective {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
    (c : CutTangle.InputChart o cut) : Function.Injective c.point := by
  obtain ⟨U, -, hU, hinj, -⟩ := c.oriented
  intro z₁ z₂ h
  apply Subtype.ext
  exact hinj (hU (inputPoint_mem_closedBall z₁)) (hU (inputPoint_mem_closedBall z₂))
    (congrArg Subtype.val h)

/-- The scaled equatorial vector `((1 + s) / 3) • u` has vanishing zeroth coordinate and norm
`(1 + s) / 3`. -/
theorem aperture_shell_coord_and_norm (s : I) (u : CutTangle.Direction) :
    ((((1 + (s : ℝ)) / 3) • u.val) 0 = 0) ∧
    ‖((1 + (s : ℝ)) / 3) • u.val‖ = (1 + (s : ℝ)) / 3 := by
  have hs0 : 0 ≤ (1 + (s : ℝ)) / 3 := by linarith [s.property.1]
  refine ⟨?_, ?_⟩
  · simp [u.property.1]
  · rw [norm_smul, Real.norm_of_nonneg hs0, u.property.2, mul_one]

/-- Every shell point at parameter `s ≤ 1 / 2` lies in `a.closedInput`. -/
theorem aperture_shell_mem_closedInput {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {t : CutTangle cut T}
    (a : CutTangle.Aperture o t) (s : I) (hs : (s : ℝ) ≤ 1 / 2) (u : CutTangle.Direction) :
    (a.shell s u).val ∈ a.closedInput := by
  rw [a.shell_eq s u]
  refine ⟨((1 + (s : ℝ)) / 3) • u.val, ?_, rfl⟩
  obtain ⟨h0, hnorm⟩ := aperture_shell_coord_and_norm s u
  exact ⟨h0, by linarith⟩

/-- Every shell point at parameter `s < 1 / 2` lies in `a.openInput`. -/
theorem aperture_shell_mem_openInput {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {t : CutTangle cut T}
    (a : CutTangle.Aperture o t) (s : I) (hs : (s : ℝ) < 1 / 2) (u : CutTangle.Direction) :
    (a.shell s u).val ∈ a.openInput := by
  rw [a.shell_eq s u]
  refine ⟨((1 + (s : ℝ)) / 3) • u.val, ?_, rfl⟩
  obtain ⟨h0, hnorm⟩ := aperture_shell_coord_and_norm s u
  exact ⟨h0, by linarith⟩

/-- Every shell point at parameter `1 / 2 ≤ s` lies outside `a.openInput` (hence in the
retained exterior of `a`). -/
theorem aperture_shell_notMem_openInput {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {t : CutTangle cut T}
    (a : CutTangle.Aperture o t) (s : I) (hs : 1 / 2 ≤ (s : ℝ)) (u : CutTangle.Direction) :
    (a.shell s u).val ∉ a.openInput := by
  obtain ⟨U, -, hU, hinj, -⟩ := a.oriented
  rintro ⟨z, ⟨hz0, hznorm⟩, heq⟩
  rw [a.shell_eq s u] at heq
  obtain ⟨h0, hnorm⟩ := aperture_shell_coord_and_norm s u
  have hshell_ball : ((1 + (s : ℝ)) / 3) • u.val ∈ closedBall (0 : E4) 1 := by
    rw [mem_closedBall, dist_zero_right, hnorm]
    linarith [s.property.2]
  have hz_ball : z ∈ closedBall (0 : E4) 1 := by
    rw [mem_closedBall, dist_zero_right]
    linarith
  have hvec : z = ((1 + (s : ℝ)) / 3) • u.val := hinj (hU hz_ball) (hU hshell_ball) heq
  rw [hvec, hnorm] at hznorm
  linarith

/-- Strand membership in the product annulus of an aperture is independent of the radial
parameter `s₁, s₂ : I`. -/
theorem aperture_strands_radial_invariant {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {t : CutTangle cut T}
    (a : CutTangle.Aperture o t) (s₁ s₂ : I) (u : CutTangle.Direction) :
    a.shell s₁ u ∈ t.surface.carrier ↔ a.shell s₂ u ∈ t.surface.carrier :=
  (a.strands s₁ u).trans (a.strands s₂ u).symm

/-- Normal map, collapse, and Thom path are constant across all radial parameters `s₁, s₂ : I`
in an aperture's product annulus. -/
theorem aperture_lift_radial_invariant {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {t : CutTangle cut T}
    (a : CutTangle.Aperture o t) (s₁ s₂ : I) (u : CutTangle.Direction) :
    t.surface.f (a.shell s₁ u) = t.surface.f (a.shell s₂ u) ∧
    t.lift.collapse (a.shell s₁ u) = t.lift.collapse (a.shell s₂ u) ∧
    ∀ v, t.lift.path (v, a.shell s₁ u) = t.lift.path (v, a.shell s₂ u) :=
  ⟨(a.normal s₁ u).trans (a.normal s₂ u).symm,
    (a.collapse s₁ u).trans (a.collapse s₂ u).symm,
    fun v => (a.path s₁ u v).trans (a.path s₂ u v).symm⟩

/-- Every aperture has an even number of boundary strand ends. -/
theorem aperture_even_ends {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {t : CutTangle cut T} (a : CutTangle.Aperture o t) :
    2 ∣ Fintype.card (Fin (2 * a.pairs)) := by
  rw [Fintype.card_fin]
  exact dvd_mul_right 2 a.pairs

/-- The retained complement of the empty chart list is the entire cutting face. -/
theorem retained_nil {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} :
    CutTangle.retained ([] : List (CutTangle.InputChart o cut)) = univ := by
  ext p
  simp [CutTangle.retained]

/-- Adding a chart to a list intersects the retained complement with that chart's retained
complement. -/
theorem retained_cons {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
    (c : CutTangle.InputChart o cut) (cs : List (CutTangle.InputChart o cut)) :
    CutTangle.retained (c :: cs) = CutTangle.retained [c] ∩ CutTangle.retained cs := by
  ext p
  simp only [CutTangle.retained, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun c' hc' => h c' ?_, fun c' hc' => h c' (List.mem_cons_of_mem c hc')⟩
    rw [List.mem_singleton.mp hc']
    exact List.mem_cons_self
  · rintro ⟨h₁, h₂⟩ c' hc'
    rcases List.mem_cons.mp hc' with rfl | hmem
    · exact h₁ c' (List.mem_singleton_self _)
    · exact h₂ c' hmem

/-- Concatenating two chart lists intersects their retained complements. -/
theorem retained_append {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
    (cs₁ cs₂ : List (CutTangle.InputChart o cut)) :
    CutTangle.retained (cs₁ ++ cs₂) = CutTangle.retained cs₁ ∩ CutTangle.retained cs₂ := by
  ext p
  simp only [CutTangle.retained, mem_inter_iff, mem_ofPred_eq, List.mem_append]
  constructor
  · intro h
    exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨h₁, h₂⟩ c (hc | hc)
    · exact h₁ c hc
    · exact h₂ c hc

/-- `CutTangle.retained` is antitone with respect to chart membership. -/
theorem retained_antitone {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
    {cs₁ cs₂ : List (CutTangle.InputChart o cut)} (h : ∀ c ∈ cs₁, c ∈ cs₂) :
    CutTangle.retained cs₂ ⊆ CutTangle.retained cs₁ :=
  fun _ hp c hc => hp c (h c hc)

/-- A face point `p` lies in `retained [a.toInputChart]` iff `p.val ∉ a.openInput`. -/
theorem mem_retained_singleton_iff_notMem_openInput {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {t : CutTangle cut T}
    (a : CutTangle.Aperture o t) (p : cut.Face) :
    p ∈ CutTangle.retained [a.toInputChart] ↔ p.val ∉ a.openInput := by
  simp only [CutTangle.retained, CutTangle.Aperture.openInput, List.mem_singleton, mem_ofPred_eq,
    mem_image, not_exists, not_and]
  constructor
  · intro h z ⟨hz0, hzn⟩ heq
    exact h a.toInputChart rfl ⟨z, hz0, hzn.le⟩ hzn (Subtype.ext heq)
  · intro h c hc z hzn heq
    subst hc
    exact h z.val ⟨z.property.1, hzn⟩ (congrArg Subtype.val heq)

/-- Coarsening an aperture configuration enlarges the union of its open input balls. -/
theorem apertures_le_openInput_union_subset {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {t : CutTangle cut T}
    {a b : CutTangle.Apertures o t} (h : a ≤ b) :
    (⋃ i, (a.ball i).openInput) ⊆ ⋃ j, (b.ball j).openInput := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj | hj⟩ := h i
  · exact mem_iUnion.mpr ⟨j, hj ▸ hi⟩
  · exact mem_iUnion.mpr ⟨j, hj ((a.ball i).openInput_subset hi)⟩

/-- Contravariance of retained exteriors under nested aperture substitution: if `a ≤ b`,
then the retained complement of `b` is contained in the retained complement of `a`. -/
theorem apertures_le_retained_subset {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {t : CutTangle cut T}
    {a b : CutTangle.Apertures o t} (h : a ≤ b) :
    CutTangle.retained (List.ofFn fun j => (b.ball j).toInputChart) ⊆
      CutTangle.retained (List.ofFn fun i => (a.ball i).toInputChart) := by
  intro p hp c hc z hzn hEq
  rw [List.mem_ofFn] at hc
  obtain ⟨i, rfl⟩ := hc
  have hmem : p.val ∈ ⋃ k, (a.ball k).openInput := by
    refine mem_iUnion.mpr ⟨i, z.val, ⟨z.property.1, hzn⟩, ?_⟩
    exact congrArg Subtype.val hEq
  have hmem_b := apertures_le_openInput_union_subset h hmem
  obtain ⟨j, w, ⟨hw0, hwn⟩, hwEq⟩ := mem_iUnion.mp hmem_b
  exact hp (b.ball j).toInputChart (List.mem_ofFn.mpr ⟨j, rfl⟩)
    ⟨w, hw0, hwn.le⟩ hwn (Subtype.ext hwEq)

/-! ### 2.2 `ExteriorDiskDiagram`, `ExteriorCocone`, and `FaceExteriorSubstitution` coherence -/

/-- `diskTensorTerms` on the empty list returns the unit dg category. -/
theorem diskTensorTerms_nil {k : Type} [Field k] (D : Gl2DiskTheory k) (unit : DGCat k) :
    diskTensorTerms D unit [] = unit := rfl

/-- `diskTensorTerms` on a cons list tensors the head disk category on the left. -/
theorem diskTensorTerms_cons {k : Type} [Field k] (D : Gl2DiskTheory k) (unit : DGCat k)
    (m : ℕ) (ms : List ℕ) :
    diskTensorTerms D unit (m :: ms) = (D.disk m).tensor (diskTensorTerms D unit ms) := rfl

/-- Every edge of the aperture nerve maps to an equivalence in `C.substitutionNerve` under
`S.opened t ≫ S.cocone.read` (`FaceApertures` + `ExteriorSubstitution`). -/
theorem faceExteriorSubstitution_opened_edge_isEquiv {k : Type} [Field k]
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
    {C : DGCat k} {obj : CutTangle cut T → C.Obj}
    (S : FaceExteriorSubstitution o cut T C obj) (t : CutTangle cut T)
    {x y : (nerve (CutTangle.Apertures o t)) _⦋0⦌} (u : SSet.Edge x y) :
    (u.map (S.opened t ≫ S.cocone.read)).IsEquivalence := by
  have hcomp : u.map (S.opened t ≫ S.cocone.read) = (u.map (S.opened t)).map S.cocone.read := by
    rfl
  rw [hcomp]
  exact S.cocone.balance (u.map (S.opened t)) (S.opened_transport t u)

/-- The 1-simplex edge in `nerve (CutTangle.Apertures o t)` determined by a nested aperture
comparison `a ≤ b`. -/
def apertureEdge {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
    {t : CutTangle cut T} {a b : CutTangle.Apertures o t} (h : a ≤ b) :
    SSet.Edge (X := nerve (CutTangle.Apertures o t))
      (nerveEquiv.symm a) (nerveEquiv.symm b) :=
  SSet.Edge.ofTruncated
    { edge := ComposableArrows.mk₁ (homOfLE h)
      src_eq := by
        apply ComposableArrows.ext₀
        rfl
      tgt_eq := by
        apply ComposableArrows.ext₀
        rfl }

/-- In particular, the canonical filling comparison `CutTangle.Apertures.empty ≤ a` maps to
an equivalence in `C.substitutionNerve`. -/
theorem faceExteriorSubstitution_filling_isEquiv {k : Type} [Field k]
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
    {C : DGCat k} {obj : CutTangle cut T → C.Obj}
    (S : FaceExteriorSubstitution o cut T C obj) (t : CutTangle cut T)
    (a : CutTangle.Apertures o t) :
    ((apertureEdge (CutTangle.Apertures.empty_le a)).map
      (S.opened t ≫ S.cocone.read)).IsEquivalence :=
  faceExteriorSubstitution_opened_edge_isEquiv S t _

/-- At the exterior vertex associated to an aperture configuration `a`, the number of physical
input charts equals `a.n`. -/
theorem faceExteriorSubstitution_opened_chart_count {k : Type} [Field k]
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
    {C : DGCat k} {obj : CutTangle cut T → C.Obj}
    (S : FaceExteriorSubstitution o cut T C obj) (t : CutTangle cut T)
    (a : CutTangle.Apertures o t) :
    let e := (S.opened t ≫ pullback.fst _ _).app (Opposite.op ⦋0⦌) (nerveEquiv.symm a)
    (S.charts e).length = a.n := by
  dsimp only
  rw [S.chart_count]
  have hp := S.opened_profile t a
  change S.diagram.ends ((S.opened t ≫ pullback.fst _ _ ≫ S.diagram.weight).app _
    (nerveEquiv.symm a)) = List.ofFn (fun i => (a.ball i).pairs) at hp
  have heq : S.diagram.weight.app (Opposite.op ⦋0⦌)
      ((S.opened t ≫ pullback.fst _ _).app (Opposite.op ⦋0⦌) (nerveEquiv.symm a)) =
      (S.opened t ≫ pullback.fst _ _ ≫ S.diagram.weight).app (Opposite.op ⦋0⦌)
        (nerveEquiv.symm a) := by
    simp
  rw [heq, hp, List.length_ofFn]

/-- At the nullary aperture configuration `CutTangle.Apertures.empty`, the chart list is empty. -/
theorem faceExteriorSubstitution_opened_empty_charts {k : Type} [Field k]
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
    {C : DGCat k} {obj : CutTangle cut T → C.Obj}
    (S : FaceExteriorSubstitution o cut T C obj) (t : CutTangle cut T) :
    let e := (S.opened t ≫ pullback.fst _ _).app (Opposite.op ⦋0⦌)
      (nerveEquiv.symm (CutTangle.Apertures.empty (o := o) (t := t)))
    S.charts e = [] :=
  List.eq_nil_of_length_eq_zero (faceExteriorSubstitution_opened_chart_count S t
    (CutTangle.Apertures.empty (o := o) (t := t)))

/-- At any opened aperture vertex `e`, the retained lift reads the ambient cut tangle lift
on the retained complement (pointwise normal germ, collapse, and full Thom path). -/
theorem faceExteriorSubstitution_opened_lift_agrees {k : Type} [Field k]
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
    {C : DGCat k} {obj : CutTangle cut T → C.Obj}
    (S : FaceExteriorSubstitution o cut T C obj) (t : CutTangle cut T)
    (a : CutTangle.Apertures o t) :
    let e := (S.opened t ≫ pullback.fst _ _).app (Opposite.op ⦋0⦌) (nerveEquiv.symm a)
    ∀ p : CutTangle.retained (S.charts e),
      (S.sheet e).f p = t.surface.f p.val ∧
      (S.lift e).collapse p = t.lift.collapse p.val ∧
      ∀ v, (S.lift e).path (v, p) = t.lift.path (v, p.val) :=
  S.opened_lift t a

private theorem eqRec_dgFunctor_obj {k : Type} [Field k] {B : Type} {F : B → DGCat k}
    {C : DGCat k} {b₁ b₂ : B} (h : b₁ = b₂) (G : DGCat.DGFunctor (F b₁) C) (x : (F b₂).Obj) :
    (h ▸ G).obj x = G.obj (h.symm ▸ x) := by
  subst h
  rfl

/-- Evaluating `S.atLink t` on the scalar unit `S.diagram.scalar.obj ()` recovers `obj t`. -/
theorem faceExteriorSubstitution_atLink_scalar_obj {k : Type} [Field k]
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
    {C : DGCat k} {obj : CutTangle cut T → C.Obj}
    (S : FaceExteriorSubstitution o cut T C obj) (t : CutTangle cut T) :
    (S.atLink t).obj (S.diagram.scalar.obj ()) = obj t := by
  unfold FaceExteriorSubstitution.atLink
  rw [eqRec_dgFunctor_obj (F := S.diagram.term)]
  exact S.at_link t

/-- For every lifted link `t`, the image of `S.diagram.zeroTerm` under `S.atLink t` is a
contractible object of `C` (its identity is a boundary). -/
theorem faceExteriorSubstitution_zeroTerm_contractible {k : Type} [Field k]
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
    {C : DGCat k} {obj : CutTangle cut T → C.Obj}
    (S : FaceExteriorSubstitution o cut T C obj) (t : CutTangle cut T) :
    let X₀ := (S.atLink t).obj S.diagram.zeroTerm
    ∃ u : (C.Hom X₀ X₀).V, (C.Hom X₀ X₀).d u = C.id X₀ := by
  obtain ⟨v, hv⟩ := S.diagram.zero_exact
  refine ⟨((S.atLink t).map S.diagram.zeroTerm S.diagram.zeroTerm).f v, ?_⟩
  exact (((S.atLink t).map _ _).comm_apply v).symm.trans
    ((congrArg ((S.atLink t).map _ _).f hv).trans ((S.atLink t).map_id _))

/-- Generalization of `FaceExteriorSubstitution.not_scalar`: no dg category in which every
object has a non-boundary identity can carry a `FaceExteriorSubstitution`. -/
theorem faceExteriorSubstitution_isEmpty_of_no_contractible {k : Type} [Field k]
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X} {T : ThomModel}
    {C : DGCat k} (hno : ∀ a : C.Obj, ∀ u : (C.Hom a a).V, (C.Hom a a).d u ≠ C.id a)
    (obj : CutTangle cut T → C.Obj) :
    IsEmpty (FaceExteriorSubstitution o cut T C obj) :=
  ⟨fun S =>
    let ⟨u, hu⟩ := faceExteriorSubstitution_zeroTerm_contractible S (CutTangle.empty T)
    hno _ u hu⟩

/-- Bundled face-aperture and exterior-substitution package uniting `FaceApertures`,
`ExteriorSubstitution`, and `CutGeometry`. -/
structure FaceApertureSubstitutionPackage {k : Type} [Field k] {X : ClosedSmooth4}
    (o : X.Orientation) (cut : Cut X) (T : ThomModel) (C : DGCat k)
    (obj : CutTangle cut T → C.Obj) where
  /-- The exterior substitution cocone on the cutting face. -/
  substitution : FaceExteriorSubstitution o cut T C obj
  /-- A distinguished lifted cut tangle. -/
  tangle : CutTangle cut T
  /-- A fine aperture configuration on `tangle`. -/
  fine : CutTangle.Apertures o tangle
  /-- A coarse aperture configuration on `tangle`. -/
  coarse : CutTangle.Apertures o tangle
  /-- Nested aperture refinement from `fine` to `coarse`. -/
  refineLE : fine ≤ coarse

namespace FaceApertureSubstitutionPackage

/-- Joint certificate: the refinement `fine ≤ coarse` contracts retained exteriors, maps to an
equivalence in `C.substitutionNerve`, preserves chart counts, and keeps `zeroTerm` contractible. -/
theorem aperture_and_cocone_certificate {k : Type} [Field k] {X : ClosedSmooth4}
    {o : X.Orientation} {cut : Cut X} {T : ThomModel} {C : DGCat k}
    {obj : CutTangle cut T → C.Obj}
    (P : FaceApertureSubstitutionPackage o cut T C obj) :
    CutTangle.retained (List.ofFn fun j => (P.coarse.ball j).toInputChart) ⊆
      CutTangle.retained (List.ofFn fun i => (P.fine.ball i).toInputChart) ∧
    ((apertureEdge P.refineLE).map
      (P.substitution.opened P.tangle ≫ P.substitution.cocone.read)).IsEquivalence ∧
    (P.substitution.atLink P.tangle).obj (P.substitution.diagram.scalar.obj ()) = obj P.tangle ∧
    (∃ u : (C.Hom ((P.substitution.atLink P.tangle).obj P.substitution.diagram.zeroTerm)
        ((P.substitution.atLink P.tangle).obj P.substitution.diagram.zeroTerm)).V,
      (C.Hom _ _).d u = C.id _) :=
  ⟨apertures_le_retained_subset P.refineLE,
    faceExteriorSubstitution_opened_edge_isEquiv P.substitution P.tangle _,
    faceExteriorSubstitution_atLink_scalar_obj P.substitution P.tangle,
    faceExteriorSubstitution_zeroTerm_contractible P.substitution P.tangle⟩

end FaceApertureSubstitutionPackage

end FaceAperturesAndExteriorSubstitution

/-! ## Section 3: Sweep geometry, red reconnection, and supported lower-width factorizations -/

section SweepAndSupportedReconnection

variable {M : Type} [TopologicalSpace M] {T : ThomModel} {G : SweepGeometry M T}

/-! ### 3.1 Collar slice, slab, and `bandInterior` disjointness -/

/-- Every interior slice `s ∈ (-1, 1)` sits inside the collar target. -/
theorem slice_subset_collar_target (t : Fin G.numCuts) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    G.slice t s ⊆ (G.collar t).target := by
  rintro _ ⟨⟨x, u⟩, ⟨_, rfl : u = s⟩, rfl⟩
  apply (G.collar t).map_source
  rw [G.collar_source]
  exact ⟨mem_univ _, hs⟩

/-- Every interior slab `[a, b] ⊆ (-1, 1)` sits inside the collar target. -/
theorem slab_subset_collar_target (t : Fin G.numCuts) {a b : ℝ}
    (ha : -1 < a) (hb : b < 1) :
    G.slab t a b ⊆ (G.collar t).target := by
  rintro _ ⟨⟨x, u⟩, ⟨_, hu⟩, rfl⟩
  apply (G.collar t).map_source
  rw [G.collar_source]
  exact ⟨mem_univ _, lt_of_lt_of_le ha hu.1, lt_of_le_of_lt hu.2 hb⟩

/-- The open band interior lies inside the closed `[-1/2, 1/2]` slab. -/
theorem bandInterior_subset_slab (t : Fin G.numCuts) :
    G.bandInterior t ⊆ G.slab t (-(1 / 2)) (1 / 2) :=
  image_mono (prod_mono_right Ioo_subset_Icc_self)

/-- The open band interior lies inside the collar target. -/
theorem bandInterior_subset_collar_target (t : Fin G.numCuts) :
    G.bandInterior t ⊆ (G.collar t).target :=
  (bandInterior_subset_slab t).trans (slab_subset_collar_target t (by norm_num) (by norm_num))

/-- Any interior level `s ∈ (-1/2, 1/2)` has its slice inside `G.bandInterior t`. -/
theorem slice_subset_bandInterior (t : Fin G.numCuts) {s : ℝ}
    (hs : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    G.slice t s ⊆ G.bandInterior t :=
  image_mono (prod_mono_right (singleton_subset_iff.mpr hs))

/-- Two distinct interior slices of the same collar are disjoint. -/
theorem slice_disjoint_of_height_ne (t : Fin G.numCuts) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Ioo (-1 : ℝ) 1) (hs₂ : s₂ ∈ Ioo (-1 : ℝ) 1) (hne : s₁ ≠ s₂) :
    Disjoint (G.slice t s₁) (G.slice t s₂) := by
  rw [disjoint_left]
  rintro _ ⟨⟨x, u⟩, ⟨_, rfl : u = s₁⟩, rfl⟩ ⟨⟨y, v⟩, ⟨_, rfl : v = s₂⟩, heq⟩
  have h := (G.collar t).injOn
    (by rw [G.collar_source]; exact ⟨mem_univ _, hs₂⟩)
    (by rw [G.collar_source]; exact ⟨mem_univ _, hs₁⟩) heq
  exact hne (congrArg Prod.snd h).symm

/-- Slices of two distinct cuts are always disjoint for interior heights. -/
theorem slice_disjoint_of_cut_ne {t₁ t₂ : Fin G.numCuts} (hne : t₁ ≠ t₂)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo (-1 : ℝ) 1) (hs₂ : s₂ ∈ Ioo (-1 : ℝ) 1) :
    Disjoint (G.slice t₁ s₁) (G.slice t₂ s₂) :=
  (G.collar_disjoint hne).mono (slice_subset_collar_target t₁ hs₁)
    (slice_subset_collar_target t₂ hs₂)

/-- Band interiors of distinct cuts are disjoint. -/
theorem bandInterior_disjoint_of_cut_ne {t₁ t₂ : Fin G.numCuts} (hne : t₁ ≠ t₂) :
    Disjoint (G.bandInterior t₁) (G.bandInterior t₂) :=
  (G.collar_disjoint hne).mono (bandInterior_subset_collar_target t₁)
    (bandInterior_subset_collar_target t₂)

/-- Any interior slice outside `(-1/2, 1/2)` is disjoint from `G.bandInterior t`. -/
theorem slice_disjoint_bandInterior_of_notMem (t : Fin G.numCuts) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hout : s ∉ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    Disjoint (G.slice t s) (G.bandInterior t) := by
  rw [disjoint_left]
  rintro _ ⟨⟨x, u⟩, ⟨_, rfl : u = s⟩, rfl⟩ ⟨⟨y, v⟩, ⟨_, hv⟩, heq⟩
  have h := (G.collar t).injOn
    (by rw [G.collar_source]; exact ⟨mem_univ _, by constructor <;> linarith [hv.1, hv.2]⟩)
    (by rw [G.collar_source]; exact ⟨mem_univ _, hs⟩) heq
  have heq_snd : v = u := congrArg Prod.snd h
  exact hout (heq_snd ▸ hv)

/-- Both outer faces `s = ± 1/2` are disjoint from `G.bandInterior t`. -/
theorem outer_slices_disjoint_bandInterior (t : Fin G.numCuts) :
    Disjoint (G.slice t (-(1 / 2))) (G.bandInterior t) ∧
    Disjoint (G.slice t (1 / 2)) (G.bandInterior t) :=
  ⟨slice_disjoint_bandInterior_of_notMem t (by norm_num) (by simp),
    slice_disjoint_bandInterior_of_notMem t (by norm_num) (by simp)⟩

/-! ### 3.2 Equivalence calculus of `AgreeOutside`, `SameFace`, and `IdentityBand` -/

/-- `AgreeOutside` is reflexive. -/
theorem agreeOutside_refl (p : G.LiftedPresentation) (A : Set M) :
    p.AgreeOutside p A :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- `AgreeOutside` is symmetric. -/
theorem agreeOutside_symm {q p : G.LiftedPresentation} {A : Set M}
    (h : q.AgreeOutside p A) : p.AgreeOutside q A where
  wire i x hx := (h.wire i x hx).symm
  frame _ hx := (h.frame hx).symm
  collapse _ hx := (h.collapse hx).symm
  path x hx u := (h.path x hx u).symm
  colorCollapse i _ hx := (h.colorCollapse i hx).symm
  colorPath i x hx u := (h.colorPath i x hx u).symm

/-- `AgreeOutside` is transitive. -/
theorem agreeOutside_trans {r q p : G.LiftedPresentation} {A : Set M}
    (h₁ : r.AgreeOutside q A) (h₂ : q.AgreeOutside p A) : r.AgreeOutside p A where
  wire i x hx := (h₁.wire i x hx).trans (h₂.wire i x hx)
  frame _ hx := (h₁.frame hx).trans (h₂.frame hx)
  collapse _ hx := (h₁.collapse hx).trans (h₂.collapse hx)
  path x hx u := (h₁.path x hx u).trans (h₂.path x hx u)
  colorCollapse i _ hx := (h₁.colorCollapse i hx).trans (h₂.colorCollapse i hx)
  colorPath i x hx u := (h₁.colorPath i x hx u).trans (h₂.colorPath i x hx u)

/-- Enlarging the modification region preserves `AgreeOutside`. -/
theorem agreeOutside_mono {q p : G.LiftedPresentation} {A B : Set M}
    (h : q.AgreeOutside p A) (hAB : A ⊆ B) : q.AgreeOutside p B where
  wire i x hx := h.wire i x (fun hm => hx (hAB hm))
  frame _ hx := h.frame (fun hm => hx (hAB hm))
  collapse _ hx := h.collapse (fun hm => hx (hAB hm))
  path x hx u := h.path x (fun hm => hx (hAB hm)) u
  colorCollapse i _ hx := h.colorCollapse i (fun hm => hx (hAB hm))
  colorPath i x hx u := h.colorPath i x (fun hm => hx (hAB hm)) u

/-- Two presentations agreeing outside `A` have identical feet on every slice disjoint from `A`. -/
theorem agreeOutside_feet_eq {q p : G.LiftedPresentation} {A : Set M}
    (h : q.AgreeOutside p A) {t : Fin G.numCuts} {s : ℝ}
    (hd : Disjoint (G.slice t s) A) (i : Fin G.numColors) :
    q.feet t s i = p.feet t s i := by
  ext x
  exact h.wire i (G.collar t (x, s))
    (disjoint_left.mp hd ⟨(x, s), ⟨mem_univ _, rfl⟩, rfl⟩)

/-- Two presentations agreeing outside `A` have identical slice configurations on every slice
disjoint from `A`. -/
theorem agreeOutside_configuration_eq {q p : G.LiftedPresentation} {A S : Set M}
    (h : q.AgreeOutside p A) (hd : Disjoint S A) :
    q.configuration S = p.configuration S := by
  funext i
  ext x
  by_cases hx : x ∈ S
  · simp only [SweepGeometry.LiftedPresentation.configuration, mem_inter_iff, hx, and_true]
    exact h.wire i x (disjoint_left.mp hd hx)
  · simp [SweepGeometry.LiftedPresentation.configuration, hx]

/-- Two presentations agreeing outside `A` have identical widths on every slice disjoint from
`A`. -/
theorem agreeOutside_widthAt_eq {q p : G.LiftedPresentation} {A : Set M}
    (h : q.AgreeOutside p A) {t : Fin G.numCuts} {s : ℝ}
    (hd : Disjoint (G.slice t s) A) (i : Fin G.numColors) :
    q.widthAt t s i = p.widthAt t s i := by
  unfold SweepGeometry.LiftedPresentation.widthAt
  rw [agreeOutside_configuration_eq h hd]

/-- Two presentations agreeing outside `A` have identical `sliceFrame` on every slice disjoint
from `A`. -/
theorem agreeOutside_sliceFrame_eq {q p : G.LiftedPresentation} {A : Set M}
    (h : q.AgreeOutside p A) {t : Fin G.numCuts} {s : ℝ}
    (hd : Disjoint (G.slice t s) A) :
    q.sliceFrame t s = p.sliceFrame t s := by
  funext x
  exact congrArg G.normalCoordinates
    (h.frame (disjoint_left.mp hd ⟨(x, s), ⟨mem_univ _, rfl⟩, rfl⟩))

/-- Agreement outside `A` preserves transversality on every slice disjoint from `A`. -/
theorem agreeOutside_transverse_iff {q p : G.LiftedPresentation} {A : Set M}
    (h : q.AgreeOutside p A) {t : Fin G.numCuts} {s : ℝ}
    (hd : Disjoint (G.slice t s) A) :
    q.Transverse t s ↔ p.Transverse t s := by
  unfold SweepGeometry.LiftedPresentation.Transverse
  rw [agreeOutside_configuration_eq h hd, agreeOutside_sliceFrame_eq h hd]
  refine forall_congr' fun i => ?_
  rw [agreeOutside_feet_eq h hd i]

/-- Agreement outside `A` preserves `footDet` and `Balanced` on every slice disjoint from `A`. -/
theorem agreeOutside_footDet_and_balanced {q p : G.LiftedPresentation} {A : Set M}
    (h : q.AgreeOutside p A) {t : Fin G.numCuts} {s : ℝ}
    (hd : Disjoint (G.slice t s) A) :
    q.footDet t s = p.footDet t s ∧ (q.Balanced t s ↔ p.Balanced t s) := by
  have hf : q.sliceFrame t s = p.sliceFrame t s := agreeOutside_sliceFrame_eq h hd
  have hdet : q.footDet t s = p.footDet t s := by
    funext x
    unfold SweepGeometry.LiftedPresentation.footDet
    rw [hf]
  refine ⟨hdet, ?_⟩
  unfold SweepGeometry.LiftedPresentation.Balanced
  refine forall_congr' fun i => ?_
  rw [agreeOutside_feet_eq h hd i, hdet]

/-- `SameFace` is reflexive. -/
theorem sameFace_refl (p : G.LiftedPresentation) (t : Fin G.numCuts) (s : ℝ) :
    p.SameFace p t s :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => EventuallyEq.rfl⟩

/-- `SameFace` forces identical foot sets in every color. -/
theorem sameFace_feet_eq {p q : G.LiftedPresentation} {t : Fin G.numCuts} {s : ℝ}
    (h : p.SameFace q t s) (i : Fin G.numColors) :
    p.feet t s i = q.feet t s i := by
  ext x
  have hcfg := congrFun h.1 i
  have hmem : G.collar t (x, s) ∈ G.slice t s := ⟨(x, s), ⟨mem_univ _, rfl⟩, rfl⟩
  have hiff : G.collar t (x, s) ∈ p.configuration (G.slice t s) i ↔
      G.collar t (x, s) ∈ q.configuration (G.slice t s) i := by
    rw [hcfg]
  simp only [SweepGeometry.LiftedPresentation.configuration, mem_inter_iff, hmem, and_true] at hiff
  exact hiff

/-- `SameFace` is symmetric. -/
theorem sameFace_symm {p q : G.LiftedPresentation} {t : Fin G.numCuts} {s : ℝ}
    (h : p.SameFace q t s) :
    q.SameFace p t s :=
  ⟨h.1.symm, fun x => (h.2.1 x).symm, fun x u => (h.2.2.1 x u).symm,
    fun i x => (h.2.2.2.1 i x).symm, fun i x u => (h.2.2.2.2.1 i x u).symm,
    fun i x hx => (h.2.2.2.2.2 i x ((sameFace_feet_eq h i).symm ▸ hx)).symm⟩

/-- `SameFace` is transitive. -/
theorem sameFace_trans {p q r : G.LiftedPresentation} {t : Fin G.numCuts} {s : ℝ}
    (h₁ : p.SameFace q t s) (h₂ : q.SameFace r t s) :
    p.SameFace r t s :=
  ⟨h₁.1.trans h₂.1, fun x => (h₁.2.1 x).trans (h₂.2.1 x),
    fun x u => (h₁.2.2.1 x u).trans (h₂.2.2.1 x u),
    fun i x => (h₁.2.2.2.1 i x).trans (h₂.2.2.2.1 i x),
    fun i x u => (h₁.2.2.2.2.1 i x u).trans (h₂.2.2.2.2.1 i x u),
    fun i x hx => (h₁.2.2.2.2.2 i x hx).trans
      (h₂.2.2.2.2.2 i x ((sameFace_feet_eq h₁ i) ▸ hx))⟩

/-- `SameFace` implies identical widths at that slice. -/
theorem sameFace_widthAt_eq {p q : G.LiftedPresentation} {t : Fin G.numCuts} {s : ℝ}
    (h : p.SameFace q t s) (i : Fin G.numColors) :
    p.widthAt t s i = q.widthAt t s i := by
  unfold SweepGeometry.LiftedPresentation.widthAt
  rw [h.1]

/-- On an `IdentityBand`, every height `s ∈ [-1/2, 1/2]` has the exact same foot set as `0`. -/
theorem identityBand_feet_eq {p : G.LiftedPresentation} {t : Fin G.numCuts}
    (hb : p.IdentityBand t) {s : ℝ} (hs : s ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (i : Fin G.numColors) :
    p.feet t s i = p.feet t 0 i := by
  ext x
  exact (hb i).1 x s hs

/-- On an `IdentityBand`, every height `s ∈ [-1/2, 1/2]` has the exact same width as `0`. -/
theorem identityBand_widthAt_eq {p : G.LiftedPresentation} {t : Fin G.numCuts}
    (hb : p.IdentityBand t) {s : ℝ} (hs : s ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (i : Fin G.numColors) :
    p.widthAt t s i = p.widthAt t 0 i := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h0' : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have e₁ := p.feetEquivConfiguration t hs' i
  have e₂ := p.feetEquivConfiguration t h0' i
  have hfeet : p.feet t s i = p.feet t 0 i := identityBand_feet_eq hb hs i
  unfold SweepGeometry.LiftedPresentation.widthAt
  rw [← Nat.card_congr e₁, ← Nat.card_congr e₂, hfeet]

/-- On an `IdentityBand`, `p.sliceFrame t s` agrees with `p.sliceFrame t 0` in a neighborhood
of every foot `x ∈ p.feet t 0 i`, for every `s ∈ [-1/2, 1/2]`. -/
theorem identityBand_sliceFrame_eventuallyEq {p : G.LiftedPresentation} {t : Fin G.numCuts}
    (hb : p.IdentityBand t) {s : ℝ} (hs : s ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (i : Fin G.numColors) {x : Circle × Circle} (hx : x ∈ p.feet t 0 i) :
    p.sliceFrame t s =ᶠ[𝓝 x] p.sliceFrame t 0 := by
  obtain ⟨U, hUopen, hUsub, hEqOn⟩ := (hb i).2
  have hmem : (x, s) ∈ U := hUsub ⟨hx, hs⟩
  have hpre : (fun y : Circle × Circle => (y, s)) ⁻¹' U ∈ 𝓝 x :=
    (hUopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hmem
  exact eventually_of_mem hpre fun y hy => hEqOn ⟨hy, ⟨mem_univ y, hs⟩⟩

/-- On an `IdentityBand`, transversality at height `0` propagates to every height
`s ∈ [-1/2, 1/2]`. -/
theorem identityBand_transverse_of_zero {p : G.LiftedPresentation} {t : Fin G.numCuts}
    (hb : p.IdentityBand t) (ht : p.Transverse t 0)
    {s : ℝ} (hs : s ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    p.Transverse t s := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h0' : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  intro i
  have hfeet : p.feet t s i = p.feet t 0 i := identityBand_feet_eq hb hs i
  constructor
  · have : Finite (p.configuration (G.slice t 0) i) := (ht i).1
    have : Finite (p.feet t 0 i) := Finite.of_equiv _ (p.feetEquivConfiguration t h0' i).symm
    have : Finite (p.feet t s i) := hfeet ▸ inferInstance
    exact Finite.of_equiv _ (p.feetEquivConfiguration t hs' i)
  · intro x hx
    have hx0 : x ∈ p.feet t 0 i := hfeet ▸ hx
    have hev := identityBand_sliceFrame_eventuallyEq hb hs i hx0
    have ⟨hc, hsurj⟩ := (ht i).2 x hx0
    refine ⟨hc.congr_of_eventuallyEq hev, ?_⟩
    rw [hev.mfderiv_eq]
    exact hsurj

/-- On an `IdentityBand`, every interior height `s ∈ (-1/2, 1/2)` is a `FactorizationAt`
once height `0` is transverse. -/
theorem identityBand_factorizationAt {p : G.LiftedPresentation} {t : Fin G.numCuts}
    (hb : p.IdentityBand t) (ht : p.Transverse t 0)
    {s : ℝ} (hs : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    p.FactorizationAt t s :=
  ⟨hs, identityBand_transverse_of_zero hb ht (Ioo_subset_Icc_self hs)⟩

/-! ### 3.3 Protected red reconnection strips and supported lower-width factorizations -/

/-- Extracting an explicit uniform open rectangle `(-δ, 1 + δ) × (-δ, δ)` from any
red-reconnection strip `exists_strip` avoiding a finite spectator set (`RedReconnection`). -/
theorem exists_red_strip_rect {a b : Circle × Circle} (hab : a ≠ b)
    {bad : Set (Circle × Circle)} (hbad : bad.Finite) (ha : a ∉ bad) (hb : b ∉ bad) :
    ∃ (f : SweepGeometry.RedReconnection.Plane → Circle × Circle) (δ : ℝ),
      0 < δ ∧ IsOpenEmbedding f ∧
      IsLocalDiffeomorph 𝓘(ℝ, SweepGeometry.RedReconnection.Plane)
        ((𝓡 1).prod (𝓡 1)) ∞ f ∧
      f (0, 0) = a ∧ f (1, 0) = b ∧
      MapsTo f (Ioo (-δ) (1 + δ) ×ˢ Ioo (-δ) δ) badᶜ := by
  obtain ⟨f, U, V, hopen, hdiff, hf0, hf1, hUopen, hUsub, hVopen, hV0, hmap⟩ :=
    SweepGeometry.RedReconnection.exists_strip hab hbad ha hb
  obtain ⟨ε₂, hε₂, hballV⟩ := Metric.isOpen_iff.mp hVopen 0 hV0
  have hIcc_compl : Disjoint (Icc (0 : ℝ) 1) Uᶜ := disjoint_compl_right_iff_subset.mpr hUsub
  -- Choose a positive padding `ε₁` around `[0, 1]` inside `U` using openness at `0` and `1`
  -- plus the fact that `Icc 0 1 ⊆ U` is already given: for any `x ∈ (-ε₁, 1 + ε₁)`, either
  -- `x ∈ [0, 1] ⊆ U`, or `|x - 0| < ε₁`, or `|x - 1| < ε₁`.
  obtain ⟨ε₀, hε₀, hball0⟩ := Metric.isOpen_iff.mp hUopen 0 (hUsub ⟨le_rfl, zero_le_one⟩)
  obtain ⟨ε₁, hε₁, hball1⟩ := Metric.isOpen_iff.mp hUopen 1 (hUsub ⟨zero_le_one, le_rfl⟩)
  let δ := min ε₀ (min ε₁ ε₂)
  have hδ : 0 < δ := lt_min hε₀ (lt_min hε₁ hε₂)
  refine ⟨f, δ, hδ, hopen, hdiff, hf0, hf1, ?_⟩
  rintro ⟨x, y⟩ ⟨⟨hxlo, hxhi⟩, ⟨hylo, hyhi⟩⟩
  apply hmap
  refine ⟨?_, ?_⟩
  · by_cases hx0 : x < 0
    · apply hball0
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hx0]
      linarith [min_le_left ε₀ (min ε₁ ε₂)]
    · by_cases hx1 : 1 < x
      · apply hball1
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx1)]
        linarith [(min_le_right ε₀ (min ε₁ ε₂)).trans (min_le_left ε₁ ε₂)]
      · exact hUsub ⟨not_lt.mp hx0, not_lt.mp hx1⟩
  · apply hballV
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hδ₂ : δ ≤ ε₂ := (min_le_right ε₀ (min ε₁ ε₂)).trans (min_le_right ε₁ ε₂)
    exact ⟨by linarith, by linarith⟩

/-- At any balanced transverse interior slice with positive color width, there exist distinct
opposite-sign feet `a` (positive determinant) and `b` (negative determinant) in that color. -/
theorem exists_opposite_feet_of_balanced {p : G.LiftedPresentation}
    {t : Fin G.numCuts} {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (ht : p.Transverse t s) (hb : p.Balanced t s)
    {i : Fin G.numColors} (hw : 0 < p.widthAt t s i) :
    ∃ a b : Circle × Circle,
      a ∈ p.feet t s i ∧ b ∈ p.feet t s i ∧
      0 < p.footDet t s a ∧ p.footDet t s b < 0 ∧ a ≠ b := by
  have hsum := p.widthAt_eq_signedCounts t hs i ht
  have hbal := hb i
  have hpos_card : 0 < Nat.card {x : p.feet t s i // 0 < p.footDet t s x} := by omega
  have hneg_card : 0 < Nat.card {x : p.feet t s i // p.footDet t s x < 0} := by omega
  obtain ⟨⟨a, ha⟩⟩ := (Nat.card_pos_iff.mp hpos_card).1
  obtain ⟨⟨b, hb'⟩⟩ := (Nat.card_pos_iff.mp hneg_card).1
  refine ⟨a.val, b.val, a.property, b.property, ha, hb', ?_⟩
  intro hEq
  rw [hEq] at ha
  linarith

/-- Flagship cross-leaf reconnection theorem (`SweepGeometry` + `RedReconnection` +
`SupportedReconnection`): at any balanced transverse interior slice with positive width in
color `i`, there exist distinct opposite-sign feet `a, b ∈ p.feet t s i` and a smooth open
red-reconnection strip joining `a` to `b` that avoids all other primary feet and any finite
spectator red set. -/
theorem exists_opposite_feet_red_strip {p : G.LiftedPresentation}
    {t : Fin G.numCuts} {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (ht : p.Transverse t s) (hb : p.Balanced t s)
    {i : Fin G.numColors} (hw : 0 < p.widthAt t s i)
    {red : Set (Circle × Circle)} (hred : red.Finite) :
    ∃ (a b : Circle × Circle) (f : SweepGeometry.RedReconnection.Plane → Circle × Circle)
      (U V : Set ℝ),
      a ∈ p.feet t s i ∧ b ∈ p.feet t s i ∧
      0 < p.footDet t s a ∧ p.footDet t s b < 0 ∧ a ≠ b ∧
      IsOpenEmbedding f ∧
      IsLocalDiffeomorph 𝓘(ℝ, SweepGeometry.RedReconnection.Plane)
        ((𝓡 1).prod (𝓡 1)) ∞ f ∧
      f (0, 0) = a ∧ f (1, 0) = b ∧
      IsOpen U ∧ Icc 0 1 ⊆ U ∧ IsOpen V ∧ 0 ∈ V ∧
      MapsTo f (U ×ˢ V) ((red ∪ ⋃ j, p.feet t s j) \ {a, b})ᶜ := by
  obtain ⟨a, b, ha, hb', hdetA, hdetB, hab⟩ := exists_opposite_feet_of_balanced hs ht hb hw
  obtain ⟨f, U, V, hopen, hdiff, hf0, hf1, hU, hIcc, hV, h0V, hmap⟩ :=
    p.exists_red_strip hs ht hab hred
  exact ⟨a, b, f, U, V, ha, hb', hdetA, hdetB, hab,
    hopen, hdiff, hf0, hf1, hU, hIcc, hV, h0V, hmap⟩

/-- A `LowerFactorization` strictly decreases the total width across all colors at its middle
level `s`, while never increasing the total width at any disjoint cut `t' ≠ t`. -/
theorem lowerFactorization_totalWidth_lt {p q : G.AdaptedPresentation}
    {t : Fin G.numCuts} {i : Fin G.numColors} (h : p.LowerFactorization q t i) :
    ∃ s, q.toLiftedPresentation.FactorizationAt t s ∧
      (∑ j : Fin G.numColors, q.toLiftedPresentation.widthAt t s j) <
        (∑ j : Fin G.numColors, p.width t j) ∧
      ∀ t' : Fin G.numCuts, t' ≠ t →
        (∑ j : Fin G.numColors, q.width t' j) ≤ (∑ j : Fin G.numColors, p.width t' j) := by
  obtain ⟨_, _, s, hfac, hi, hj, hother⟩ := h
  refine ⟨s, hfac, ?_, ?_⟩
  · apply Finset.sum_lt_sum
    · intro j _
      by_cases hji : j = i
      · subst hji; exact hi.le
      · exact hj j hji
    · exact ⟨i, Finset.mem_univ i, hi⟩
  · intro t' ht'
    exact Finset.sum_le_sum fun j _ => hother t' j ht'

/-- Transitive chaining of supported band replacements: if `q₁` agrees outside `bandInterior t`
with `p` and `q₂` agrees outside `bandInterior t` with `q₁`, then any lower-width middle
level of `q₂` directly yields `p.LowerFactorization q₂ t i`. -/
theorem lowerFactorization_of_supported_chain {p q₁ q₂ : G.AdaptedPresentation}
    (t : Fin G.numCuts) (i : Fin G.numColors) {s : ℝ}
    (h₁ : q₁.toLiftedPresentation.AgreeOutside p.toLiftedPresentation (G.bandInterior t))
    (h₂ : q₂.toLiftedPresentation.AgreeOutside q₁.toLiftedPresentation (G.bandInterior t))
    (hm : q₂.toLiftedPresentation.FactorizationAt t s)
    (hi : q₂.toLiftedPresentation.widthAt t s i < p.width t i)
    (hj : ∀ j, j ≠ i → q₂.toLiftedPresentation.widthAt t s j ≤ p.width t j) :
    p.LowerFactorization q₂ t i :=
  p.lowerFactorization_of_supported q₂ t i (agreeOutside_trans h₂ h₁) hm hi hj

/-- Bundled supported reconnection and lower-width factorization package uniting
`SweepGeometry`, `RedReconnection`, and `SupportedReconnection`. -/
structure SupportedReconnectionPackage {M : Type} [TopologicalSpace M] {T : ThomModel}
    (G : SweepGeometry M T) where
  /-- Original adapted presentation. -/
  source : G.AdaptedPresentation
  /-- Supported replacement adapted presentation. -/
  replacement : G.AdaptedPresentation
  /-- Designated cut index. -/
  cutIdx : Fin G.numCuts
  /-- Primary color whose width drops. -/
  colorIdx : Fin G.numColors
  /-- Middle transverse factorization level inside `(-1/2, 1/2)`. -/
  midLevel : ℝ
  /-- Exterior agreement outside `G.bandInterior cutIdx`. -/
  agreeOut : replacement.toLiftedPresentation.AgreeOutside
    source.toLiftedPresentation (G.bandInterior cutIdx)
  /-- Middle factorization regularity. -/
  midFac : replacement.toLiftedPresentation.FactorizationAt cutIdx midLevel
  /-- Strict width drop in `colorIdx`. -/
  widthDrop : replacement.toLiftedPresentation.widthAt cutIdx midLevel colorIdx <
    source.width cutIdx colorIdx
  /-- Non-increase in all spectator colors. -/
  spectatorBound : ∀ j, j ≠ colorIdx →
    replacement.toLiftedPresentation.widthAt cutIdx midLevel j ≤ source.width cutIdx j

namespace SupportedReconnectionPackage

/-- Every `SupportedReconnectionPackage` certifies `LowerFactorization`, outer face agreement,
disjoint-cut width equality, and identical middle-level restriction of the Thom lift. -/
theorem reconnection_certificate (P : SupportedReconnectionPackage G) :
    P.source.LowerFactorization P.replacement P.cutIdx P.colorIdx ∧
    P.replacement.toLiftedPresentation.SameFace P.source.toLiftedPresentation P.cutIdx (-(1 / 2)) ∧
    P.replacement.toLiftedPresentation.SameFace P.source.toLiftedPresentation P.cutIdx (1 / 2) ∧
    (∀ t' j, t' ≠ P.cutIdx → P.replacement.width t' j = P.source.width t' j) ∧
    (∀ x : G.slice P.cutIdx P.midLevel,
      let below : G.slab P.cutIdx (-(1 / 2)) P.midLevel :=
        ⟨x, G.slice_subset_slab P.cutIdx ⟨P.midFac.interior.1.le, le_rfl⟩ x.property⟩
      let above : G.slab P.cutIdx P.midLevel (1 / 2) :=
        ⟨x, G.slice_subset_slab P.cutIdx ⟨le_rfl, P.midFac.interior.2.le⟩ x.property⟩
      (P.replacement.toLiftedPresentation.liftOn _).collapse below =
        (P.replacement.toLiftedPresentation.liftOn _).collapse above ∧
      ∀ u, (P.replacement.toLiftedPresentation.liftOn _).path (u, below) =
        (P.replacement.toLiftedPresentation.liftOn _).path (u, above)) := by
  have hlf := P.source.lowerFactorization_of_supported P.replacement P.cutIdx P.colorIdx
    P.agreeOut P.midFac P.widthDrop P.spectatorBound
  refine ⟨hlf, hlf.1, hlf.2.1, ?_, fun x =>
    SweepGeometry.LiftedPresentation.FactorizationAt.sameMiddleLift
      P.replacement.toLiftedPresentation P.midFac x⟩
  intro t' j hne
  have hdisj : Disjoint (G.slice t' 0) (G.bandInterior P.cutIdx) :=
    (G.collar_disjoint hne).mono (slice_subset_collar_target t' (by norm_num))
      (bandInterior_subset_collar_target P.cutIdx)
  exact agreeOutside_widthAt_eq P.agreeOut hdisj j

end SupportedReconnectionPackage

end SweepAndSupportedReconnection

/-! ## Section 4: Thom homological degree, foot orientation, sweep width, and segment readings -/

section ThomWidthAndSegmentReadings

/-! ### 4.1 Thom collapse `H₂`-vanishing and automatic color-lift balance -/

/-- Pulling back a `FramedLift` along any continuous map kills integral second homology. -/
theorem framedLift_pullback_collapse_H₂ {T : ThomModel} {W Y : Type}
    [TopologicalSpace W] [TopologicalSpace Y] {S : SurfaceData W}
    (L : FramedLift T S) (f : C(Y, W)) :
    singularHomologyMap ℤ 2 (L.collapse.comp f) = 0 :=
  (L.pullback f).collapse_H₂

/-- The sphere-charted slice collapse of any lifted sweep presentation induces the zero map
on `H₂(T²; ℤ)` (`SweepGeometry` + `ThomWidth`). -/
theorem sliceCollapse_H₂_zero {W N : Type} [TopologicalSpace W] [TopologicalSpace N]
    {T : ThomModel} {G : SweepGeometry W T} (p : G.LiftedPresentation)
    (e : OnePoint E2 ≃ₜ N) (t : Fin G.numCuts) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    singularHomologyMap ℤ 2 (SweepGeometry.sliceCollapse p e t hs) = 0 := by
  ext x
  have hcomp := singularHomologyMap_comp e.toContinuousMap
    (p.lift.collapse.comp (G.sliceMap t hs)) x
  have hzero := LinearMap.congr_fun (framedLift_pullback_collapse_H₂ p.lift (G.sliceMap t hs)) x
  exact hcomp.trans ((congrArg (singularHomologyMap ℤ 2 e.toContinuousMap) hzero).trans
    (map_zero _))

/-- Every adapted lifted presentation is automatically balanced at height `0` on every cut,
via its per-color integral Thom lifts (`ThomWidth` + `ThomFootOrientation`). -/
theorem adaptedPresentation_balanced_zero {W : Type} [TopologicalSpace W] {T : ThomModel}
    {G : SweepGeometry W T} (q : G.AdaptedPresentation) (t : Fin G.numCuts) :
    q.toLiftedPresentation.Balanced t 0 :=
  q.toLiftedPresentation.balanced t (by norm_num) (q.transverse t)

/-- At any adapted cut, positive width forces width at least `2` (since width is even). -/
theorem adaptedPresentation_two_le_width_of_pos {W : Type} [TopologicalSpace W] {T : ThomModel}
    {G : SweepGeometry W T} (q : G.AdaptedPresentation)
    (t : Fin G.numCuts) (i : Fin G.numColors) (hw : 0 < q.width t i) :
    2 ≤ q.width t i := by
  obtain ⟨m, hm⟩ := q.two_dvd_width t i
  omega

/-- At any adapted cut, each orientation accounts for exact half of the geometric width,
with no external balance hypothesis (`SweepGeometry` + `ThomFootOrientation`). -/
theorem adaptedPresentation_width_eq_twice_signedCounts {W : Type} [TopologicalSpace W]
    {T : ThomModel} {G : SweepGeometry W T} (q : G.AdaptedPresentation)
    (t : Fin G.numCuts) (i : Fin G.numColors) :
    let L := q.toLiftedPresentation
    q.width t i = 2 * Nat.card {x : L.feet t 0 i // 0 < L.footDet t 0 x} ∧
    q.width t i = 2 * Nat.card {x : L.feet t 0 i // L.footDet t 0 x < 0} :=
  q.width_eq_twice_signedCounts t i (adaptedPresentation_balanced_zero q t)

/-- At any adapted cut with positive color width, `colorLift` automatically guarantees
distinct opposite-sign feet `a` (positive determinant) and `b` (negative determinant). -/
theorem adaptedPresentation_exists_opposite_feet {W : Type} [TopologicalSpace W] {T : ThomModel}
    {G : SweepGeometry W T} (q : G.AdaptedPresentation)
    (t : Fin G.numCuts) (i : Fin G.numColors) (hw : 0 < q.width t i) :
    ∃ a b : Circle × Circle,
      a ∈ q.toLiftedPresentation.feet t 0 i ∧
      b ∈ q.toLiftedPresentation.feet t 0 i ∧
      0 < q.toLiftedPresentation.footDet t 0 a ∧
      q.toLiftedPresentation.footDet t 0 b < 0 ∧
      a ≠ b :=
  exists_opposite_feet_of_balanced (by norm_num) (q.transverse t)
    (adaptedPresentation_balanced_zero q t) hw

/-- Cross-leaf reconnection from integral Thom lifts (`ThomWidth` + `ThomFootOrientation` +
`SweepGeometry` + `RedReconnection` + `SupportedReconnection`): every adapted presentation
with positive width at `(t, i)` admits opposite-sign feet `a ≠ b` and a protected smooth open
red-reconnection strip avoiding all other primary feet and any finite red set. -/
theorem adaptedPresentation_exists_opposite_red_strip {W : Type} [TopologicalSpace W]
    {T : ThomModel} {G : SweepGeometry W T} (q : G.AdaptedPresentation)
    (t : Fin G.numCuts) (i : Fin G.numColors) (hw : 0 < q.width t i)
    {red : Set (Circle × Circle)} (hred : red.Finite) :
    ∃ (a b : Circle × Circle) (f : SweepGeometry.RedReconnection.Plane → Circle × Circle)
      (U V : Set ℝ),
      a ∈ q.toLiftedPresentation.feet t 0 i ∧ b ∈ q.toLiftedPresentation.feet t 0 i ∧
      0 < q.toLiftedPresentation.footDet t 0 a ∧
      q.toLiftedPresentation.footDet t 0 b < 0 ∧ a ≠ b ∧
      IsOpenEmbedding f ∧
      IsLocalDiffeomorph 𝓘(ℝ, SweepGeometry.RedReconnection.Plane)
        ((𝓡 1).prod (𝓡 1)) ∞ f ∧
      f (0, 0) = a ∧ f (1, 0) = b ∧
      IsOpen U ∧ Icc 0 1 ⊆ U ∧ IsOpen V ∧ 0 ∈ V ∧
      MapsTo f (U ×ˢ V) ((red ∪ ⋃ j, q.toLiftedPresentation.feet t 0 j) \ {a, b})ᶜ :=
  exists_opposite_feet_red_strip (by norm_num) (q.transverse t)
    (adaptedPresentation_balanced_zero q t) hw hred

/-- On an `IdentityBand`, every height `s ∈ [-1/2, 1/2]` of an adapted presentation is
automatically transverse, balanced, and has even width equal to `q.width t i`. -/
theorem identityBand_adapted_balanced_and_even {W : Type} [TopologicalSpace W] {T : ThomModel}
    {G : SweepGeometry W T} (q : G.AdaptedPresentation) (t : Fin G.numCuts)
    (hb : q.toLiftedPresentation.IdentityBand t) {s : ℝ}
    (hs : s ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    q.toLiftedPresentation.Transverse t s ∧
    q.toLiftedPresentation.Balanced t s ∧
    ∀ i, q.toLiftedPresentation.widthAt t s i = q.width t i ∧
      2 ∣ q.toLiftedPresentation.widthAt t s i := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht : q.toLiftedPresentation.Transverse t s :=
    identityBand_transverse_of_zero hb (q.transverse t) hs
  refine ⟨ht, q.toLiftedPresentation.balanced t hs' ht, fun i => ?_⟩
  have hweq : q.toLiftedPresentation.widthAt t s i = q.width t i :=
    identityBand_widthAt_eq hb hs i
  exact ⟨hweq, hweq ▸ q.two_dvd_width t i⟩

/-- In a collared reading `C.Reading t p neg pos`, both piece tangles have zero sum of local
indices on `p.ends.points`, and their boundary collapses agree pointwise (`CutGeometry` +
`CollaredCut` + `ThomWidth`). -/
theorem collaredReading_boundary_localIndex_zero {X : ClosedSmooth4} {cut : Cut X}
    {S : cut.Seam} {T : ThomModel} {p : S.LiftedEndpoints T}
    (neg : S.PieceTangle .neg p) (pos : S.PieceTangle .pos p)
    {N E F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [T2Space S.carrier] [CompactSpace S.carrier]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S.carrier]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    (o : TauCeti.HomologicalOrientation S.carrier E 2)
    (o' : TauCeti.HomologicalOrientation N F 2)
    (hE : Module.finrank ℝ E = 2) (hF : Module.finrank ℝ F = 2) (e : OnePoint E2 ≃ₜ N) :
    (∑ x ∈ p.ends.points, o.localIndex o'
      (e.toContinuousMap.comp (neg.lift.collapse.comp (S.boundaryInclusion .neg))) x = 0) ∧
    (∑ x ∈ p.ends.points, o.localIndex o'
      (e.toContinuousMap.comp (pos.lift.collapse.comp (S.boundaryInclusion .pos))) x = 0) ∧
    (∀ x : S.carrier,
      neg.lift.collapse (S.boundaryInclusion .neg x) =
        pos.lift.collapse (S.boundaryInclusion .pos x)) :=
  ⟨neg.sum_boundary_localIndex o o' hE hF e,
    pos.sum_boundary_localIndex o o' hE hF e,
    fun x => (neg.collapse_eq x).trans (pos.collapse_eq x).symm⟩

/-! ### 4.2 Regularized `Segment` algebra, recutting, and `SweepWidthClause` discharge -/

section SegmentAlgebra

variable {k : Type} [Field k]

/-- The zero regularized segment at any specified lower Laurent bound `l`. -/
def segmentZero (A : GComplex k) (l : ℤ) : SignedSweepReading.Segment A where
  lower := l
  term _ := 0
  homogeneous _ := Submodule.zero_mem _

/-- The identity regularized segment on `C.Hom a a`, supported at Laurent order `0`. -/
def segmentId (C : DGCat k) (a : C.Obj) : SignedSweepReading.Segment (C.Hom a a) where
  lower := 0
  term j := if j = 0 then ⟨C.id a, C.id_closed a⟩ else 0
  homogeneous j := by
    cases j with
    | zero => simpa using C.id_deg a
    | succ j => simp

/-- Left composition with `segmentId` leaves every term unchanged. -/
theorem segment_compose_id_left {C : DGCat k} {a b : C.Obj}
    (f : SignedSweepReading.Segment (C.Hom a b)) (n : ℕ) :
    (((segmentId C b).compose f).term n).val = (f.term n).val := by
  simp only [SignedSweepReading.Segment.compose, Submodule.coe_sum]
  rw [Finset.sum_eq_single (0, n)]
  · simp [segmentId, DGCat.id_compL]
  · intro u hu hne
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
    have hu1 : u.1 ≠ 0 := by
      intro h0
      apply hne
      exact Prod.ext h0 (by omega)
    simp [segmentId, hu1]
  · intro hnot
    exfalso
    exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n))

/-- Right composition with `segmentId` leaves every term unchanged. -/
theorem segment_compose_id_right {C : DGCat k} {a b : C.Obj}
    (f : SignedSweepReading.Segment (C.Hom a b)) (n : ℕ) :
    ((f.compose (segmentId C a)).term n).val = (f.term n).val := by
  simp only [SignedSweepReading.Segment.compose, Submodule.coe_sum]
  rw [Finset.sum_eq_single (n, 0)]
  · simp [segmentId, DGCat.compL_id]
  · intro u hu hne
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
    have hu2 : u.2 ≠ 0 := by
      intro h0
      apply hne
      exact Prod.ext (by omega) h0
    simp [segmentId, hu2]
  · intro hnot
    exfalso
    exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n))

/-- Left composition with `segmentZero` vanishes at every order. -/
theorem segment_compose_zero_left {C : DGCat k} {a b c : C.Obj} (l : ℤ)
    (f : SignedSweepReading.Segment (C.Hom a b)) (n : ℕ) :
    (((segmentZero (C.Hom b c) l).compose f).term n).val = 0 := by
  simp [SignedSweepReading.Segment.compose, segmentZero]

/-- Right composition with `segmentZero` vanishes at every order. -/
theorem segment_compose_zero_right {C : DGCat k} {a b c : C.Obj} (l : ℤ)
    (g : SignedSweepReading.Segment (C.Hom b c)) (n : ℕ) :
    ((g.compose (segmentZero (C.Hom a b) l)).term n).val = 0 := by
  simp [SignedSweepReading.Segment.compose, segmentZero]

/-- Associativity of regularized segment composition at every Laurent index `n : ℕ`
(Cauchy convolution associativity with `DGCat.compL_assoc`). -/
theorem segment_compose_assoc_term {C : DGCat k} {a b c e : C.Obj}
    (h : SignedSweepReading.Segment (C.Hom c e))
    (g : SignedSweepReading.Segment (C.Hom b c))
    (f : SignedSweepReading.Segment (C.Hom a b)) (n : ℕ) :
    (((h.compose g).compose f).term n).val =
      ((h.compose (g.compose f)).term n).val := by
  simp only [SignedSweepReading.Segment.compose, Submodule.coe_sum, map_sum, LinearMap.sum_apply,
    Finset.Nat.antidiagonal_eq_map, Finset.sum_map, Function.Embedding.coeFn_mk]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨p, q⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · rintro ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    have hq : q₁ = q₂ := congrArg Sigma.fst heq
    subst hq
    have hd : p₁ - q₁ = p₂ - q₁ := by
      simpa using heq
    have hp : p₁ = p₂ := by omega
    subst hp
    rfl
  · rintro ⟨q, r⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    refine ⟨⟨q + r, q⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · have hsub : q + r - q = r := by omega
      simp [hsub]
  · rintro ⟨p, q⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    have hsub : n - p = n - q - (p - q) := by omega
    rw [hsub]
    exact C.compL_assoc a b c e _ _ _

/-- The lowest possible Laurent order of a composite segment is the sum of the lower bounds. -/
theorem segment_compose_lower {C : DGCat k} {a b c : C.Obj}
    (g : SignedSweepReading.Segment (C.Hom b c))
    (f : SignedSweepReading.Segment (C.Hom a b)) :
    (g.compose f).lower = g.lower + f.lower := rfl

/-- When the sum of lower bounds is at least `-(m : ℤ)`, every coefficient of order `< -m`
vanishes on both cut banks (`SweepSegmentReading` + `SweepWidth`). -/
theorem reading_pole_bound_of_le {C : DGCat k} (P : Strict.Bimodule C C) {a b : C.Obj}
    (f : SignedSweepReading.Segment (C.Hom b a)) (x : SignedSweepReading.Segment (P.obj a b))
    {E : GComplex k} (place : GComplex.Hom (Strict.Trace.complex P) E) (first : Bool)
    {m : ℤ} (hm : m ≤ f.lower + x.lower) {n : ℤ} (hn : n < m) :
    (SignedSweepReading.reading P f x place first).coeff n = 0 :=
  SignedSweepReading.coeff_below P f x place first (lt_of_lt_of_le hn hm)

/-- At the exact sum of lower bounds `f.lower + x.lower`, the evaluated coefficient comes
solely from `closeTerm P f x first 0 0`. -/
theorem reading_coeff_at_lower {C : DGCat k} (P : Strict.Bimodule C C) {a b : C.Obj}
    (f : SignedSweepReading.Segment (C.Hom b a)) (x : SignedSweepReading.Segment (P.obj a b))
    {E : GComplex k} (place : GComplex.Hom (Strict.Trace.complex P) E) (first : Bool) :
    (SignedSweepReading.reading P f x place first).coeff (f.lower + x.lower) =
      (SignedSweepReading.reading P f x place first).evaluate
        (SignedSweepReading.closeTerm P f x first 0 0) := by
  change (SignedSweepReading.reading P f x place first).evaluate
    (SignedSweepReading.closeSegments P f x first (f.lower + x.lower)) = _
  rw [SignedSweepReading.closeSegments_first]

/-- If `0 ≤ f.lower + x.lower`, the regularized reading is regular at all negative orders. -/
theorem reading_regular_of_nonneg {C : DGCat k} (P : Strict.Bimodule C C) {a b : C.Obj}
    (f : SignedSweepReading.Segment (C.Hom b a)) (x : SignedSweepReading.Segment (P.obj a b))
    {E : GComplex k} (place : GComplex.Hom (Strict.Trace.complex P) E) (first : Bool)
    (h0 : 0 ≤ f.lower + x.lower) {n : ℤ} (hn : n < 0) :
    (SignedSweepReading.reading P f x place first).coeff n = 0 :=
  reading_pole_bound_of_le P f x place first h0 hn

/-- Below the sum of lower bounds, `recutChain` vanishes identically. -/
theorem recutChain_eq_zero_below {C : DGCat k} (P : Strict.Bimodule C C) {a b : C.Obj}
    (f : SignedSweepReading.Segment (C.Hom b a)) (x : SignedSweepReading.Segment (P.obj a b))
    {n : ℤ} (hn : n < f.lower + x.lower) :
    SignedSweepReading.recutChain P f x n = 0 := by
  unfold SignedSweepReading.recutChain
  exact ite_eq_right (not_le.mpr hn)

/-- At `n = f.lower + x.lower`, `recutChain` is the single length-one insertion of the two
leading regularized coefficients. -/
theorem recutChain_at_lower {C : DGCat k} (P : Strict.Bimodule C C) {a b : C.Obj}
    (f : SignedSweepReading.Segment (C.Hom b a)) (x : SignedSweepReading.Segment (P.obj a b)) :
    SignedSweepReading.recutChain P f x (f.lower + x.lower) =
      Strict.Trace.insertOne P a b (f.term 0).val (x.term 0).val := by
  simp [SignedSweepReading.recutChain]

/-- Verdier invertibility of `leadingArrow` is invariant under recutting the two regularized
segments between the `true` and `false` banks (`SweepWidth` + `SweepSegmentReading`). -/
theorem leadingArrow_trW_change_cut_iff {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {F : FaceTheory k o cut T}
    (page : SweepPerfectPage (F := F)) (G : SweepFaceGeometry F)
    (p : G.geometry.AdaptedPresentation) (t : Fin G.geometry.numCuts)
    (i : Fin G.geometry.numColors) {C : DGCat k} (P : Strict.Bimodule C C) {a b : C.Obj}
    (f : SignedSweepReading.Segment (C.Hom b a)) (x : SignedSweepReading.Segment (P.obj a b))
    (place : GComplex.Hom (Strict.Trace.complex P) (G.endComplex p)) :
    (Strict.LowerWidth.thick (page.generators G p t i)).trW
        (page.leadingArrow G p t i (SignedSweepReading.reading P f x place true)) ↔
      (Strict.LowerWidth.thick (page.generators G p t i)).trW
        (page.leadingArrow G p t i (SignedSweepReading.reading P f x place false)) := by
  rw [page.leadingArrow_change_cut G p t i P f x place]

/-- Any supported band replacement with lower middle width enters the generator predicate
`page.generators G p t i` and hence its thick closure (`SupportedReconnection` + `SweepWidth`). -/
theorem generators_and_thick_of_supported {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {F : FaceTheory k o cut T}
    (page : SweepPerfectPage (F := F)) (G : SweepFaceGeometry F)
    {p q : G.geometry.AdaptedPresentation} {t : Fin G.geometry.numCuts}
    {i : Fin G.geometry.numColors} {s : ℝ}
    (he : q.toLiftedPresentation.AgreeOutside p.toLiftedPresentation (G.geometry.bandInterior t))
    (hm : q.toLiftedPresentation.FactorizationAt t s)
    (hi : q.toLiftedPresentation.widthAt t s i < p.width t i)
    (hj : ∀ j, j ≠ i → q.toLiftedPresentation.widthAt t s j ≤ p.width t j) :
    page.generators G p t i (page.obj (F.obj (G.link q))) ∧
    Strict.LowerWidth.thick (page.generators G p t i) (page.obj (F.obj (G.link q))) := by
  have hgen : page.generators G p t i (page.obj (F.obj (G.link q))) :=
    ⟨q, p.lowerFactorization_of_supported q t i he hm hi hj, rfl⟩
  exact ⟨hgen, Strict.LowerWidth.le_thick (page.generators G p t i) _ hgen⟩

/-- Any `SweepWidthClause` automatically guarantees regularity and torus specialization at
`G.vacuum` for every cut `t` and every color `i` (`SweepWidth`). -/
theorem sweepWidthClause_vacuum_regular_and_specialize {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {F : FaceTheory k o cut T}
    {G : SweepFaceGeometry F} {page : SweepPerfectPage (F := F)}
    {read : ∀ (p : G.geometry.AdaptedPresentation) (_ : Fin G.geometry.numCuts)
      (_ : Fin G.geometry.numColors), SignedSweepReading (G.endComplex p)}
    {torus : ∀ p t i, (Strict.Trace.complex (read p t i).exterior).cocycles}
    (W : SweepWidthClause G page read torus)
    (t : Fin G.geometry.numCuts) (i : Fin G.geometry.numColors) :
    (∀ n < 0, (read G.vacuum t i).coeff n = 0) ∧
    (read G.vacuum t i).coeff 0 = (read G.vacuum t i).evaluate (torus G.vacuum t i) :=
  ⟨W.regular G.vacuum t i (fun j => G.vacuum_width t j),
    W.specialize G.vacuum t i (fun j => G.vacuum_width t j)⟩

/-- Automatic discharge of `SweepWidthClause.pole_bound` and `SweepWidthClause.leading` on an
`IdentityBand` purely from the presentation's `colorLift` (removing the external `Balanced`
hypothesis via `ThomFootOrientation`). -/
theorem sweepWidthClause_pole_and_leading_of_colorLift {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {F : FaceTheory k o cut T}
    {G : SweepFaceGeometry F} {page : SweepPerfectPage (F := F)}
    {read : ∀ (p : G.geometry.AdaptedPresentation) (_ : Fin G.geometry.numCuts)
      (_ : Fin G.geometry.numColors), SignedSweepReading (G.endComplex p)}
    {torus : ∀ p t i, (Strict.Trace.complex (read p t i).exterior).cocycles}
    (W : SweepWidthClause G page read torus)
    (p : G.geometry.AdaptedPresentation) (t : Fin G.geometry.numCuts)
    (i : Fin G.geometry.numColors) (hband : p.toLiftedPresentation.IdentityBand t) :
    (∀ n < -(p.width t i : ℤ), (read p t i).coeff n = 0) ∧
    (0 < p.width t i →
      (Strict.LowerWidth.thick (page.generators G p t i)).trW
        (page.leadingArrow G p t i (read p t i))) := by
  have hbal := adaptedPresentation_balanced_zero p t
  exact ⟨W.pole_bound p t i hband hbal, fun hw => W.leading p t i hband hbal hw⟩

/-- Full `SweepTheory` discharge on an `IdentityBand` at positive width: evenness, collar and
word-class pole bounds, and Verdier invertibility of the leading arrow. -/
theorem sweepTheory_identityBand_discharge {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {F : FaceTheory k o cut T}
    {G : SweepFaceGeometry F} (S : SweepTheory k F G)
    (p : G.geometry.AdaptedPresentation) (t : Fin G.geometry.numCuts)
    (i : Fin G.geometry.numColors) (hband : p.toLiftedPresentation.IdentityBand t)
    (hw : 0 < p.width t i) :
    2 ∣ p.width t i ∧
    2 ≤ p.width t i ∧
    (∀ n < -(p.width t i : ℤ), (S.collarReading p t i).coeff n = 0) ∧
    (∀ n < -(p.width t i : ℤ), (S.reading (G.cutWord t) p i).coeff n = 0) ∧
    (Strict.LowerWidth.thick (S.perfectPage.generators G p t i)).trW
      (S.perfectPage.leadingArrow G p t i (S.collarReading p t i)) := by
  obtain ⟨hpole, hlead⟩ := sweepWidthClause_pole_and_leading_of_colorLift S.atCuts p t i hband
  refine ⟨p.two_dvd_width t i, adaptedPresentation_two_le_width_of_pos p t i hw,
    hpole, fun n hn => (S.collarReading_class p t i n).symm.trans (hpole n hn), hlead hw⟩

/-- On the bare meridional matching disk, closing two `foamSegment`s vanishes at every nonzero
Laurent order on both cut banks, agrees across cut-change at every order, and equals the
meridional pair contraction at order `0`. -/
theorem matching_foamSegment_summary {R : Type} [CommRing R] [Invertible (2 : R)] [Algebra k R]
    (col : Gl2.Pigments R) (hT : Transcendental k col.teeVal) {m : ℕ}
    (r : Matching m) {a b : Matching m}
    (p : Gl2.Annular.MeridionalBank.bank (k := k) col r b 0 ⟶
      Gl2.Annular.MeridionalBank.bank col r a 0)
    (q : Gl2.Annular.MeridionalBank.bank (k := k) col r a 0 ⟶
      Gl2.Annular.MeridionalBank.bank col r b 0)
    {E : GComplex k}
    (place : GComplex.Hom
      (Strict.Trace.complex
        (Strict.Bimodule.diagonal (Gl2.Annular.matchingDisk hT r)))
      E) :
    let Δ := Strict.Bimodule.diagonal (Gl2.Annular.matchingDisk hT r)
    let fp := SignedSweepReading.foamSegment col hT r p
    let fq := SignedSweepReading.foamSegment col hT r q
    (∀ first (n : ℤ), n ≠ 0 → SignedSweepReading.closeSegments Δ fp fq first n = 0) ∧
    (∀ n : ℤ,
      (SignedSweepReading.reading Δ fp fq place true).coeff n =
        (SignedSweepReading.reading Δ fp fq place false).coeff n) ∧
    (SignedSweepReading.closeSegments Δ fp fq true 0).val =
      Strict.Trace.insertZero Δ a
        (((Strict.Bimodule.rightUnitHom Δ).app a a).f
          (Gl2.Annular.MeridionalBank.pair col hT r q p)) :=
  ⟨fun first _ hn => SignedSweepReading.matching_close_eq_zero col hT r _ _ first hn,
    fun n => SignedSweepReading.coeff_change_cut _ _ _ place n,
    SignedSweepReading.foamSegment_stack col hT r p q⟩

end SegmentAlgebra

/-- Bundled Thom-orientation and sweep-width package uniting `ThomWidth`,
`ThomFootOrientation`, `SweepWidth`, and `SweepSegmentReading`. -/
structure ThomSweepWidthPackage {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {F : FaceTheory k o cut T}
    (G : SweepFaceGeometry F) where
  /-- The sweep theory on `(F, G)`. -/
  sweep : SweepTheory k F G
  /-- Adapted presentation at which the width test is performed. -/
  presentation : G.geometry.AdaptedPresentation
  /-- Designated cut index. -/
  cutIdx : Fin G.geometry.numCuts
  /-- Primary color index. -/
  colorIdx : Fin G.geometry.numColors
  /-- Product identity-band condition at `cutIdx`. -/
  identityBand : presentation.toLiftedPresentation.IdentityBand cutIdx
  /-- Positivity of width at `(cutIdx, colorIdx)`. -/
  widthPos : 0 < presentation.width cutIdx colorIdx

namespace ThomSweepWidthPackage

/-- Joint discharge certificate of a `ThomSweepWidthPackage`: evenness, balance across the
entire band, opposite-sign feet + protected red reconnection strip, pole bounds, vacuum
regularity/specialization, and Verdier invertibility of the leading arrow. -/
theorem width_and_reconnection_certificate {k : Type} [Field k] {X : ClosedSmooth4}
    {o : X.Orientation} {cut : Cut X} {T : ThomModel} {F : FaceTheory k o cut T}
    {G : SweepFaceGeometry F} (P : ThomSweepWidthPackage G)
    {red : Set (Circle × Circle)} (hred : red.Finite) :
    2 ∣ P.presentation.width P.cutIdx P.colorIdx ∧
    P.presentation.toLiftedPresentation.Balanced P.cutIdx 0 ∧
    (∀ n < -(P.presentation.width P.cutIdx P.colorIdx : ℤ),
      (P.sweep.collarReading P.presentation P.cutIdx P.colorIdx).coeff n = 0) ∧
    (Strict.LowerWidth.thick
      (P.sweep.perfectPage.generators G P.presentation P.cutIdx P.colorIdx)).trW
      (P.sweep.perfectPage.leadingArrow G P.presentation P.cutIdx P.colorIdx
        (P.sweep.collarReading P.presentation P.cutIdx P.colorIdx)) ∧
    (∀ n < 0, (P.sweep.collarReading G.vacuum P.cutIdx P.colorIdx).coeff n = 0) ∧
    (∃ (a b : Circle × Circle) (f : SweepGeometry.RedReconnection.Plane → Circle × Circle)
      (U V : Set ℝ),
      a ∈ P.presentation.toLiftedPresentation.feet P.cutIdx 0 P.colorIdx ∧
      b ∈ P.presentation.toLiftedPresentation.feet P.cutIdx 0 P.colorIdx ∧
      0 < P.presentation.toLiftedPresentation.footDet P.cutIdx 0 a ∧
      P.presentation.toLiftedPresentation.footDet P.cutIdx 0 b < 0 ∧
      a ≠ b ∧ IsOpenEmbedding f ∧
      IsLocalDiffeomorph 𝓘(ℝ, SweepGeometry.RedReconnection.Plane)
        ((𝓡 1).prod (𝓡 1)) ∞ f ∧
      f (0, 0) = a ∧ f (1, 0) = b ∧
      IsOpen U ∧ Icc 0 1 ⊆ U ∧ IsOpen V ∧ 0 ∈ V ∧
      MapsTo f (U ×ˢ V)
        ((red ∪ ⋃ j, P.presentation.toLiftedPresentation.feet P.cutIdx 0 j) \ {a, b})ᶜ) := by
  obtain ⟨hdvd, _, hpole, _, hlead⟩ :=
    sweepTheory_identityBand_discharge P.sweep P.presentation P.cutIdx P.colorIdx
      P.identityBand P.widthPos
  obtain ⟨hvac, _⟩ :=
    sweepWidthClause_vacuum_regular_and_specialize P.sweep.atCuts P.cutIdx P.colorIdx
  exact ⟨hdvd, adaptedPresentation_balanced_zero P.presentation P.cutIdx,
    hpole, hlead, hvac,
    adaptedPresentation_exists_opposite_red_strip P.presentation P.cutIdx P.colorIdx
      P.widthPos hred⟩

end ThomSweepWidthPackage

end ThomWidthAndSegmentReadings

/-! ## Section 5: Vacuum lift extension, torus-pair disk reflection, and torus-pairs transport -/

section VacuumExtensionAndTorusPairLifts

/-! ### 5.1 Naturality, strict recovery, uniqueness, and two-sided bank extension -/

/-- Extending the constant map `y₀` by `y₀` produces the global constant map `y₀`. -/
theorem extendByConstant_const {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]
    {A : Set W} (hA : IsClosed A) (y₀ : Y) :
    extendByConstant hA (ContinuousMap.const A y₀) y₀ (fun _ _ => rfl) =
      ContinuousMap.const W y₀ := by
  ext x
  by_cases hx : x ∈ A
  · exact extendByConstant_apply_of_mem hA _ y₀ _ hx
  · exact extendByConstant_apply_of_notMem hA _ y₀ _ hx

/-- `extendByConstant` commutes with postcomposition by any continuous map `g : C(Y, Z)`. -/
theorem extendByConstant_comp {W Y Z : Type} [TopologicalSpace W] [TopologicalSpace Y]
    [TopologicalSpace Z] {A : Set W} (hA : IsClosed A) (f : C(A, Y)) (y₀ : Y)
    (hB : ∀ x : A, (x : W) ∉ interior A → f x = y₀) (g : C(Y, Z)) :
    g.comp (extendByConstant hA f y₀ hB) =
      extendByConstant hA (g.comp f) (g y₀) (fun x hx => congrArg g (hB x hx)) := by
  ext x
  by_cases hx : x ∈ A
  · simp [extendByConstant_apply_of_mem, hx]
  · simp [extendByConstant_apply_of_notMem, hx]

/-- Restricting `FramedLift.extendVacuum` back to the closed bank `A` recovers the original
lift `L` strictly (`CutGeometry` + `VacuumLiftExtension`). -/
theorem extendVacuum_pullback_eq {T : ThomModel} {W : Type} [TopologicalSpace W]
    {A : Set W} {S : SurfaceData W} (hA : IsClosed A) (hS : S.carrier ⊆ A)
    (L : FramedLift T (S.pullback (Subtype.val : A → W)))
    (hTube : ∀ x ∈ L.tube, (x : W) ∈ interior A)
    (hPath : ∀ s (x : A), (x : W) ∉ interior A → L.path (s, x) = T.zero) :
    (FramedLift.extendVacuum hA hS L hTube hPath).pullback ⟨Subtype.val, continuous_subtypeVal⟩ =
      L := by
  apply FramedLift.ext_data
  · intro x
    exact FramedLift.extendVacuum_collapse_on hA hS L hTube hPath x.property
  · ext x
    change (x : W) ∈ Subtype.val '' L.tube ↔ x ∈ L.tube
    exact ⟨fun ⟨y, hy, he⟩ => Subtype.ext he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  · intro s x
    exact FramedLift.extendVacuum_path_on hA hS L hTube hPath s x.property

/-- Uniqueness of vacuum extension: any ambient lift `M` whose restriction to `A` matches `L`,
whose tube is `Subtype.val '' L.tube`, and whose path stays at `T.zero` outside `A` is
strictly equal to `FramedLift.extendVacuum`. -/
theorem extendVacuum_unique {T : ThomModel} {W : Type} [TopologicalSpace W]
    {A : Set W} {S : SurfaceData W} (hA : IsClosed A) (hS : S.carrier ⊆ A)
    (L : FramedLift T (S.pullback (Subtype.val : A → W)))
    (hTube : ∀ x ∈ L.tube, (x : W) ∈ interior A)
    (hPath : ∀ s (x : A), (x : W) ∉ interior A → L.path (s, x) = T.zero)
    (M : FramedLift T S)
    (hTubeEq : M.tube = Subtype.val '' L.tube)
    (hColOn : ∀ x : A, M.collapse x = L.collapse x)
    (hPathOn : ∀ s (x : A), M.path (s, x) = L.path (s, x))
    (hPathOff : ∀ s x, x ∉ A → M.path (s, x) = T.zero) :
    M = FramedLift.extendVacuum hA hS L hTube hPath := by
  apply FramedLift.ext_data
  · intro x
    by_cases hx : x ∈ A
    · exact (hColOn ⟨x, hx⟩).trans
        (FramedLift.extendVacuum_collapse_on hA hS L hTube hPath hx).symm
    · have hnotTube : x ∉ M.tube := by
        rw [hTubeEq]
        rintro ⟨y, -, rfl⟩
        exact hx y.property
      exact (M.outside x hnotTube).trans
        (FramedLift.extendVacuum_collapse_off hA hS L hTube hPath hx).symm
  · exact hTubeEq
  · intro s x
    by_cases hx : x ∈ A
    · exact (hPathOn s ⟨x, hx⟩).trans
        (FramedLift.extendVacuum_path_on hA hS L hTube hPath s hx).symm
    · exact (hPathOff s x hx).trans
        (FramedLift.extendVacuum_path_off hA hS L hTube hPath s hx).symm

/-- A vacuum-extended lift kills integral second homology (`VacuumLiftExtension` + `ThomWidth`). -/
theorem extendVacuum_collapse_H₂ {T : ThomModel} {W : Type} [TopologicalSpace W]
    {A : Set W} {S : SurfaceData W} (hA : IsClosed A) (hS : S.carrier ⊆ A)
    (L : FramedLift T (S.pullback (Subtype.val : A → W)))
    (hTube : ∀ x ∈ L.tube, (x : W) ∈ interior A)
    (hPath : ∀ s (x : A), (x : W) ∉ interior A → L.path (s, x) = T.zero) :
    singularHomologyMap ℤ 2 (FramedLift.extendVacuum hA hS L hTube hPath).collapse = 0 :=
  (FramedLift.extendVacuum hA hS L hTube hPath).collapse_H₂

/-- Symmetric negative-bank twin of `Filling.exists_lift_extending_positiveBank`: a lift of
the negative bank matching the vacuum at the cut extends across the positive bank, retaining
the entire negative restriction and staying vacuum on the positive bank. -/
theorem exists_lift_extending_negativeBank {X : ClosedSmooth4} {o : X.Orientation}
    {H : FramedLink → Type} {c : SurfaceData X} {cut : Cut X} {T : ThomModel}
    {F : Filling H X o c} (ht : F.TransverseAt cut)
    (hSheet : ∀ x ∈ F.surface.carrier, cut.f x ≤ 0)
    (lift : (F.restrictBank ht .neg).Lift T)
    (hMatch : (F.restrictBank ht .neg).Matches lift (CutTangle.empty T)) :
    ∃ M : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)),
      F.restrictBankLift ht T M .neg = lift ∧
      (∀ x : F.Exterior, 0 ≤ cut.f x → x ∉ M.tube) ∧
      ∀ s (x : F.Exterior), 0 ≤ cut.f x → M.path (s, x) = T.zero := by
  let B := F.restrictBank ht .neg
  let A : Set F.Exterior := {x | cut.f x ≤ 0}
  let includeNeg : C(A, B.exterior) :=
    ⟨fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩,
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _⟩
  have hCut : Continuous (fun x : F.Exterior => cut.f x) :=
    cut.smooth.continuous.comp continuous_subtypeVal
  have hA : IsClosed A := isClosed_le hCut continuous_const
  have hInterior {x : F.Exterior} (hx : cut.f x < 0) : x ∈ interior A :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((isOpen_lt hCut continuous_const).mem_nhds hx) (fun _ h => h.le))
  have hFrontier (x : A) (hx : (x : F.Exterior) ∉ interior A) : cut.f x.val = 0 :=
    le_antisymm x.property (not_lt.mp fun hn => hx (hInterior hn))
  have hTubeFace (x : cut.Face) : B.includeFace x ∉ lift.tube := fun hx =>
    let ⟨_, _, he⟩ := lift.normal _ hx
    OnePoint.infty_ne_coe _ ((hMatch.2.1 x).symm.trans he)
  let bankLift : FramedLift T ((F.surface.pullback (Subtype.val : F.Exterior → X)).pullback
      (Subtype.val : A → F.Exterior)) := lift.pullback includeNeg
  have hTube (x : A) (hx : x ∈ bankLift.tube) : (x : F.Exterior) ∈ interior A := by
    by_contra h
    exact hTubeFace ⟨x.val.val, hFrontier x h⟩ hx
  have hPath (s) (x : A) (hx : (x : F.Exterior) ∉ interior A) :
      bankLift.path (s, x) = T.zero := hMatch.2.2 s ⟨x.val.val, hFrontier x hx⟩
  have hS : (F.surface.pullback (Subtype.val : F.Exterior → X)).carrier ⊆ A :=
    fun _ hx => hSheet _ hx
  let M := FramedLift.extendVacuum hA hS bankLift hTube hPath
  refine ⟨M, ?_, ?_, ?_⟩
  · apply FramedLift.ext_data
    · intro x
      exact FramedLift.extendVacuum_collapse_on hA hS bankLift hTube hPath
        (show (⟨x.val.val, x.property⟩ : F.Exterior) ∈ A from x.val.property)
    · ext x
      change (⟨x.val.val, x.property⟩ : F.Exterior) ∈ Subtype.val '' bankLift.tube ↔ x ∈ lift.tube
      refine ⟨fun ⟨y, hy, he⟩ => ?_, fun hx => ⟨⟨⟨x.val.val, x.property⟩, x.val.property⟩, hx, rfl⟩⟩
      have he' : includeNeg y = x :=
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : F.Exterior → X) he))
      exact he' ▸ (show includeNeg y ∈ lift.tube from hy)
    · intro s x
      exact FramedLift.extendVacuum_path_on hA hS bankLift hTube hPath s
        (show (⟨x.val.val, x.property⟩ : F.Exterior) ∈ A from x.val.property)
  · rintro _ hx ⟨x, hin, rfl⟩
    exact hTubeFace ⟨x.val.val, le_antisymm x.property hx⟩ hin
  · intro s x hx
    by_cases he : x ∈ A
    · exact (FramedLift.extendVacuum_path_on hA hS bankLift hTube hPath s he).trans
        (hMatch.2.2 s ⟨x.val, le_antisymm he hx⟩)
    · exact FramedLift.extendVacuum_path_off hA hS bankLift hTube hPath s he

/-- Any ambient lift extending a vacuum-matching positive-bank lift cuts to a tangle whose
collapse and full Thom path agree pointwise with `CutTangle.empty T` on `cut.Face`. -/
theorem cutTangle_of_positiveBank_extension_vacuum {X : ClosedSmooth4} {o : X.Orientation}
    {H : FramedLink → Type} {c : SurfaceData X} {cut : Cut X} {T : ThomModel}
    {F : Filling H X o c} (ht : F.TransverseAt cut)
    (hSheet : ∀ x ∈ F.surface.carrier, 0 ≤ cut.f x)
    (lift : (F.restrictBank ht .pos).Lift T)
    (hMatch : (F.restrictBank ht .pos).Matches lift (CutTangle.empty T)) :
    ∃ M : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)),
      F.restrictBankLift ht T M .pos = lift ∧
      (∀ x : cut.Face, (CutTangle.ofFilling ht M).lift.collapse x =
        (CutTangle.empty T).lift.collapse x) ∧
      (∀ s (x : cut.Face), (CutTangle.ofFilling ht M).lift.path (s, x) =
        (CutTangle.empty T).lift.path (s, x)) ∧
      singularHomologyMap ℤ 2 M.collapse = 0 := by
  obtain ⟨M, hres, htube, hpath⟩ :=
    Filling.exists_lift_extending_positiveBank ht hSheet lift hMatch
  refine ⟨M, hres, ?_, ?_, M.collapse_H₂⟩
  · intro x
    have hx0 : cut.f (ht.includeExterior x).val = 0 := x.property
    exact M.outside (ht.includeExterior x) (htube _ hx0.le)
  · intro s x
    have hx0 : cut.f (ht.includeExterior x).val = 0 := x.property
    exact hpath s (ht.includeExterior x) hx0.le

/-! ### 5.2 `TorusPairDisk` reflection invariance and `TorusPairsLift` cap transport -/

/-- `TorusPairDisk.radialValue` sends zero denominator to infinity. -/
theorem radialValue_zero (v : E2) :
    TorusPairDisk.radialValue v 0 = OnePoint.infty := by
  simp [TorusPairDisk.radialValue]

/-- `TorusPairDisk.radialValue` rescales `v` by `d⁻¹` whenever `d ≠ 0`. -/
theorem radialValue_ne_zero (v : E2) {d : ℝ} (hd : d ≠ 0) :
    TorusPairDisk.radialValue v d = ((d⁻¹ • v : E2) : OnePoint E2) := by
  simp [TorusPairDisk.radialValue, hd]

/-- The two opposite torus points `(1, 0)` and `(2, 0)` lie in `TorusPairDisk.surface.carrier`
and in `TorusPairDisk.tube`. -/
theorem torusPairDisk_endpoints_mem :
    ((!₂[(1 : ℝ), 0] : E2) ∈ TorusPairDisk.surface.carrier ∧
      (!₂[(2 : ℝ), 0] : E2) ∈ TorusPairDisk.surface.carrier) ∧
    ((!₂[(1 : ℝ), 0] : E2) ∈ TorusPairDisk.tube ∧
      (!₂[(2 : ℝ), 0] : E2) ∈ TorusPairDisk.tube) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨by simp, 1, by omega, by omega, by simp⟩
  · exact ⟨by simp, 2, by omega, by omega, by simp⟩
  · rw [TorusPairDisk.mem_tube_iff]
    norm_num
  · rw [TorusPairDisk.mem_tube_iff]
    norm_num

/-- `TorusPairDisk.reflectPair` preserves the zero-fiber carrier of `TorusPairDisk.surface`
(derived directly from `lift_reflectPair` and `zero_fiber`). -/
theorem reflectPair_mem_carrier_iff (T : ThomModel) (z : E2) :
    TorusPairDisk.reflectPair z ∈ TorusPairDisk.surface.carrier ↔
      z ∈ TorusPairDisk.surface.carrier := by
  rw [← (TorusPairDisk.lift T).zero_fiber]
  simp only [mem_preimage, mem_singleton_iff, (TorusPairDisk.lift_reflectPair T 1 z).1]

/-- Iterating `TorusPairDisk.reflectPair` any number of times preserves the collapse, full
Thom path, and carrier membership of `TorusPairDisk.lift T`. -/
theorem torusPairDisk_lift_reflectPair_iterate (T : ThomModel) (n : ℕ) (t : I) (z : E2) :
    (TorusPairDisk.lift T).collapse (TorusPairDisk.reflectPair^[n] z) =
      (TorusPairDisk.lift T).collapse z ∧
    (TorusPairDisk.lift T).path (t, TorusPairDisk.reflectPair^[n] z) =
      (TorusPairDisk.lift T).path (t, z) ∧
    (TorusPairDisk.reflectPair^[n] z ∈ TorusPairDisk.surface.carrier ↔
      z ∈ TorusPairDisk.surface.carrier) := by
  induction n with
  | zero => exact ⟨rfl, rfl, Iff.rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := TorusPairDisk.lift_reflectPair T t (TorusPairDisk.reflectPair^[k] z)
    refine ⟨hstep.1.trans ih.1, hstep.2.trans ih.2.1, ?_⟩
    exact (reflectPair_mem_carrier_iff T _).trans ih.2.2

/-- Pulling `TorusPairDisk.lift T` back along `TorusPairDisk.reflectPair` agrees pointwise
with `TorusPairDisk.lift T` on collapse and full Thom path, and kills integral second
homology (`TorusPairDisk` + `CutGeometry` + `ThomWidth`). -/
theorem torusPairDisk_lift_reflectPair_summary (T : ThomModel) :
    (∀ z, ((TorusPairDisk.lift T).pullback TorusPairDisk.reflectPair).collapse z =
      (TorusPairDisk.lift T).collapse z) ∧
    (∀ s z, ((TorusPairDisk.lift T).pullback TorusPairDisk.reflectPair).path (s, z) =
      (TorusPairDisk.lift T).path (s, z)) ∧
    singularHomologyMap ℤ 2
      ((TorusPairDisk.lift T).collapse.comp TorusPairDisk.reflectPair) = 0 :=
  ⟨fun z => (TorusPairDisk.lift_reflectPair T 1 z).1,
    fun s z => (TorusPairDisk.lift_reflectPair T s z).2,
    framedLift_pullback_collapse_H₂ (TorusPairDisk.lift T) TorusPairDisk.reflectPair⟩

/-- Outside the closed joining rectangle `{z | |z 0 - 3 / 2| < 3 / 4 ∧ |z 1| < 1 / 4}`,
`TorusPairDisk.lift T` has collapse `OnePoint.infty` and constant path `T.zero`. -/
theorem torusPairDisk_lift_outside_rect (T : ThomModel) (t : I) (z : E2)
    (hz : ¬ (|z 0 - 3 / 2| < 3 / 4 ∧ |z 1| < 1 / 4)) :
    (TorusPairDisk.lift T).collapse z = OnePoint.infty ∧
    (TorusPairDisk.lift T).path (t, z) = T.zero := by
  refine ⟨(TorusPairDisk.lift T).outside z fun htube => ?_, TorusPairDisk.lift_path_off T t z hz⟩
  rw [TorusPairDisk.lift_tube, TorusPairDisk.mem_tube_iff] at htube
  apply hz
  rcases htube with ⟨hx | hx, hy⟩
  · exact ⟨abs_lt.mpr ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩, hy⟩
  · exact ⟨abs_lt.mpr ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩, hy⟩

/-- The disk-relative torus-pair lift kills integral second homology (`TorusPairDisk` +
`ThomWidth`). -/
theorem torusPairDisk_lift_collapse_H₂ (T : ThomModel) :
    singularHomologyMap ℤ 2 (TorusPairDisk.lift T).collapse = 0 :=
  (TorusPairDisk.lift T).collapse_H₂

/-- Off `cap.closedDisk`, the cap-supported lift `TorusPairsLift.placedLift` has collapse
`OnePoint.infty` and constant path `T.zero`. -/
theorem placedLift_outside_closedDisk {X : ClosedSmooth4} (cap : TorusCap X) (T : ThomModel)
    (j : ℕ) (t : I) {x : X} (hx : x ∉ cap.closedDisk) :
    (TorusPairsLift.placedLift cap T j).val.collapse x = OnePoint.infty ∧
    (TorusPairsLift.placedLift cap T j).val.path (t, x) = T.zero :=
  ⟨(TorusPairsLift.placedLift cap T j).val.outside x
      (fun ht => hx ((TorusPairsLift.placedLift cap T j).property.1 ht)),
    (TorusPairsLift.placedLift cap T j).property.2 t x hx⟩

/-- Transporting the Thom cocycle `T.sphere ∘ collapse` between any two `TorusCap`s in
arbitrary closed smooth 4-manifolds (obtained by evaluating `placedLift_path_transport` at
`t = 1`). -/
theorem placedLift_cocycle_transport {X X' : ClosedSmooth4} (c : TorusCap X) (c' : TorusCap X')
    (T : ThomModel) (j : ℕ) (p : (Circle × Circle) × E2) :
    T.sphere ((TorusPairsLift.placedLift c T j).val.collapse (c.pairsChart.ι p)) =
      T.sphere ((TorusPairsLift.placedLift c' T j).val.collapse (c'.pairsChart.ι p)) := by
  have h1 := TorusPairsLift.placedLift_path_transport c c' T j 1 p
  have hL : (TorusPairsLift.placedLift c T j).val.path (1, c.pairsChart.ι p) =
      T.sphere ((TorusPairsLift.placedLift c T j).val.collapse (c.pairsChart.ι p)) :=
    (TorusPairsLift.placedLift c T j).val.path.map_one_left (c.pairsChart.ι p)
  have hR : (TorusPairsLift.placedLift c' T j).val.path (1, c'.pairsChart.ι p) =
      T.sphere ((TorusPairsLift.placedLift c' T j).val.collapse (c'.pairsChart.ι p)) :=
    (TorusPairsLift.placedLift c' T j).val.path.map_one_left (c'.pairsChart.ι p)
  exact hL.symm.trans (h1.trans hR)

/-- Transitivity of `placedLift_path_transport` across three `TorusCap`s. -/
theorem placedLift_path_transport_trans {X₁ X₂ X₃ : ClosedSmooth4}
    (c₁ : TorusCap X₁) (c₂ : TorusCap X₂) (c₃ : TorusCap X₃)
    (T : ThomModel) (j : ℕ) (t : I) (p : (Circle × Circle) × E2) :
    (TorusPairsLift.placedLift c₁ T j).val.path (t, c₁.pairsChart.ι p) =
      (TorusPairsLift.placedLift c₃ T j).val.path (t, c₃.pairsChart.ι p) :=
  (TorusPairsLift.placedLift_path_transport c₁ c₂ T j t p).trans
    (TorusPairsLift.placedLift_path_transport c₂ c₃ T j t p)

/-- The cap-supported lift of `j` parallel torus pairs kills `H₂(X; ℤ)` (`TorusPairsLift` +
`ThomWidth`). -/
theorem placedLift_collapse_H₂ {X : ClosedSmooth4} (cap : TorusCap X) (T : ThomModel) (j : ℕ) :
    singularHomologyMap ℤ 2 (TorusPairsLift.placedLift cap T j).val.collapse = 0 :=
  (TorusPairsLift.placedLift cap T j).val.collapse_H₂

/-- For `j = 0`, the parallel-torus surface carrier is empty. -/
theorem placedLift_zero_carrier_empty {X : ClosedSmooth4} (cap : TorusCap X) :
    (torusSurface cap.pairsChart.ι 0).carrier = ∅ := by
  simp [torusSurface, torusPoints_zero]

/-- If a `TorusCap` is disjoint from a region `A` (for example, `cut.bank .neg` when the cap
lies in the positive bank), then `placedLift` is identically vacuum on `A`. -/
theorem placedLift_vacuum_on_disjoint {X : ClosedSmooth4} (cap : TorusCap X) (T : ThomModel)
    (j : ℕ) {A : Set X} (hdisj : Disjoint cap.closedDisk A) :
    (∀ x ∈ A, x ∉ (TorusPairsLift.placedLift cap T j).val.tube) ∧
    (∀ x ∈ A, (TorusPairsLift.placedLift cap T j).val.collapse x = OnePoint.infty) ∧
    (∀ t (x : X), x ∈ A → (TorusPairsLift.placedLift cap T j).val.path (t, x) = T.zero) := by
  have hnot : ∀ x ∈ A, x ∉ cap.closedDisk := fun x hx hm => disjoint_left.mp hdisj hm hx
  refine ⟨fun x hx ht => hnot x hx ((TorusPairsLift.placedLift cap T j).property.1 ht),
    fun x hx => (placedLift_outside_closedDisk cap T j 0 (hnot x hx)).1,
    fun t x hx => (placedLift_outside_closedDisk cap T j t (hnot x hx)).2⟩

/-- Bundled vacuum-extension and torus-pair lift package uniting `VacuumLiftExtension`,
`TorusPairDisk`, `TorusPairsLift`, `CutGeometry`, and `ThomWidth`. -/
structure VacuumAndTorusPairLiftPackage (X : ClosedSmooth4) (T : ThomModel) where
  /-- Primary torus cap in `X`. -/
  cap : TorusCap X
  /-- Comparison manifold for cap-transport invariance. -/
  targetManifold : ClosedSmooth4
  /-- Comparison torus cap in `targetManifold`. -/
  targetCap : TorusCap targetManifold
  /-- Number of parallel opposite torus pairs. -/
  numPairs : ℕ

namespace VacuumAndTorusPairLiftPackage

/-- Joint certificate: reflection invariance of the disk lift, tube/path/cocycle transport
between `cap` and `targetCap`, vacuum behavior outside `cap.closedDisk`, and `H₂`-vanishing
of both the disk lift and the cap-supported lift. -/
theorem torus_pair_lift_certificate {X : ClosedSmooth4} {T : ThomModel}
    (P : VacuumAndTorusPairLiftPackage X T) :
    (∀ t z,
      (TorusPairDisk.lift T).collapse (TorusPairDisk.reflectPair z) =
        (TorusPairDisk.lift T).collapse z ∧
      (TorusPairDisk.lift T).path (t, TorusPairDisk.reflectPair z) =
        (TorusPairDisk.lift T).path (t, z)) ∧
    (∀ p, P.cap.pairsChart.ι p ∈ (TorusPairsLift.placedLift P.cap T P.numPairs).val.tube ↔
      P.targetCap.pairsChart.ι p ∈
        (TorusPairsLift.placedLift P.targetCap T P.numPairs).val.tube) ∧
    (∀ t p,
      (TorusPairsLift.placedLift P.cap T P.numPairs).val.path (t, P.cap.pairsChart.ι p) =
        (TorusPairsLift.placedLift P.targetCap T P.numPairs).val.path
          (t, P.targetCap.pairsChart.ι p)) ∧
    (∀ p,
      T.sphere ((TorusPairsLift.placedLift P.cap T P.numPairs).val.collapse
          (P.cap.pairsChart.ι p)) =
        T.sphere ((TorusPairsLift.placedLift P.targetCap T P.numPairs).val.collapse
          (P.targetCap.pairsChart.ι p))) ∧
    (singularHomologyMap ℤ 2 (TorusPairDisk.lift T).collapse = 0) ∧
    (singularHomologyMap ℤ 2
      (TorusPairsLift.placedLift P.cap T P.numPairs).val.collapse = 0) :=
  ⟨fun t z => TorusPairDisk.lift_reflectPair T t z,
    fun p => TorusPairsLift.placedLift_tube_transport P.cap P.targetCap T P.numPairs p,
    fun t p => TorusPairsLift.placedLift_path_transport P.cap P.targetCap T P.numPairs t p,
    fun p => placedLift_cocycle_transport P.cap P.targetCap T P.numPairs p,
    torusPairDisk_lift_collapse_H₂ T,
    placedLift_collapse_H₂ P.cap T P.numPairs⟩

end VacuumAndTorusPairLiftPackage

end VacuumExtensionAndTorusPairLifts

/-! ## Section 6: Master unified assembly package and flagship cross-leaf theorems -/

section MasterAssembly

/-- Flagship cross-leaf theorem uniting `SweepGeometry`, `RedReconnection`,
`SupportedReconnection`, `ThomWidth`, `ThomFootOrientation`, `SweepWidth`, and
`SweepSegmentReading`: for any adapted presentation `p` on an identity band with positive
width at `(t, i)`, without any external balance hypothesis:
1. `p` is balanced across `[-1/2, 1/2]` and has even width `2 ≤ p.width t i`;
2. `p` admits opposite-sign feet `a ≠ b` and a protected smooth open red-reconnection strip
   avoiding all other primary feet and any finite red set;
3. every collar and word-class sweep coefficient below `-p.width t i` vanishes;
4. `S.perfectPage.leadingArrow` is a Verdier denominator in `thick (generators G p t i)`;
5. every supported replacement `q` agreeing outside `bandInterior t` with lower middle width
   populates `generators G p t i` and `thick (generators G p t i)`; and
6. any regularized two-segment reading of `leadingArrow` has cut-change-invariant Verdier
   invertibility. -/
theorem master_positive_width_reconnection_and_leading_certificate
    {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {F : FaceTheory k o cut T}
    {G : SweepFaceGeometry F} (S : SweepTheory k F G)
    (p : G.geometry.AdaptedPresentation) (t : Fin G.geometry.numCuts)
    (i : Fin G.geometry.numColors) (hband : p.toLiftedPresentation.IdentityBand t)
    (hw : 0 < p.width t i) {red : Set (Circle × Circle)} (hred : red.Finite) :
    (2 ∣ p.width t i ∧ 2 ≤ p.width t i ∧ p.toLiftedPresentation.Balanced t 0) ∧
    (∃ (a b : Circle × Circle) (f : SweepGeometry.RedReconnection.Plane → Circle × Circle)
      (U V : Set ℝ),
      a ∈ p.toLiftedPresentation.feet t 0 i ∧ b ∈ p.toLiftedPresentation.feet t 0 i ∧
      0 < p.toLiftedPresentation.footDet t 0 a ∧ p.toLiftedPresentation.footDet t 0 b < 0 ∧
      a ≠ b ∧ IsOpenEmbedding f ∧
      IsLocalDiffeomorph 𝓘(ℝ, SweepGeometry.RedReconnection.Plane)
        ((𝓡 1).prod (𝓡 1)) ∞ f ∧
      f (0, 0) = a ∧ f (1, 0) = b ∧
      IsOpen U ∧ Icc 0 1 ⊆ U ∧ IsOpen V ∧ 0 ∈ V ∧
      MapsTo f (U ×ˢ V) ((red ∪ ⋃ j, p.toLiftedPresentation.feet t 0 j) \ {a, b})ᶜ) ∧
    (∀ n < -(p.width t i : ℤ), (S.collarReading p t i).coeff n = 0) ∧
    (Strict.LowerWidth.thick (S.perfectPage.generators G p t i)).trW
      (S.perfectPage.leadingArrow G p t i (S.collarReading p t i)) ∧
    (∀ (q : G.geometry.AdaptedPresentation) (s : ℝ),
      q.toLiftedPresentation.AgreeOutside p.toLiftedPresentation (G.geometry.bandInterior t) →
      q.toLiftedPresentation.FactorizationAt t s →
      q.toLiftedPresentation.widthAt t s i < p.width t i →
      (∀ j, j ≠ i → q.toLiftedPresentation.widthAt t s j ≤ p.width t j) →
      Strict.LowerWidth.thick (S.perfectPage.generators G p t i)
        (S.perfectPage.obj (F.obj (G.link q)))) ∧
    (∀ {C : DGCat k} (P : Strict.Bimodule C C) {a b : C.Obj}
      (f : SignedSweepReading.Segment (C.Hom b a)) (x : SignedSweepReading.Segment (P.obj a b))
      (place : GComplex.Hom (Strict.Trace.complex P) (G.endComplex p)),
      (Strict.LowerWidth.thick (S.perfectPage.generators G p t i)).trW
          (S.perfectPage.leadingArrow G p t i (SignedSweepReading.reading P f x place true)) ↔
        (Strict.LowerWidth.thick (S.perfectPage.generators G p t i)).trW
          (S.perfectPage.leadingArrow G p t i (SignedSweepReading.reading P f x place false))) := by
  obtain ⟨hdvd, hge, hpole, _, hlead⟩ :=
    sweepTheory_identityBand_discharge S p t i hband hw
  refine ⟨⟨hdvd, hge, adaptedPresentation_balanced_zero p t⟩,
    adaptedPresentation_exists_opposite_red_strip p t i hw hred,
    hpole, hlead,
    fun q s he hm hi hj => (generators_and_thick_of_supported S.perfectPage G he hm hi hj).2,
    fun {_} P {_ _} f x place => leadingArrow_trW_change_cut_iff S.perfectPage G p t i P f x place⟩

/-- Flagship cross-leaf theorem uniting `CutGeometry`, `CollaredCut`, `CollarTransport`,
`FaceApertures`, `ExteriorSubstitution`, `VacuumLiftExtension`, `TorusPairDisk`,
`TorusPairsLift`, and `ThomWidth`. -/
theorem master_collared_aperture_and_torus_lift_certificate
    {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation}
    {cut : Cut X} {T : ThomModel} {C : DGCat k} {obj : CutTangle cut T → C.Obj}
    (colPkg : CollaredCutTransportPackage cut T)
    (apPkg : FaceApertureSubstitutionPackage o cut T C obj)
    (torPkg : VacuumAndTorusPairLiftPackage X T) :
    colPkg.roundTrip.transport.Homotopic
      (Path.refl colPkg.sourceEnds.lift.path.toContinuousMap) ∧
    (CutTangle.retained (List.ofFn fun j => (apPkg.coarse.ball j).toInputChart) ⊆
      CutTangle.retained (List.ofFn fun i => (apPkg.fine.ball i).toInputChart)) ∧
    ((apertureEdge apPkg.refineLE).map
      (apPkg.substitution.opened apPkg.tangle ≫ apPkg.substitution.cocone.read)).IsEquivalence ∧
    (∀ t z,
      (TorusPairDisk.lift T).collapse (TorusPairDisk.reflectPair z) =
        (TorusPairDisk.lift T).collapse z ∧
      (TorusPairDisk.lift T).path (t, TorusPairDisk.reflectPair z) =
        (TorusPairDisk.lift T).path (t, z)) ∧
    (∀ t p,
      (TorusPairsLift.placedLift torPkg.cap T torPkg.numPairs).val.path
          (t, torPkg.cap.pairsChart.ι p) =
        (TorusPairsLift.placedLift torPkg.targetCap T torPkg.numPairs).val.path
          (t, torPkg.targetCap.pairsChart.ι p)) ∧
    singularHomologyMap ℤ 2
      (TorusPairsLift.placedLift torPkg.cap T torPkg.numPairs).val.collapse = 0 := by
  obtain ⟨hcancel, _, _⟩ := colPkg.transport_and_profile_certificate
  obtain ⟨hret, heq, _, _⟩ := apPkg.aperture_and_cocone_certificate
  obtain ⟨hrefl, _, hpath, _, _, hH2⟩ := torPkg.torus_pair_lift_certificate
  exact ⟨hcancel, hret, heq, hrefl, hpath, hH2⟩

/-- Master unified assembly package bundling all fifteen `ExoticS4.Lib.Gluing.*` leaf modules
into a single coherent geometric-algebraic data structure. -/
structure CutGeometryReconnectionWidthPackage (k : Type) [Field k] where
  /-- Ambient closed smooth 4-manifold. -/
  manifold : ClosedSmooth4
  /-- Orientation of `manifold`. -/
  orientation : manifold.Orientation
  /-- Separating regular cut hypersurface in `manifold`. -/
  cut : Cut manifold
  /-- Integral Thom classifying space `K(ℤ, 2)`. -/
  thom : ThomModel
  /-- Face theory on `cut.Face`. -/
  faceTheory : FaceTheory k orientation cut thom
  /-- Sweep geometry and adapted presentations on `cut.Face`. -/
  sweepFace : SweepFaceGeometry faceTheory
  /-- Section 1 package: collared cut, product-collar reading, and transport cancellation. -/
  collaredTransport : CollaredCutTransportPackage cut thom
  /-- Section 2 package: nested face apertures and exterior substitution cocone. -/
  apertureSubstitution :
    FaceApertureSubstitutionPackage orientation cut thom faceTheory.C faceTheory.obj
  /-- Section 3 package: supported band reconnection and lower-width factorization. -/
  supportedReconnection : SupportedReconnectionPackage sweepFace.geometry
  /-- Section 4 package: Thom foot-orientation calibration and sweep-width discharge. -/
  thomSweepWidth : ThomSweepWidthPackage sweepFace
  /-- Section 5 package: reflection-invariant torus-pair disk and cap-supported pair lifts. -/
  vacuumTorusLift : VacuumAndTorusPairLiftPackage manifold thom
  /-- Compatibility linking the supported reconnection source with the sweep-width cut. -/
  reconnection_source_eq :
    supportedReconnection.source = thomSweepWidth.presentation
  /-- Compatibility linking the supported reconnection cut index with the sweep-width cut. -/
  reconnection_cut_eq :
    supportedReconnection.cutIdx = thomSweepWidth.cutIdx
  /-- Compatibility linking the supported reconnection color index with the sweep-width color. -/
  reconnection_color_eq :
    supportedReconnection.colorIdx = thomSweepWidth.colorIdx

namespace CutGeometryReconnectionWidthPackage

/-- Master 15-leaf unified certificate: from a single `CutGeometryReconnectionWidthPackage`,
simultaneously certifies:
1. collar transport round-trip cancellation (`CutGeometry`, `CollaredCut`, `CollarTransport`);
2. retained-exterior contravariance and aperture-edge equivalence in `substitutionNerve`
   (`FaceApertures`, `ExteriorSubstitution`);
3. entry of the supported replacement directly into the lower-width thick subcategory
   (`SweepGeometry`, `SupportedReconnection`, `SweepWidth`);
4. automatic evenness, Thom foot balance, opposite-sign red reconnection strip, pole bound,
   and Verdier invertibility of the leading arrow (`ThomWidth`, `ThomFootOrientation`,
   `RedReconnection`, `SweepWidth`, `SweepSegmentReading`); and
5. strict reflection invariance of `TorusPairDisk.lift`, cap-to-cap path transport of
   `TorusPairsLift.placedLift`, and `H₂`-vanishing (`VacuumLiftExtension`, `TorusPairDisk`,
   `TorusPairsLift`, `ThomWidth`). -/
theorem master_certificate {k : Type} [Field k]
    (P : CutGeometryReconnectionWidthPackage k)
    {red : Set (Circle × Circle)} (hred : red.Finite) :
    (P.collaredTransport.roundTrip.transport.Homotopic
      (Path.refl P.collaredTransport.sourceEnds.lift.path.toContinuousMap)) ∧
    (CutTangle.retained
        (List.ofFn fun j => (P.apertureSubstitution.coarse.ball j).toInputChart) ⊆
      CutTangle.retained
        (List.ofFn fun i => (P.apertureSubstitution.fine.ball i).toInputChart)) ∧
    ((apertureEdge P.apertureSubstitution.refineLE).map
      (P.apertureSubstitution.substitution.opened P.apertureSubstitution.tangle ≫
        P.apertureSubstitution.substitution.cocone.read)).IsEquivalence ∧
    (Strict.LowerWidth.thick
      (P.thomSweepWidth.sweep.perfectPage.generators P.sweepFace
        P.thomSweepWidth.presentation P.thomSweepWidth.cutIdx P.thomSweepWidth.colorIdx)
      (P.thomSweepWidth.sweep.perfectPage.obj
        (P.faceTheory.obj (P.sweepFace.link P.supportedReconnection.replacement)))) ∧
    (2 ∣ P.thomSweepWidth.presentation.width P.thomSweepWidth.cutIdx P.thomSweepWidth.colorIdx ∧
      P.thomSweepWidth.presentation.toLiftedPresentation.Balanced P.thomSweepWidth.cutIdx 0 ∧
      (∀ n < -(P.thomSweepWidth.presentation.width P.thomSweepWidth.cutIdx
          P.thomSweepWidth.colorIdx : ℤ),
        (P.thomSweepWidth.sweep.collarReading P.thomSweepWidth.presentation
          P.thomSweepWidth.cutIdx P.thomSweepWidth.colorIdx).coeff n = 0) ∧
      (Strict.LowerWidth.thick
        (P.thomSweepWidth.sweep.perfectPage.generators P.sweepFace
          P.thomSweepWidth.presentation P.thomSweepWidth.cutIdx P.thomSweepWidth.colorIdx)).trW
        (P.thomSweepWidth.sweep.perfectPage.leadingArrow P.sweepFace
          P.thomSweepWidth.presentation P.thomSweepWidth.cutIdx P.thomSweepWidth.colorIdx
          (P.thomSweepWidth.sweep.collarReading P.thomSweepWidth.presentation
            P.thomSweepWidth.cutIdx P.thomSweepWidth.colorIdx))) ∧
    (∃ (a b : Circle × Circle) (f : SweepGeometry.RedReconnection.Plane → Circle × Circle)
      (U V : Set ℝ),
      a ∈ P.thomSweepWidth.presentation.toLiftedPresentation.feet
        P.thomSweepWidth.cutIdx 0 P.thomSweepWidth.colorIdx ∧
      b ∈ P.thomSweepWidth.presentation.toLiftedPresentation.feet
        P.thomSweepWidth.cutIdx 0 P.thomSweepWidth.colorIdx ∧
      0 < P.thomSweepWidth.presentation.toLiftedPresentation.footDet
        P.thomSweepWidth.cutIdx 0 a ∧
      P.thomSweepWidth.presentation.toLiftedPresentation.footDet
        P.thomSweepWidth.cutIdx 0 b < 0 ∧
      a ≠ b ∧ IsOpenEmbedding f ∧
      IsLocalDiffeomorph 𝓘(ℝ, SweepGeometry.RedReconnection.Plane)
        ((𝓡 1).prod (𝓡 1)) ∞ f ∧
      f (0, 0) = a ∧ f (1, 0) = b ∧
      IsOpen U ∧ Icc 0 1 ⊆ U ∧ IsOpen V ∧ 0 ∈ V ∧
      MapsTo f (U ×ˢ V)
        ((red ∪ ⋃ j, P.thomSweepWidth.presentation.toLiftedPresentation.feet
          P.thomSweepWidth.cutIdx 0 j) \ {a, b})ᶜ) ∧
    (∀ t z,
      (TorusPairDisk.lift P.thom).collapse (TorusPairDisk.reflectPair z) =
        (TorusPairDisk.lift P.thom).collapse z ∧
      (TorusPairDisk.lift P.thom).path (t, TorusPairDisk.reflectPair z) =
        (TorusPairDisk.lift P.thom).path (t, z)) ∧
    (∀ t p,
      (TorusPairsLift.placedLift P.vacuumTorusLift.cap P.thom
          P.vacuumTorusLift.numPairs).val.path (t, P.vacuumTorusLift.cap.pairsChart.ι p) =
        (TorusPairsLift.placedLift P.vacuumTorusLift.targetCap P.thom
          P.vacuumTorusLift.numPairs).val.path (t, P.vacuumTorusLift.targetCap.pairsChart.ι p)) ∧
    (singularHomologyMap ℤ 2
      (TorusPairsLift.placedLift P.vacuumTorusLift.cap P.thom
        P.vacuumTorusLift.numPairs).val.collapse = 0) := by
  obtain ⟨hcancel, hret, hapEq, hrefl, htorPath, htorH2⟩ :=
    master_collared_aperture_and_torus_lift_certificate
      P.collaredTransport P.apertureSubstitution P.vacuumTorusLift
  obtain ⟨⟨hdvd, _, hbal⟩, hstrip, hpole, hlead, hgen, _⟩ :=
    master_positive_width_reconnection_and_leading_certificate
      P.thomSweepWidth.sweep P.thomSweepWidth.presentation
      P.thomSweepWidth.cutIdx P.thomSweepWidth.colorIdx
      P.thomSweepWidth.identityBand P.thomSweepWidth.widthPos hred
  have hthick :
      Strict.LowerWidth.thick
        (P.thomSweepWidth.sweep.perfectPage.generators P.sweepFace
          P.thomSweepWidth.presentation P.thomSweepWidth.cutIdx P.thomSweepWidth.colorIdx)
        (P.thomSweepWidth.sweep.perfectPage.obj
          (P.faceTheory.obj (P.sweepFace.link P.supportedReconnection.replacement))) := by
    have hlf := (P.supportedReconnection.reconnection_certificate).1
    rw [P.reconnection_source_eq, P.reconnection_cut_eq, P.reconnection_color_eq] at hlf
    exact Strict.LowerWidth.le_thick _ _ ⟨P.supportedReconnection.replacement, hlf, rfl⟩
  exact ⟨hcancel, hret, hapEq, hthick, ⟨hdvd, hbal, hpole, hlead⟩, hstrip,
    hrefl, htorPath, htorH2⟩

end CutGeometryReconnectionWidthPackage

end MasterAssembly

end ExoticS4.Lib.Gluing.CutGeometryReconnectionWidthAssembly
