import ExoticS4.Paper.Manifold.PlanarHandlebodyGapCuffWords
import ExoticS4.Paper.Manifold.PlanarHandlebodyGapCutIncidence
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality

/-! # Integral homology classes of the real-gap collar circles

The degree-one Hurewicz isomorphism compares the actual curves in the solid
with the gap basis. We retain all vertex coordinates, including the reference
coordinate determined by the condition that the coordinates sum to zero
(X 1489–1496).
-/

open TauCeti TauCeti.HurewiczOne Topology
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

private def vertexUnit {n : ℕ} (v : Pants.Vertex n) : Pants.Vertex n → ℤ :=
  fun w ↦ if w = v then 1 else 0

/-- The integral endpoint difference for an ordered cuff (X 1493–1496). -/
def cuffEndpointDifference {n : ℕ} (e : Pants.Edge n) : Pants.Vertex n → ℤ :=
  vertexUnit (Pants.edge e).1 - vertexUnit (Pants.edge e).2

private theorem edge_endpoints_distinct {n : ℕ} (e : Pants.Edge n) :
    (Pants.edge e).1 ≠ (Pants.edge e).2 := by
  intro h
  simpa [gapEdgePair, h] using gapEdgePair_lt e

/-- Every cuff has a nonzero integral class in the solid (X 1493–1496). -/
theorem cuffEndpointDifference_ne_zero {n : ℕ} (e : Pants.Edge n) :
    cuffEndpointDifference e ≠ 0 := by
  intro h
  simpa [cuffEndpointDifference, vertexUnit, edge_endpoints_distinct e] using
    congrFun h (Pants.edge e).1

private theorem cuffEndpointDifference_apply_ne_zero_iff {n : ℕ} (e : Pants.Edge n)
    (v : Pants.Vertex n) :
    cuffEndpointDifference e v ≠ 0 ↔ v ∈ Pants.edgeVertices e := by
  by_cases h₁ : v = (Pants.edge e).1
  · subst v
    simp [cuffEndpointDifference, vertexUnit, Pants.edgeVertices, edge_endpoints_distinct e]
  by_cases h₂ : v = (Pants.edge e).2
  · simp [cuffEndpointDifference, vertexUnit, Pants.edgeVertices, h₂,
      (edge_endpoints_distinct e).symm]
  · simp [cuffEndpointDifference, vertexUnit, Pants.edgeVertices, h₁, h₂]

/-- Equality of two cuff classes up to sign forces the same unoriented cuff,
by comparing the support of the restored vertex coordinates (X 1493–1496). -/
theorem eq_of_cuffEndpointDifference_eq_or_eq_neg {n : ℕ} {e f : Pants.Edge n}
    (he : cuffEndpointDifference e = cuffEndpointDifference f ∨
      cuffEndpointDifference e = -cuffEndpointDifference f) : e = f := by
  apply Pants.edgeVertices_injective n
  ext v
  rw [← cuffEndpointDifference_apply_ne_zero_iff, ← cuffEndpointDifference_apply_ne_zero_iff]
  rcases he with he | he
  · rw [he]
  · simp [he]

private theorem directedTriangle {n : ℕ} {a b c d e f : Pants.Vertex n}
    (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
    (h : (vertexUnit a - vertexUnit b) + (vertexUnit c - vertexUnit d) +
      (vertexUnit e - vertexUnit f) = 0) :
    (b = c ∧ d = e ∧ f = a) ∨ (b = e ∧ f = c ∧ d = a) := by
  have hb : b = c ∨ b = e := by
    by_contra! hbad
    have hval := congrFun h b
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, vertexUnit, hab.symm, hbad.1, hbad.2,
      ite_false, ite_true] at hval
    split_ifs at hval <;> omega
  rcases hb with rfl | rfl
  · left
    have he : d = e := by
      by_contra hde
      have hv := congrFun h e
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, vertexUnit, Ne.symm hde, hef,
        ite_false, ite_true] at hv
      split_ifs at hv <;> omega
    subst d
    refine ⟨rfl, rfl, ?_⟩
    by_contra hfa
    have hv := congrFun h a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, vertexUnit, hab, (Ne.symm hfa), ite_false,
      ite_true] at hv
    split_ifs at hv <;> omega
  · right
    have hc : f = c := by
      by_contra hfc
      have hv := congrFun h c
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, vertexUnit, hcd, Ne.symm hfc,
        ite_false, ite_true] at hv
      split_ifs at hv <;> omega
    subst f
    refine ⟨rfl, rfl, ?_⟩
    by_contra hda
    have hv := congrFun h a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, vertexUnit, hab, (Ne.symm hda), ite_false,
      ite_true] at hv
    split_ifs at hv <;> omega

private def signedEndpoints {n : ℕ} (e : Pants.Edge n) (s : ℤ) :
    Pants.Vertex n × Pants.Vertex n :=
  if s = 1 then Pants.edge e else (Pants.edge e).swap

private theorem signedEndpoints_ne {n : ℕ} (e : Pants.Edge n) (s : ℤ) :
    (signedEndpoints e s).1 ≠ (signedEndpoints e s).2 := by
  unfold signedEndpoints
  split
  · exact edge_endpoints_distinct e
  · exact (edge_endpoints_distinct e).symm

private theorem signedEndpoints_set {n : ℕ} (e : Pants.Edge n) (s : ℤ) :
    ({(signedEndpoints e s).1, (signedEndpoints e s).2} : Finset (Pants.Vertex n)) =
      Pants.edgeVertices e := by
  unfold signedEndpoints
  split <;> simp [Pants.edgeVertices, Finset.pair_comm]

private theorem signedEndpoints_difference {n : ℕ} (e : Pants.Edge n) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    vertexUnit (signedEndpoints e s).1 - vertexUnit (signedEndpoints e s).2 =
      s • cuffEndpointDifference e := by
  rcases hs with rfl | rfl
  · simp [signedEndpoints, cuffEndpointDifference]
  · norm_num [signedEndpoints, cuffEndpointDifference, neg_sub]

/-- Three signed edge differences summing to zero give the three sides of
a triangle, with three distinct vertices (X 1493–1496). -/
theorem exists_triangle_of_signed_cuff_sum {n : ℕ} (a b c : Pants.Edge n)
    (r s t : ℤ) (hr : r = 1 ∨ r = -1) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h : r • cuffEndpointDifference a + s • cuffEndpointDifference b +
      t • cuffEndpointDifference c = 0) :
    ∃ x y z : Pants.Vertex n, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ Pants.edgeVertices a = {x, y} ∧
      ((Pants.edgeVertices b = {y, z} ∧ Pants.edgeVertices c = {z, x}) ∨
        (Pants.edgeVertices c = {y, z} ∧ Pants.edgeVertices b = {z, x})) := by
  rw [← signedEndpoints_difference a hr, ← signedEndpoints_difference b hs,
    ← signedEndpoints_difference c ht] at h
  have ha := signedEndpoints_ne a r
  have hb := signedEndpoints_ne b s
  have hc := signedEndpoints_ne c t
  rw [← signedEndpoints_set a r, ← signedEndpoints_set b s, ← signedEndpoints_set c t]
  rcases directedTriangle ha hb hc h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact ⟨_, _, (signedEndpoints c t).1, ha, h₁.symm ▸ h₂ ▸ hb,
      h₃ ▸ hc, rfl, Or.inl ⟨by rw [h₁, h₂], by rw [h₃]⟩⟩
  · exact ⟨_, _, (signedEndpoints b s).1, ha, h₁.symm ▸ h₂ ▸ hc,
      h₃ ▸ hb, rfl, Or.inr ⟨by rw [h₁, h₂], by rw [h₃]⟩⟩

private def wordCoordinates (n : ℕ) :
    FreeGroup (Pants.BasisLabel n) →* Multiplicative (Pants.Vertex n → ℤ) :=
  FreeGroup.lift fun j ↦ Multiplicative.ofAdd
    (vertexUnit (Pants.basisVertex j) - vertexUnit (.inl 0))

private theorem wordCoordinates_vertexWord {n : ℕ} (v : Pants.Vertex n) :
    (wordCoordinates n (Pants.vertexWord v)).toAdd = vertexUnit v - vertexUnit (.inl 0) := by
  by_cases hv : v = .inl 0 <;> simp [Pants.vertexWord, wordCoordinates, hv, Pants.basisVertex]

private theorem wordCoordinates_cuffWord {n : ℕ} (e : Pants.Edge n) :
    (wordCoordinates n (Pants.cuffWord e)).toAdd = cuffEndpointDifference e := by
  rw [Pants.cuffWord, map_mul, map_inv]
  change (wordCoordinates n (Pants.vertexWord (Pants.edge e).1)).toAdd +
    -(wordCoordinates n (Pants.vertexWord (Pants.edge e).2)).toAdd = _
  rw [wordCoordinates_vertexWord, wordCoordinates_vertexWord]
  unfold cuffEndpointDifference
  abel

private def solidWordCoordinates (n : ℕ) :
    FundamentalGroup (Solid (Pants.genus n)) (cutBasepoint (Pants.genus n)) →*
      Multiplicative (Pants.Vertex n → ℤ) :=
  let reverse := pathGroupEquiv (X := Solid (Pants.genus n)) (x := cutBasepoint (Pants.genus n))
  (wordCoordinates n).comp ((gapFreeBasis n).symm.toMonoidHom.comp reverse.symm.toMonoidHom)

private def abelianWordCoordinates (n : ℕ) :
    Additive (Group.Abelianization (FundamentalGroup (Solid (Pants.genus n))
      (cutBasepoint (Pants.genus n)))) →+ (Pants.Vertex n → ℤ) where
  toFun a := (Group.Abelianization.lift (solidWordCoordinates n) a.toMul).toAdd
  map_zero' := map_one (Group.Abelianization.lift (solidWordCoordinates n))
  map_add' a b := map_mul (Group.Abelianization.lift (solidWordCoordinates n)) a.toMul b.toMul

/-- Coordinates on integral first homology in the cumulative gap basis, with
the reference coordinate restored (X 1493–1496). -/
def gapHomologyCoordinates (n : ℕ) :
    ((singularChains ℤ).obj (TopCat.of (Solid (Pants.genus n)))).homology 1 →+
      (Pants.Vertex n → ℤ) :=
  -(abelianWordCoordinates n).comp
    (hurewiczHomologyAddEquiv (X := TopCat.of (Solid (Pants.genus n)))
      (cutBasepoint (Pants.genus n)) (RingEquiv.refl ℤ)).symm.toAddMonoidHom

private theorem gapHomologyCoordinates_basedLoop {n : ℕ}
    {x : Solid (Pants.genus n)} (tail : Path (cutBasepoint (Pants.genus n)) x) (p : Path x x) :
    gapHomologyCoordinates n (H₁AddEquivHomology ℤ (TopCat.of (Solid (Pants.genus n)))
      (loopClass ℤ p)) =
      (wordCoordinates n ((gapFreeBasis n).symm
        (PathGroup.conjPath tail (pathClass p)))).toAdd := by
  rw [← hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of (Solid (Pants.genus n)))
    (RingEquiv.refl ℤ) p]
  have hbase := hurewiczHomologyAddEquiv_fundamentalGroupMulEquivOfPath
    (X := TopCat.of (Solid (Pants.genus n))) tail (RingEquiv.refl ℤ)
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath tail).symm
      (FundamentalGroup.fromPath (.mk p)))
  rw [MulEquiv.apply_symm_apply] at hbase
  rw [hbase]
  simp [gapHomologyCoordinates, abelianWordCoordinates, solidWordCoordinates, PathGroup.conjPath,
    pathGroupEquiv, pathClass]

/-- The integral class of the positive traversal of the parameter circle
(X 1493–1496). -/
def gapCircleHomologyGenerator : ((singularChains ℤ).obj (TopCat.of Circle)).homology 1 :=
  H₁AddEquivHomology ℤ (TopCat.of Circle) (loopClass ℤ Circle.expLoop)

/-- The circle at any depth in the original cuff collar, with the angular
parameter of the collar, included into the solid (X 1493–1496). -/
def drawingGapCollarCircle {n : ℕ} (e : Pants.Edge n) (depth : ℝ) :
    C(Circle, Solid (Pants.genus n)) :=
  ⟨fun u ↦ (drawingGapCollar e (u, depth)).val,
    continuous_subtypeVal.comp
      ((continuousOn_univ.mp ((drawingGapCollar_source e) ▸
        (drawingGapCollar e).contMDiffOn.continuousOn)).comp
          (continuous_id.prodMk continuous_const))⟩

private theorem drawingGapCollarCircle_homotopic {n : ℕ} (e : Pants.Edge n) (t : ℝ) :
    (drawingGapCollarCircle e 0).Homotopic (drawingGapCollarCircle e t) := by
  refine ⟨{
    toFun := fun p ↦ (drawingGapCollar e (p.2, (p.1 : ℝ) * t)).val
    continuous_toFun := ?_
    map_zero_left := fun u ↦ by simp [drawingGapCollarCircle]
    map_one_left := fun u ↦ by simp [drawingGapCollarCircle] }⟩
  exact continuous_subtypeVal.comp
    ((continuousOn_univ.mp ((drawingGapCollar_source e) ▸
      (drawingGapCollar e).contMDiffOn.continuousOn)).comp
        (continuous_snd.prodMk ((continuous_subtypeVal.comp continuous_fst).mul continuous_const)))

private theorem orientedDrawingGapCuff_homology {n : ℕ} (e : Pants.Edge n) :
    gapHomologyCoordinates n
      (H₁AddEquivHomology ℤ (TopCat.of (Solid (Pants.genus n)))
        (loopClass ℤ ((Circle.expLoop.map (orientedDrawingGapCuff e).continuous).map
          continuous_subtypeVal))) = cuffEndpointDifference e := by
  rw [gapHomologyCoordinates_basedLoop (orientedDrawingGapTail e), orientedDrawingGapCuff_word,
    MulEquiv.symm_apply_apply, wordCoordinates_cuffWord]

private theorem loopClass_reverse {X : TopCat} {x : X} (p : Path x x) :
    loopClass ℤ p.symm = -loopClass ℤ p := by
  have h := map_inv (hurewicz₁ ℤ X x) (FundamentalGroup.fromPath (.mk p))
  change hurewicz₁ ℤ X x (FundamentalGroup.fromPath (.mk p.symm)) =
    (hurewicz₁ ℤ X x (FundamentalGroup.fromPath (.mk p)))⁻¹ at h
  rw [hurewicz₁_mk, hurewicz₁_mk] at h
  exact congrArg Multiplicative.toAdd h

/-- Each actual collar end has the integral cuff class with the sign
comparing the collar angle with the ordered edge (X 1493–1496). -/
theorem drawingGapCollarCircle_homology {n : ℕ} (e : Pants.Edge n) (t : ℝ) :
    gapHomologyCoordinates n
      (ContinuousMap.singularHomologyMap ℤ 1 (drawingGapCollarCircle e t)
        gapCircleHomologyGenerator) =
      if drawingGapCuffReversed e then -cuffEndpointDifference e else cuffEndpointDifference e := by
  rw [← ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 1
    (drawingGapCollarCircle_homotopic e t), gapCircleHomologyGenerator,
    ContinuousMap.singularHomologyMap_loopClass]
  have h := orientedDrawingGapCuff_homology e
  split_ifs with he
  · have hp : loopClass (X := TopCat.of (Solid (Pants.genus n))) ℤ
        ((Circle.expLoop.map (orientedDrawingGapCuff e).continuous).map continuous_subtypeVal) =
        loopClass ℤ ((Circle.expLoop.map (drawingGapCollarCircle e 0).continuous).symm) := by
      apply loopClass_eq_of_apply_eq
      intro u
      change (drawingGapCuff e (if drawingGapCuffReversed e then (Circle.expLoop u)⁻¹
        else Circle.expLoop u)).val = (drawingGapCollar e (Circle.expLoop.symm u, 0)).val
      rw [he, ite_eq_left rfl, drawingGapCollar_zero, StandardMarking.expLoop_reverse]
    rw [hp, loopClass_reverse, map_neg, map_neg] at h
    rw [← h, neg_neg]
  · have hp : loopClass (X := TopCat.of (Solid (Pants.genus n))) ℤ
        ((Circle.expLoop.map (orientedDrawingGapCuff e).continuous).map continuous_subtypeVal) =
        loopClass ℤ (Circle.expLoop.map (drawingGapCollarCircle e 0).continuous) := by
      apply loopClass_eq_of_apply_eq
      intro u
      change (drawingGapCuff e (if drawingGapCuffReversed e then (Circle.expLoop u)⁻¹
        else Circle.expLoop u)).val = (drawingGapCollar e (Circle.expLoop u, 0)).val
      rw [ite_eq_right he, drawingGapCollar_zero]
    rwa [hp] at h

end ExoticS4.KnotBar.PlanarHandlebody
