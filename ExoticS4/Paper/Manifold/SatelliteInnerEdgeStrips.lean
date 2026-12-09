import ExoticS4.Paper.Manifold.SatelliteIntrinsicFaces
import TauCeti.Geometry.Manifold.Boundary.SmoothMap

/-!
# Smooth unfolded strips along the four inner satellite edges

The signed coordinate is inward height minus outward radial excess. Its negative
half lies on the end pants and its positive half on the straight wall, with the
original physical meridian angle on both halves.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff unitInterval NNReal

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
open AnnulusEndpoint

/-- Signed native depth in a strip crossing an inner cuff edge. -/
def innerEdgeDepths : Opens ℝ := ⟨Ioo (-(1/8)) (1/8),isOpen_Ioo⟩

private abbrev Strip := Circle × innerEdgeDepths
private abbrev StripModel := (𝓡 1).prod 𝓘(ℝ)
open private InnerCorner.wallHeight InnerCorner.radialPoint InnerCorner.radialBlock_embedding
  from ExoticS4.Paper.Manifold.SatelliteInnerCorner

private def block (q : Strip) : InnerCorner.Block :=
  (q.1, ⟨8*max (-q.2.val) 0,by
    constructor
    · positivity
    · rcases q.2.property with ⟨ha,hb⟩
      rcases le_total q.2.val 0 with h|h
      · rw [max_eq_left (neg_nonneg.mpr h)]; linarith
      · rw [max_eq_right (neg_nonpos.mpr h)]; norm_num⟩,
    ⟨max q.2.val 0,le_max_right _ _,max_le (by linarith [q.2.property.2]) zero_le_one⟩)

private theorem depth_block (q : Strip) : InnerCorner.depth (block q) = max (-q.2.val) 0 := by
  change 8 * _ / 8 = _
  ring

open private corner_zero from ExoticS4.Paper.Manifold.SatelliteIntrinsicBoundary

private def native (p : ℕ) (hp : Odd p) (b u : Bool) (q : Strip) : Bar p hp :=
  InnerCorner.radialBlock p hp b u (block q)

private theorem plane_block (q : Strip) :
    InnerCorner.plane (InnerCorner.depth (block q),((block q).2.2:ℝ)) = (q.2.val,0) := by
  rw [depth_block]
  change InnerCorner.plane (max (-q.2.val) 0,max q.2.val 0) = _
  apply Prod.ext
  · rw [InnerCorner.plane_apply]
    change -(max (-q.2.val) 0) - -(max q.2.val 0) = _
    rcases le_total q.2.val 0 with h|h
    · rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h]; ring
    · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h]; ring
  · apply (InnerCorner.plane_boundary _ _ (le_max_right _ _) (le_max_right _ _)).mpr
    rcases le_total q.2.val 0 with h|h
    · exact Or.inr (max_eq_right h)
    · exact Or.inl (max_eq_right (neg_nonpos.mpr h))

private def value (q : Strip) : CornerSpace := ((q.1,q.2.val),0)

private theorem chart_formula (p : ℕ) (hp : Odd p) (b u : Bool) (q : Strip) :
    native p hp b u q ∈ (InnerCorner.chart p hp b u).source ∧
    smoothCornerCoordinates (InnerCorner.chart p hp b u (native p hp b u q)) = value q := by
  have h := InnerCorner.chart_radialBlock p hp b u (block q) (by
    rw [depth_block,max_lt_iff]; exact ⟨by linarith [q.2.property.1],by norm_num⟩) (by
    change max q.2.val 0 < 1/4; exact max_lt (by linarith [q.2.property.2]) (by norm_num))
  refine ⟨h.1,?_⟩
  have he := h.2.trans (congrArg (fun z : ℝ × ℝ ↦ ((block q).1,z)) (plane_block q))
  have ha := congrArg (fun z : Circle × ℝ × ℝ ↦ z.1) he
  have ht := congrArg (fun z : Circle × ℝ × ℝ ↦ z.2.1) he
  have h0 := congrArg (fun z : Circle × ℝ × ℝ ↦ z.2.2) he
  apply Prod.ext (Prod.ext ha ht)
  change EuclideanHalfSpace.normalRay _ = 0
  rw [show (((InnerCorner.chart p hp b u (native p hp b u q)).2.2 : ℝ)) = 0 from h0,EuclideanHalfSpace.normalRay_zero]

private theorem native_cont (p : ℕ) (hp : Odd p) (b u : Bool) : Continuous (native p hp b u) := by
  apply (InnerCorner.radialBlock_embedding p hp b u).continuous.comp
  unfold block
  fun_prop

/-- The selected inner edge of the compact satellite boundary, with its meridian
angle held fixed as the signed coordinate crosses from the end face to the wall. -/
def innerEdgeStrip (p : ℕ) (hp : Odd p) (b u : Bool) (q : Circle × innerEdgeDepths) :
    (𝓡∂ 3).boundary (Bar p hp) :=
  ⟨native p hp b u q,by
    change (𝓡∂ 3).IsBoundaryPoint (native p hp b u q)
    rw [(inner_local p hp b u (chart_formula p hp b u q).1).isBoundaryPoint_iff (by simp)]
    rw [(chart_formula p hp b u q).2]
    exact (corner_zero _).mpr rfl⟩

/-- In the actual bar the signed strip has radius `1/4 + max (-t) 0` about the
chosen hole and inward height `max t 0` from the chosen end. -/
theorem innerEdgeStrip_native (p : ℕ) (hp : Odd p) (b u : Bool) (q : Circle × innerEdgeDepths) :
    ∃ a : Pants × I, (innerEdgeStrip p hp b u q).val = fromPants p hp a ∧
      (a.1 : ℂ) = InnerCorner.holeCenter b + ((1/4 + max (-q.2.val) 0 : ℝ) : ℂ) * (q.1 : ℂ) ∧
      (a.2 : ℝ) = if u then 1 - max q.2.val 0 else max q.2.val 0 := by
  refine ⟨(InnerCorner.radialPoint b (block q),InnerCorner.wallHeight u (block q).2.2),rfl,?_,?_⟩
  · change InnerCorner.holeCenter b + ((1/4 + InnerCorner.depth (block q) : ℝ) : ℂ) * (q.1:ℂ) = _
    rw [depth_block]
  · cases u <;> rfl

/-- Height zero is the specified physical inner circle with its original angle. -/
theorem innerEdgeStrip_zero (p : ℕ) (hp : Odd p) (b u : Bool) (z : Circle) :
    (innerEdgeStrip p hp b u (z,⟨0,by constructor <;> norm_num⟩)).val =
      fromPants p hp (InnerCorner.cuff b z,endpointHeight u) := by
  obtain ⟨a,ha,hr,ht⟩ := innerEdgeStrip_native p hp b u (z,⟨0,by constructor <;> norm_num⟩)
  rw [ha]
  apply congrArg (fromPants p hp)
  apply Prod.ext
  · apply Subtype.ext
    rw [InnerCorner.cuff_coe]
    simpa using hr
  · apply Subtype.ext
    cases u <;> simpa [endpointHeight] using ht

/-- The positive half travels straight up the selected physical puncture wall. -/
theorem innerEdgeStrip_wall (p : ℕ) (hp : Odd p) (b u : Bool) (q : Circle × innerEdgeDepths) (hq : 0 ≤ q.2.val) :
    (innerEdgeStrip p hp b u q).val =
      fromPants p hp (InnerCorner.cuff b q.1,
        ⟨if u then 1 - q.2.val else q.2.val,by split <;> constructor <;> linarith [q.2.property.2]⟩) := by
  obtain ⟨a,ha,hr,ht⟩ := innerEdgeStrip_native p hp b u q
  rw [ha]
  apply congrArg (fromPants p hp)
  apply Prod.ext
  · apply Subtype.ext
    rw [InnerCorner.cuff_coe]
    simpa [max_eq_right (neg_nonpos.mpr hq)] using hr
  · apply Subtype.ext
    cases u <;> simpa [max_eq_left hq] using ht

open private InnerCorner.radial_norm from ExoticS4.Paper.Manifold.SatelliteInnerCorner

/-- On the negative half, the original end-pants chart has the explicit
outward radial coordinate about the selected hole. -/
theorem innerEdgeStrip_endFace (p : ℕ) (hp : Odd p) (b u : Bool) (q : Circle × innerEdgeDepths) (hq : q.2.val < 0) :
    ∃ z : endFace, innerEdgeStrip p hp b u q = endFaceMap p hp u z ∧
      z.val = InnerCorner.holeCenter b + ((1/4 - q.2.val : ℝ) : ℂ) * (q.1 : ℂ) := by
  let v : ℂ := ((1/4 - q.2.val : ℝ) : ℂ) * (q.1 : ℂ)
  have hv : ‖v‖ = 1/4 - q.2.val := by
    simpa [v,sub_eq_add_neg] using InnerCorner.radial_norm q.1 (neg_nonneg.mpr hq.le)
  have hr : -(1/8) < q.2.val := q.2.property.1
  have hz : InnerCorner.holeCenter b + v ∈ endFace := by
    change 1/4 < ‖_‖ ∧ 1/4 < ‖_ - 1‖ ∧ ‖_‖ < 2
    cases b
    · simp only [InnerCorner.holeCenter,Bool.false_eq_true,ite_false,zero_add]
      have h := norm_sub_norm_le (1 : ℂ) v
      rw [norm_one,norm_sub_rev (1 : ℂ) v] at h
      exact ⟨by linarith,by linarith,by linarith⟩
    · simp only [InnerCorner.holeCenter,ite_true,add_sub_cancel_left]
      have h := norm_sub_norm_le (1 : ℂ) (-v)
      have h' := norm_add_le (1 : ℂ) v
      simp only [norm_one,norm_neg,sub_neg_eq_add] at h h'
      exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨⟨_,hz⟩,?_,rfl⟩
  obtain ⟨a,ha,ha₁,ha₂⟩ := innerEdgeStrip_native p hp b u q
  apply Subtype.ext
  refine ha.trans (congrArg (fromPants p hp) (Prod.ext ?_ ?_))
  · apply Subtype.ext
    change (a.1 : ℂ) = InnerCorner.holeCenter b + v
    simpa [v,sub_eq_add_neg,max_eq_left (neg_nonneg.mpr hq.le)] using ha₁
  · apply Subtype.ext
    cases u <;> simpa [endpointHeight,max_eq_right hq.le] using ha₂

/-- The selected Bar atlas in the successor dimension of the induced boundary. -/
local instance stripBarCharts (p : ℕ) (hp : Odd p) : ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) := barChartedSpace p hp
/-- Smoothness for the selected compact bar atlas. -/
local instance stripBarManifold (p : ℕ) (hp : Odd p) : IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) := barIsManifold p hp
/-- The induced intrinsic boundary manifold. -/
local instance stripBoundaryManifold (p : ℕ) (hp : Odd p) : IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private theorem innerEdgeStrip_smooth (p : ℕ) (hp : Odd p) (b u : Bool) :
    ContMDiff StripModel (𝓡 2) ∞ (innerEdgeStrip p hp b u) := by
  apply contMDiff_iff_comp_subtypeVal_boundary.mpr
  intro q
  apply ((inner_local p hp b u (chart_formula p hp b u q).1).comp_contMDiffAt_iff (native_cont p hp b u).continuousAt).mp
  have H : ContMDiff StripModel CornerModel ∞ value :=
    (contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd)).prodMk contMDiff_const
  exact (H.congr fun x ↦ (chart_formula p hp b u x).2).contMDiffAt

private def read (p : ℕ) (hp : Odd p) (b u : Bool) (z : (𝓡∂ 3).boundary (Bar p hp)) : Circle × ℝ :=
  (smoothCornerCoordinates (InnerCorner.chart p hp b u z.val)).1

private theorem read_strip (p : ℕ) (hp : Odd p) (b u : Bool) (q : Strip) :
    read p hp b u (innerEdgeStrip p hp b u q) = (q.1,q.2.val) :=
  congrArg Prod.fst (chart_formula p hp b u q).2

/-- Across the edge, including the native corner circle, the original meridian
angle and signed depth give smooth local coordinates on the intrinsic boundary. -/
theorem innerEdgeStrip_local (p : ℕ) (hp : Odd p) (b u : Bool) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (innerEdgeStrip p hp b u) := by
  let f := innerEdgeStrip p hp b u
  let g := read p hp b u
  let h := Prod.map (id : Circle → Circle) (Subtype.val : innerEdgeDepths → ℝ)
  have hh : IsLocalDiffeomorph StripModel StripModel ∞ h :=
    (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap (isLocalDiffeomorph_subtype_val (U := innerEdgeDepths))
  have hgf : g ∘ f = h := funext (read_strip p hp b u)
  intro q
  have hd : ContMDiffAt (𝓡 2) StripModel ∞ g (f q) := by
    have H := (inner_local p hp b u (chart_formula p hp b u q).1).contMDiffAt
    have H' := H.comp (f q) (f := (Subtype.val : (𝓡∂ 3).boundary (Bar p hp) → Bar p hp))
      (isImmersion_subtypeVal_boundary (n := 2) (k := ∞) (Bar p hp)).contMDiff.contMDiffAt
    exact contMDiffAt_fst.comp (f q) H'
  apply isLocalDiffeomorphAt_of_injective_mfderiv (innerEdgeStrip_smooth p hp b u).contMDiffOn isOpen_univ
    (mem_univ q) BoundarylessManifold.isInteriorPoint (by simp) _ (by simp)
  have hc := mfderiv_comp q (hd.mdifferentiableAt (by simp)) ((innerEdgeStrip_smooth p hp b u q).mdifferentiableAt (by simp))
  change mfderiv StripModel StripModel (g ∘ f) q = _ at hc
  rw [hgf] at hc
  intro v w he
  apply ((hh q).isInvertible_mfderiv (by simp)).injective
  rw [hc]
  exact congrArg (mfderiv (𝓡 2) StripModel g (f q)) he

/-- The circular band swept out on the actual intrinsic satellite boundary. -/
def innerEdgeRegion (p : ℕ) (hp : Odd p) (b u : Bool) : Opens ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  ⟨range (innerEdgeStrip p hp b u),(innerEdgeStrip_local p hp b u).isOpenMap.isOpen_range⟩

/-- Different choices of puncture or end have disjoint unfolded bands. -/
theorem innerEdgeRegions_disjoint (p : ℕ) (hp : Odd p) {i j : Bool × Bool} (hij : i ≠ j) :
    Disjoint (innerEdgeRegion p hp i.1 i.2 : Set ((𝓡∂ 3).boundary (Bar p hp))) (innerEdgeRegion p hp j.1 j.2 : Set ((𝓡∂ 3).boundary (Bar p hp))) := by
  apply disjoint_left.mpr
  rintro x ⟨q,rfl⟩ ⟨r,hr⟩
  have he : native p hp j.1 j.2 r = native p hp i.1 i.2 q := congrArg Subtype.val hr
  exact disjoint_left.mp (InnerCorner.disjoint_chart_sources p hp hij)
    (chart_formula p hp i.1 i.2 q).1 (he ▸ (chart_formula p hp j.1 j.2 r).1)

/-- The original angular and signed coordinates on the entire edge band. -/
def innerEdgeDiffeomorph (p : ℕ) (hp : Odd p) (b u : Bool) :
    (Circle × innerEdgeDepths) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ),𝓡 2⟯ innerEdgeRegion p hp b u := by
  let F := innerEdgeStrip p hp b u
  let g (x : Strip) : innerEdgeRegion p hp b u := ⟨F x,mem_range_self _⟩
  have hg : IsLocalDiffeomorph StripModel (𝓡 2) ∞ g := fun x ↦
    IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : innerEdgeRegion p hp b u → _)) (e := g)
      (innerEdgeStrip_local p hp b u x) (isLocalDiffeomorph_subtype_val _)
      ((innerEdgeStrip_local p hp b u).contMDiff.continuous.subtype_mk _).continuousAt
  refine hg.diffeomorphOfBijective ⟨?_,fun ⟨_,q,hq⟩ ↦ ⟨q,Subtype.ext hq⟩⟩
  intro x y he
  have h := (read_strip p hp b u x).symm.trans ((congrArg (read p hp b u) (congrArg Subtype.val he)).trans (read_strip p hp b u y))
  exact Prod.ext (congrArg (fun z : Circle × ℝ ↦ z.1) h) (Subtype.ext (congrArg (fun z : Circle × ℝ ↦ z.2) h))

/-- The band diffeomorphism is the original point of the physical edge strip. -/
theorem innerEdgeDiffeomorph_apply (p : ℕ) (hp : Odd p) (b u : Bool) (q : Circle × innerEdgeDepths) :
    (innerEdgeDiffeomorph p hp b u q).val = innerEdgeStrip p hp b u q := rfl

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BarAtlas
