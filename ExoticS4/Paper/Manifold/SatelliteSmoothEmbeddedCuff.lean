import ExoticS4.Paper.Manifold.SatelliteCuffChartCover
import ExoticS4.Paper.Manifold.SatelliteIntrinsicOuterStrips
import ExoticS4.Paper.Manifold.SatelliteIntrinsicSelfCollars
import TauCeti.Geometry.Manifold.LinearSlice
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# The external cuff is smoothly embedded in the intrinsic satellite boundary

A straight segment in a smooth ambient chart is an open arc of the marked circle
by invariance of domain. Shrinking the ambient chart gives the local slices for
the induced smooth one-manifold structure on the physical cuff.
-/

open TauCeti Set Topology TopologicalSpace Manifold Filter Function
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding
open BarAtlas AnnulusEndpoint DrilledTube SeparatingSlit

private abbrev Plane := 𝓘(ℝ,ℝ × ℝ)
private abbrev axis : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ ({0} : Set ℝ)

section Local
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {S : Set M}

private def HasArcAt (S : Set M) (x : M) : Prop :=
  ∃ (e : PartialDiffeomorph Plane (𝓡 2) (ℝ × ℝ) M ∞) (t : ℝ),
    (t,0) ∈ e.source ∧ e (t,0) = x ∧ ∀ᶠ u in 𝓝 t, e (u,0) ∈ S

omit [IsManifold (𝓡 2) ∞ M] in
private theorem hasArcAt_of_open (U : Opens (ℝ × ℝ)) (F : U → M) {t : ℝ} (ht : (t,0) ∈ U)
    (hF : IsLocalDiffeomorphAt Plane (𝓡 2) ∞ F ⟨(t,0),ht⟩)
    (hS : ∀ u (hu : (u,0) ∈ U), F ⟨(u,0),hu⟩ ∈ S) : HasArcAt S (F ⟨(t,0),ht⟩) := by
  let a : U := ⟨(t,0),ht⟩
  let d := isLocalDiffeomorph_subtype_val («I» := Plane) (n := ∞) a
  let i := d.localInverse
  have ha : i (t,0) = a := d.localInverse_left_inv d.localInverse_mem_target
  have hi : (t,0) ∈ i.source := d.localInverse_mem_source
  have hil : IsLocalDiffeomorphAt Plane Plane ∞ i (t,0) := ⟨i,hi,Set.eqOn_refl _ _⟩
  have hFi : IsLocalDiffeomorphAt Plane (𝓡 2) ∞ F (i (t,0)) := ha.symm ▸ hF
  have h := hil.comp (hg := hFi)
  obtain ⟨e,he,hg⟩ := h
  refine ⟨e,t,he,(hg he).symm.trans (congrArg F ha),?_⟩
  have h₁ : ∀ᶠ u in 𝓝 t, (u,0) ∈ i.source := (i.open_source.preimage
    (continuous_id.prodMk continuous_const)).mem_nhds hi
  have h₂ : ∀ᶠ u in 𝓝 t, (u,0) ∈ e.source := (e.open_source.preimage
    (continuous_id.prodMk continuous_const)).mem_nhds he
  filter_upwards [h₁,h₂] with u hu heu
  rw [← hg heu]
  have hv : (i (u,0)).val = (u,0) := d.localInverse_right_inv hu
  have hU : (u,0) ∈ U := hv ▸ (i (u,0)).property
  change F (i (u,0)) ∈ S
  rw [show i (u,0) = ⟨(u,0),hU⟩ from Subtype.ext hv]
  exact hS u hU

omit [IsManifold (𝓡 2) ∞ M] in
private theorem slice_at (c : S ≃ₜ Circle) {x : M} (h : HasArcAt S x) :
    ∃ d : OpenPartialHomeomorph M (ℝ × ℝ), x ∈ d.source ∧ IsSliceChart d axis S ∧
      ContMDiffOn (𝓡 2) Plane ∞ d d.source ∧ ContMDiffOn Plane (𝓡 2) ∞ d.symm d.target := by
  obtain ⟨e,t,he,rfl,ht⟩ := h
  let f := e.toOpenPartialHomeomorph
  have hh : ∀ᶠ u : ℝ in 𝓝 t, (u,0) ∈ e.source :=
    (e.open_source.preimage (continuous_id.prodMk continuous_const)).mem_nhds he
  obtain ⟨V,hV,hvo,htV⟩ := mem_nhds_iff.mp (hh.and ht)
  let O : Opens ℝ := ⟨V,hvo⟩
  let a (u : O) : S := ⟨e (u.val,0),(hV u.property).2⟩
  have hcont : Continuous a := Continuous.subtype_mk ((f.continuousOn).comp_continuous
    (continuous_subtypeVal.prodMk continuous_const) (fun u ↦ (hV u.property).1)) _
  have hinj : Injective a := fun u v huv ↦ Subtype.ext (congrArg Prod.fst
    (f.injOn (hV u.property).1 (hV v.property).1 (congrArg Subtype.val huv)))
  have hopen : IsOpenEmbedding (c ∘ a) := (c.continuous.comp hcont).isOpenEmbedding_of_injective
    (c.injective.comp hinj) (show Module.finrank ℝ ℝ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) by simp)
  have hoa : IsOpen (range a) := by
    have H := hopen.isOpen_range.preimage c.continuous
    rwa [range_comp,c.injective.preimage_image] at H
  obtain ⟨A,hA,hAv⟩ := isOpen_induced_iff.mp hoa
  let g := f.restrOpen (V ×ˢ (univ : Set ℝ)) (hvo.prod isOpen_univ)
  let d := g.symm.restrOpen A hA
  have hgt : (t,0) ∈ g.source := ⟨he,htV,mem_univ _⟩
  have hA0 : e (t,0) ∈ A := by
    have ht' : a ⟨t,htV⟩ ∈ (Subtype.val : S → M) ⁻¹' A := hAv ▸ mem_range_self _
    exact ht'
  refine ⟨d,⟨g.map_source hgt,hA0⟩,?_,?_,?_⟩
  · apply isSliceChart_iff.mpr
    intro z hz
    have hzg : z ∈ g.target := hz.1
    have hzs := g.map_target hzg
    change z ∈ S ↔ g.symm z ∈ axis
    constructor
    · intro hS
      have hR : (⟨z,hS⟩ : S) ∈ range a := hAv ▸ hz.2
      obtain ⟨u,hu⟩ := hR
      have hid : g (u.val,0) = z := congrArg Subtype.val hu
      have hu' : (u.val,0) ∈ g.source := ⟨(hV u.property).1,u.property,mem_univ _⟩
      rw [←hid,g.left_inv hu']
      exact ⟨mem_univ _,rfl⟩
    · rintro ⟨-,hv⟩
      have heq : ((g.symm z).1,0) = g.symm z := Prod.ext rfl (show 0 = (g.symm z).2 from hv.symm)
      have hm := (hV hzs.2.1).2
      change g ((g.symm z).1,0) ∈ S at hm
      rwa [heq,g.right_inv hzg] at hm
  · exact e.contMDiffOn_invFun.mono fun z hz ↦ hz.1.1
  · exact e.contMDiffOn_toFun.mono fun z hz ↦ hz.1.1

private theorem smooth_curve_of_arcs (c : S ≃ₜ Circle) (h : ∀ x : S, HasArcAt S x.val) :
    ∃ C : ChartedSpace ℝ S, letI := C
      IsManifold 𝓘(ℝ) ∞ S ∧ IsSmoothEmbedding 𝓘(ℝ) (𝓡 2) ∞ (Subtype.val : S → M) := by
  choose e he hs hf hi using fun x : S ↦ slice_at c (h x)
  refine ⟨linearSliceChartedSpace e hs he,?_,?_⟩
  · exact isManifold_linearSliceChartedSpace e hs
      (fun x z hz ↦ (hf x z hz).contMDiffAt ((e x).open_source.mem_nhds hz))
      (fun x z hz ↦ (hi x z hz).contMDiffAt ((e x).open_target.mem_nhds hz)) he
  · exact isSmoothEmbedding_subtypeVal_linearSliceChartedSpace e hs
      (fun _ ↦ ContinuousLinearEquiv.ofFinrankEq (by simp)) hf hi he

end Local

/-- The subset of the intrinsic boundary carrying the rounded physical meridian. -/
def smoothCuffSet (p : ℕ) (hp : Odd p) (n : ℤ) : Set ((𝓡∂ 3).boundary (Bar p hp)) :=
  {z | physicalBar p hp z.val ∈ range (roundedCuff p hp n 1)}

private def cuffCircle (p : ℕ) (hp : Odd p) (n : ℤ) : smoothCuffSet p hp n ≃ₜ Circle := by
  let d := physicalBoundary p hp
  let i (k : Circle) := d.symm (physicalAmbient p hp n 1 ((perimeter p hp n).toCircle k))
  have hi : Continuous i := d.symm.continuous.comp ((physicalAmbient p hp n 1).continuous.comp (perimeter p hp n).toCircle.continuous)
  have he (k : Circle) : physicalBar p hp (i k).val = roundedCuff p hp n 1 k :=
    congrArg Subtype.val (d.apply_symm_apply _)
  have hinj : Injective i := fun a b h ↦ (roundedCuff_closed p hp n 1).injective
    ((he a).symm.trans ((congrArg (fun z : (𝓡∂ 3).boundary (Bar p hp) ↦ physicalBar p hp z.val) h).trans (he b)))
  have hr : range i = smoothCuffSet p hp n := by
    ext z
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨k,(he k).symm⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,Subtype.ext ((physicalBar p hp).injective ((he k).trans hk))⟩
  exact ((hi.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).symm

/-- The marked physical circle parametrizes exactly the smooth cuff subset. -/
def roundedCuffHomeomorph (p : ℕ) (hp : Odd p) (n : ℤ) : Circle ≃ₜ smoothCuffSet p hp n :=
  (cuffCircle p hp n).symm

@[simp] theorem roundedCuffHomeomorph_physical (p : ℕ) (hp : Odd p) (n : ℤ) (k : Circle) :
    physicalBar p hp (roundedCuffHomeomorph p hp n k).val.val = roundedCuff p hp n 1 k :=
  congrArg Subtype.val ((physicalBoundary p hp).apply_symm_apply (physicalAmbient p hp n 1 ((perimeter p hp n).toCircle k)))

/-- The compact bar atlas in the successor dimension of the induced cuff charts. -/
local instance cuffBarCharts (p : ℕ) (hp : Odd p) : ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) :=
  barChartedSpace p hp
local instance cuffBarManifold (p : ℕ) (hp : Odd p) : IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) :=
  barIsManifold p hp
local instance cuffBoundaryManifold (p : ℕ) (hp : Odd p) : IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private def chordCoordinates : (ℝ × ℝ) ≃ₘ[ℝ] ℂ where
  toFun v := (⟨1/2+v.2,v.1⟩ : ℂ)
  invFun z := (z.im,z.re-1/2)
  left_inv v := by ext <;> simp
  right_inv z := by apply Complex.ext <;> simp
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    exact Complex.equivRealProdCLM.symm.contDiff.comp ((contDiff_const.add contDiff_snd).prodMk contDiff_fst)
  contMDiff_invFun := (Complex.imCLM.contDiff.prodMk (Complex.reCLM.contDiff.sub contDiff_const)).contMDiff

private theorem end_hasArc (p : ℕ) (hp : Odd p) (n : ℤ) (u : Bool) (q : endFace)
    (hr : ‖q.val‖ < 31/16) (hz : q.val.re = 1/2) :
    HasArcAt (smoothCuffSet p hp n) (endFaceDiffeomorph p hp u q).val := by
  let O : Opens (ℝ × ℝ) := ⟨{v | chordCoordinates v ∈ endFace ∧ ‖chordCoordinates v‖ < 31/16},
    (endFace.isOpen.preimage chordCoordinates.continuous).inter
      (isOpen_lt chordCoordinates.continuous.norm continuous_const)⟩
  let f (v : O) : endFace := ⟨chordCoordinates v.val,v.property.1⟩
  have he : chordCoordinates (q.val.im,0) = q.val := Complex.ext (by change 1/2+0 = q.val.re; rw [hz,add_zero]) rfl
  have ho : (q.val.im,0) ∈ O := by change _ ∈ endFace ∧ ‖_‖ < _; rw [he]; exact ⟨q.property,hr⟩
  let v : O := ⟨(q.val.im,0),ho⟩
  have hfv : f v = q := Subtype.ext he
  rw [← hfv]
  apply hasArcAt_of_open O (fun y ↦ (endFaceDiffeomorph p hp u (f y)).val) ho
  · have hl := (isLocalDiffeomorph_subtype_val (n := ∞) («I» := Plane) v).comp (hg := chordCoordinates.isLocalDiffeomorph _)
    have h' : IsLocalDiffeomorphAt Plane 𝓘(ℝ,ℂ) ∞ f v :=
      IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : endFace → ℂ)) hl
        (isLocalDiffeomorph_subtype_val _) ((chordCoordinates.continuous.comp continuous_subtypeVal).subtype_mk _).continuousAt
    exact h'.comp (hg := endFaceMap_local p hp u _)
  · intro t ht
    apply (endFace_mem_roundedCuff_iff p hp n 1 u _ ht.2.le).mpr
    change 1/2 + 0 = (1/2 : ℝ)
    ring

private def stripCoordinates : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) where
  toFun v := (v.2+1/2,v.1)
  invFun v := (v.2,v.1-1/2)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp
  contMDiff_toFun := ((contDiff_snd.add contDiff_const).prodMk contDiff_fst).contMDiff
  contMDiff_invFun := (contDiff_snd.prodMk (contDiff_fst.sub contDiff_const)).contMDiff

private theorem corner_hasArc (p : ℕ) (hp : Odd p) (n : ℤ) (u b : Bool) (v : Band) (hv : |v.val| < 1/8) :
    ∃ z : (𝓡∂ 3).boundary (Bar p hp), physicalBar p hp z.val = (physicalArc p hp 1 u b n (1/2) v).val ∧
      HasArcAt (smoothCuffSet p hp n) z := by
  let O : Opens (ℝ × ℝ) := ⟨stripCoordinates ⁻¹' outerStrip,outerStrip.isOpen.preimage stripCoordinates.continuous⟩
  let f (y : O) : outerStrip := ⟨stripCoordinates y.val,y.property⟩
  have ho : (v.val,0) ∈ O := by
    change 0+1/2 ∈ Ioo (1/4:ℝ) (3/4) ∧ v.val ∈ Ioo (-(1/8)) (1/8)
    exact ⟨by constructor <;> norm_num,abs_lt.mp hv⟩
  let a : O := ⟨(v.val,0),ho⟩
  refine ⟨(outerStripDiffeomorph p hp u b n (f a)).val,?_,?_⟩
  · change physicalBar p hp (arc p hp 1 u b n (0+1/2) v) = _
    rw [zero_add]
    rfl
  apply hasArcAt_of_open O (fun y ↦ (outerStripDiffeomorph p hp u b n (f y)).val) ho
  · have hl := (isLocalDiffeomorph_subtype_val (n := ∞) («I» := Plane) a).comp (hg := stripCoordinates.isLocalDiffeomorph _)
    have h' : IsLocalDiffeomorphAt Plane Plane ∞ f a :=
      IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : outerStrip → ℝ × ℝ)) hl
        (isLocalDiffeomorph_subtype_val _) ((stripCoordinates.continuous.comp continuous_subtypeVal).subtype_mk _).continuousAt
    exact h'.comp (hg := outerStripMap_local p hp u b n _)
  · intro t ht
    exact outerStripDiffeomorph_center p hp u b n (f ⟨(t,0),ht⟩) (zero_add _)

private def swapPlane : (ℝ × ℝ) ≃ₘ⟮Plane,𝓘(ℝ).prod 𝓘(ℝ)⟯ (ℝ × ℝ) where
  toEquiv := Equiv.prodComm _ _
  contMDiff_toFun := (contDiff_snd.contMDiff).prodMk contDiff_fst.contMDiff
  contMDiff_invFun := contMDiff_snd.prodMk_space contMDiff_fst

private def angleShift (b : Bool) : ℝ ≃ₘ[ℝ] ℝ where
  toFun r := r + sign b * Real.arccos ((1/2)/2)
  invFun r := r - sign b * Real.arccos ((1/2)/2)
  left_inv _ := by simp
  right_inv _ := by simp
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

private theorem wall_hasArc (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) (t : outsideHeights)
    (h₀ : 1/16 < (2*Real.pi-1)*t.val) (h₁ : 1/16 < (2*Real.pi-1)*(1-t.val)) :
    HasArcAt (smoothCuffSet p hp n) (woundOutsideFace p hp n (corePhase b (1/2),t)).val := by
  let c := 2*Real.pi-1
  let O : Opens (ℝ × ℝ) := ⟨{v | v.1 ∈ outsideHeights ∧ 1/16 < c*v.1 ∧ 1/16 < c*(1-v.1)},by
    change IsOpen (Prod.fst ⁻¹' (outsideHeights : Set ℝ) ∩
      ({v : ℝ × ℝ | 1/16 < c*v.1} ∩ {v : ℝ × ℝ | 1/16 < c*(1-v.1)}))
    exact (outsideHeights.isOpen.preimage continuous_fst).inter
      ((isOpen_lt continuous_const (show Continuous (fun v : ℝ × ℝ ↦ c*v.1) by fun_prop)).inter
        (isOpen_lt continuous_const (show Continuous (fun v : ℝ × ℝ ↦ c*(1-v.1)) by fun_prop)))⟩
  let f (z : O) : Circle × outsideHeights := (Circle.exp (angleShift b z.val.2),⟨z.val.1,z.property.1⟩)
  have ho : (t.val,0) ∈ O := ⟨t.property,h₀,h₁⟩
  let a : O := ⟨(t.val,0),ho⟩
  have he (v : ℝ) (hv : (v,0) ∈ O) : (f ⟨(v,0),hv⟩).1 = corePhase b (1/2) := by
    exact congrArg Circle.exp (zero_add (sign b * Real.arccos ((1/2)/2)))
  have hv : f a = (corePhase b (1/2),t) := Prod.ext (he _ ho) rfl
  rw [←hv]
  apply hasArcAt_of_open O (fun z ↦ (woundOutsideFace p hp n (f z)).val) ho
  · have hl : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ (fun r : ℝ ↦ Circle.exp (angleShift b r)) :=
      fun r ↦ ((angleShift b).isLocalDiffeomorph r).comp (hg := isLocalDiffeomorphAt_circleExp _)
    have hprod := hl.prodMap (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
    have hc := (((isLocalDiffeomorph_subtype_val (n := ∞) («I» := Plane) a).comp
      (hg := swapPlane.isLocalDiffeomorph _)).comp (hg := hprod _))
    let j (z : Circle × outsideHeights) := (z.1,z.2.val)
    have hj : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ)) ∞ j :=
      (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap isLocalDiffeomorph_subtype_val
    have hfc : Continuous f := ((Circle.exp.continuous.comp ((angleShift b).continuous.comp
      (continuous_snd.comp continuous_subtypeVal))).prodMk ((continuous_fst.comp continuous_subtypeVal).subtype_mk _))
    have hfl : IsLocalDiffeomorphAt Plane ((𝓡 1).prod 𝓘(ℝ)) ∞ f a :=
      IsLocalDiffeomorphAt.of_comp_left (f := j) hc (hj _) hfc.continuousAt
    exact (hfl.comp (hg := (woundOutsideFace p hp n).isLocalDiffeomorph _)).comp (hg := isLocalDiffeomorph_subtype_val _)
  · intro v hv
    exact (woundOutsideFace_mem_roundedCuff_iff p hp n 1 (f ⟨(v,0),hv⟩) hv.2.1.le hv.2.2.le).mpr ⟨b,he v hv⟩

/-- The actual rounded external cuff, with the subspace topology from the smooth boundary,
is a smooth embedded closed one-manifold. Its range retains the original marked physical circle. -/
theorem exists_isSmoothEmbedding_roundedCuff (p : ℕ) (hp : Odd p) (n : ℤ) :
    ∃ C : ChartedSpace ℝ (smoothCuffSet p hp n), letI := C
      IsManifold 𝓘(ℝ) ∞ (smoothCuffSet p hp n) ∧ IsSmoothEmbedding 𝓘(ℝ) (𝓡 2) ∞
        (Subtype.val : smoothCuffSet p hp n → (𝓡∂ 3).boundary (Bar p hp)) := by
  apply smooth_curve_of_arcs (cuffCircle p hp n)
  rintro ⟨z,hz⟩
  rcases (mem_roundedCuff_iff_onCuffChart p hp n 1 _).mp hz with
    ⟨u,q,hr,hx,he⟩ | ⟨b,t,h₀,h₁,he⟩ | ⟨u,b,v,hv,he⟩
  · have hh : (endFaceDiffeomorph p hp u q).val = z := Subtype.ext ((physicalBar p hp).injective he)
    exact hh ▸ end_hasArc p hp n u q hr hx
  · have hh : (woundOutsideFace p hp n (corePhase b (1/2),t)).val = z := Subtype.ext ((physicalBar p hp).injective he)
    exact hh ▸ wall_hasArc p hp n b t h₀ h₁
  · obtain ⟨w,hw,ha⟩ := corner_hasArc p hp n u b v hv
    exact (show w = z from Subtype.ext ((physicalBar p hp).injective (hw.trans he))) ▸ ha

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding
