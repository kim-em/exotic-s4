import ExoticS4.Paper.Manifold.SatelliteAnnulusTransition

/-!
# The four inner cuff corners of the compact satellite bar

Each puncture of the closed pants has a radial collar disjoint from the outer
attaching annulus of X (2.6), l.861–867. At the two end heights the radial
distance and inward height form a quadrant. The reflected corner coordinates
give boundary charts on the corresponding open subsets of the actual bar.
-/

open TauCeti Set Topology CategoryTheory Limits
open scoped unitInterval NNReal ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner

/-- The two deleted disks are centered at zero and one. -/
def holeCenter (right : Bool) : ℂ := if right then 1 else 0

/-- Meridian angle, normalized radial depth, and inward interval height. -/
abbrev Block := Circle × I × I

/-- Physical distance from the cuff, one eighth of the normalized radial parameter. -/
def depth (q : Block) : ℝ := (q.2.1 : ℝ)/8

private def wallHeight (upper : Bool) (t : I) : I :=
  if upper then ⟨1-(t:ℝ),by constructor <;> linarith [t.property.1,t.property.2]⟩ else t

private theorem wallHeight_involutive (upper : Bool) (t : I) :
    wallHeight upper (wallHeight upper t) = t := by
  cases upper <;> apply Subtype.ext <;> simp [wallHeight]

private theorem wallHeight_cont (upper : Bool) : Continuous (wallHeight upper) := by
  cases upper <;> unfold wallHeight <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> fun_prop

private theorem depth_bounds (q : Block) : 0 ≤ depth q ∧ depth q ≤ 1/8 := by
  unfold depth
  constructor <;> linarith [q.2.1.property.1,q.2.1.property.2]

private theorem radial_norm (θ : Circle) {s : ℝ} (hs : 0 ≤ s) :
    ‖((1/4+s : ℝ):ℂ) * (θ : ℂ)‖ = 1/4+s := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (by linarith)]

private def radialPoint (right : Bool) (q : Block) : Pants :=
  ⟨holeCenter right + ((1/4 + depth q : ℝ):ℂ) * (q.1 : ℂ),by
    let z := ((1/4+depth q : ℝ):ℂ) * (q.1 : ℂ)
    have hz : ‖z‖ = 1/4+depth q := radial_norm _ (depth_bounds q).1
    have hu : ‖z‖ ≤ 3/8 := by linarith [(depth_bounds q).2]
    have hl : 1/4 ≤ ‖z‖ := by linarith [(depth_bounds q).1]
    change 1/4 ≤ ‖holeCenter right + z‖ ∧ 1/4 ≤ ‖holeCenter right + z - 1‖ ∧ ‖holeCenter right + z‖ ≤ 2
    cases right
    · simp only [holeCenter,Bool.false_eq_true,ite_false,zero_add]
      have h := norm_sub_norm_le (1:ℂ) z
      rw [norm_one,norm_sub_rev (1:ℂ) z] at h
      exact ⟨hl,by linarith,by linarith⟩
    · simp only [holeCenter,ite_true,add_sub_cancel_left]
      have h := norm_sub_norm_le (1:ℂ) (-z)
      have h' := norm_add_le (1:ℂ) z
      simp only [norm_one,norm_neg,sub_neg_eq_add] at h h'
      exact ⟨by linarith,hl,by linarith⟩⟩

private theorem radialPoint_cont (right : Bool) : Continuous (radialPoint right) := by
  unfold radialPoint depth
  fun_prop

/-- The radial face at depth zero on the specified physical puncture circle. -/
def cuff (right : Bool) (θ : Circle) : Pants := radialPoint right (θ,0,0)

theorem cuff_coe (right : Bool) (θ : Circle) :
    (cuff right θ : ℂ) = holeCenter right + (1/4 : ℂ) * (θ : ℂ) := by
  simp [cuff,radialPoint,depth]

variable (p : ℕ) (hp : Odd p) (right upper : Bool)

/-- Physical inclusion in the pants constituent, measured from the selected end height. -/
def radialBlock (q : Block) : Bar p hp :=
  fromPants p hp (radialPoint right q,wallHeight upper q.2.2)

private theorem radialBlock_embedding : IsEmbedding (radialBlock p hp right upper) := by
  have hc : Continuous (fun q : Block ↦ (radialPoint right q,wallHeight upper q.2.2)) :=
    (radialPoint_cont _).prodMk ((wallHeight_cont _).comp (continuous_snd.comp continuous_snd))
  apply (fromPants_closed p hp).isEmbedding.comp (hc.isClosedEmbedding ?_).isEmbedding
  intro x y he
  have h := congrArg (fun z : Pants × I ↦ (z.1 : ℂ) - holeCenter right) he
  change holeCenter right + _ - holeCenter right = holeCenter right + _ - holeCenter right at h
  simp only [add_sub_cancel_left] at h
  have hn := congrArg norm h
  rw [radial_norm _ (depth_bounds x).1,radial_norm _ (depth_bounds y).1] at hn
  have hs : depth x = depth y := by linarith
  rw [← hs] at h
  have ht := congrArg (fun z : Pants × I ↦ wallHeight upper z.2) he
  change wallHeight upper (wallHeight upper x.2.2) = wallHeight upper (wallHeight upper y.2.2) at ht
  rw [wallHeight_involutive,wallHeight_involutive] at ht
  refine Prod.ext (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ?_) h))
    (Prod.ext (Subtype.ext ?_) ht)
  · linarith [(depth_bounds x).1]
  · unfold depth at hs; linarith

private def nativeRegion : Set (Pants × I) := {q | ‖(q.1 : ℂ) - holeCenter right‖ < 3/8}

/-- A physical open neighborhood of the entire inner cuff cylinder in the satellite bar. -/
def patch : Set (Bar p hp) := (fromPants p hp) '' nativeRegion right

theorem isOpen_patch : IsOpen (patch p hp right) := by
  apply TauCeti.TopCat.isOpen_image_of_isPushout (IsPushout.of_hasPushout
    (TopCat.ofHom pantsAnnulus) (TopCat.ofHom (meridionalAnnulus p hp))).flip
  · exact isOpen_lt (((continuous_subtypeVal.comp continuous_fst).sub continuous_const).norm) continuous_const
  · rintro _ h ⟨u,rfl⟩
    change ‖2*(u.1:ℂ) - holeCenter right‖ < 3/8 at h
    have hn : ‖2*(u.1:ℂ)‖ = 2 := by norm_num
    have hd := norm_sub_norm_le (2*(u.1:ℂ)) (holeCenter right)
    rw [hn] at hd
    have hc : ‖holeCenter right‖ ≤ 1 := by cases right <;> norm_num [holeCenter]
    linarith

private theorem patch_subset_range : patch p hp right ⊆ range (radialBlock p hp right upper) := by
  rintro _ ⟨⟨z,t⟩,hz,rfl⟩
  let w := (z : ℂ) - holeCenter right
  change ‖w‖ < 3/8 at hz
  have hl : 1/4 ≤ ‖w‖ := by
    cases right
    · simpa [w,holeCenter] using z.property.1
    · simpa [w,holeCenter] using z.property.2.1
  have hn : ‖w‖ ≠ 0 := by linarith
  have hC : (‖w‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  let θ : Circle := ⟨w/(‖w‖:ℂ),mem_sphere_zero_iff_norm.mpr (by simp [hn])⟩
  let b : Block := (θ,⟨8*(‖w‖-1/4),⟨by linarith,by linarith⟩⟩,wallHeight upper t)
  have he : 1/4+depth b = ‖w‖ := by dsimp [depth,b]; ring
  refine ⟨b,congrArg (fromPants p hp) (Prod.ext (Subtype.ext ?_) (wallHeight_involutive upper t))⟩
  change holeCenter right + ((1/4 + depth b : ℝ):ℂ) * (θ : ℂ) = (z : ℂ)
  rw [he]
  have hw : (‖w‖ : ℂ) * (θ : ℂ) = w := by dsimp [θ]; field_simp
  rw [hw]
  dsimp [w]; ring

/-- The diagonal corner map reflected to straighten the quadrant of the inner cuff. -/
def plane : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  ((Homeomorph.neg (ℝ × ℝ)).trans (AnnulusEndpoint.plane false)).trans
    ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ))

theorem plane_apply (u v : ℝ) :
    plane (u,v) = (-u - -v, -AnnulusCorner.flat (-u - -v) (-u + -v)) := rfl

private theorem plane_nonneg (u v : ℝ) : 0 ≤ (plane (u,v)).2 ↔ 0 ≤ u ∧ 0 ≤ v :=
  AnnulusCorner.reflected_flat_nonneg_iff u v

private theorem abs_depth_sub_height (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |v-u| = u+v ↔ u = 0 ∨ v = 0 := by
  rcases le_total u v with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor
    · exact fun he ↦ Or.inl (by linarith)
    · rintro (rfl | rfl) <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    constructor
    · exact fun he ↦ Or.inr (by linarith)
    · rintro (rfl | rfl) <;> linarith

/-- The flattened boundary is the union of the radial cuff face and the end pants face. -/
theorem plane_boundary (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (plane (u,v)).2 = 0 ↔ u = 0 ∨ v = 0 := by
  let a := -u - -v
  let h := -u + -v
  have ha : a = v-u := by dsimp [a]; ring
  have hh : h = -(u+v) := by dsimp [h]; ring
  change -AnnulusCorner.flat a h = 0 ↔ _
  rw [neg_eq_zero]
  have hb : AnnulusCorner.flat a h = 0 ↔ h = -|a| := by
    constructor
    · intro he
      have h0 : AnnulusCorner.chart (a,h) = (a,0) := Prod.ext rfl he
      have hi := AnnulusCorner.chart.symm_apply_apply (a,h)
      rw [h0,AnnulusCorner.chart_symm_boundary] at hi
      exact (congrArg Prod.snd hi).symm
    · rintro he
      have hi := AnnulusCorner.chart.apply_symm_apply (a,0)
      rw [AnnulusCorner.chart_symm_boundary] at hi
      exact he ▸ congrArg Prod.snd hi
  rw [hb,ha,hh,neg_inj,eq_comm,abs_depth_sub_height u v hu hv]

private def modelBlock (x : Block) : AnnulusEndpoint.Model :=
  (x.1,(plane (depth x,(x.2.2:ℝ))).1,
    ⟨(plane (depth x,(x.2.2:ℝ))).2,(plane_nonneg _ _).mpr ⟨(depth_bounds x).1,x.2.2.property.1⟩⟩)

private theorem modelBlock_embedding : IsEmbedding modelBlock := by
  have hc : Continuous (fun x : Block ↦ plane (depth x,(x.2.2:ℝ))) :=
    plane.continuous.comp (by unfold depth; fun_prop)
  have he : Continuous modelBlock := continuous_fst.prodMk
    ((continuous_fst.comp hc).prodMk ((continuous_snd.comp hc).subtype_mk _))
  apply (he.isClosedEmbedding ?_).isEmbedding
  intro x y heq
  have h := plane.injective (congrArg (fun q : AnnulusEndpoint.Model ↦ (q.2.1,(q.2.2 : ℝ))) heq)
  have hs : depth x = depth y := congrArg Prod.fst h
  have ht : (x.2.2 : ℝ) = y.2.2 := congrArg Prod.snd h
  refine Prod.ext (congrArg (fun q : AnnulusEndpoint.Model ↦ q.1) heq)
    (Prod.ext (Subtype.ext ?_) (Subtype.ext ht))
  unfold depth at hs; linarith

private def signed (q : AnnulusEndpoint.Model) : ℝ × ℝ := plane.symm (q.2.1,(q.2.2:ℝ))

/-- The quadrant neighborhood in the flattened model, cut off before the outer edges of the block. -/
def modelRegion : Set AnnulusEndpoint.Model := {q | (signed q).1 < 1/8 ∧ (signed q).2 < 1/4}

private theorem modelRegion_open : IsOpen modelRegion := by
  have hs : Continuous signed := plane.symm.continuous.comp
    ((continuous_fst.comp continuous_snd).prodMk (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))
  exact (isOpen_lt (continuous_fst.comp hs) continuous_const).inter
    (isOpen_lt (continuous_snd.comp hs) continuous_const)

private theorem modelRegion_subset_range : modelRegion ⊆ range modelBlock := by
  intro q hq
  let z := signed q
  have he : plane z = (q.2.1,(q.2.2:ℝ)) := plane.apply_symm_apply _
  have hn := (plane_nonneg z.1 z.2).mp (by change 0 ≤ (plane z).2; rw [he]; exact q.2.2.property)
  have hu : z.1 < 1/8 ∧ z.2 < 1/4 := hq
  let b : Block := (q.1, ⟨8*z.1,by constructor <;> linarith [hn.1,hu.1]⟩,
    ⟨z.2,hn.2,by linarith [hu.2]⟩)
  have hd : depth b = z.1 := by dsimp [depth,b]; ring
  have hh : plane (depth b,(b.2.2:ℝ)) = (q.2.1,(q.2.2:ℝ)) := by rwa [hd]
  have h₁ : (plane (depth b,(b.2.2:ℝ))).1 = q.2.1 := congrArg Prod.fst hh
  have h₂ : (plane (depth b,(b.2.2:ℝ))).2 = (q.2.2 : ℝ) := congrArg Prod.snd hh
  exact ⟨b,Prod.ext rfl (Prod.ext h₁ (Subtype.ext h₂))⟩

private def nativeChart := AnnulusEndpoint.restrictEmbedding (radialBlock p hp right upper)
  (radialBlock_embedding p hp right upper) (patch p hp right) (isOpen_patch p hp right)
  (patch_subset_range p hp right upper)

private def modelChart := AnnulusEndpoint.restrictEmbedding modelBlock modelBlock_embedding
  modelRegion modelRegion_open modelRegion_subset_range

/-- Boundary chart of the physical compact satellite bar at the selected puncture and end height. -/
def chart : OpenPartialHomeomorph (Bar p hp) AnnulusEndpoint.Model :=
  (nativeChart p hp right upper).symm.trans modelChart

/-- On a radial pants block the chart retains the meridian and applies the reflected
flattening map to radial depth and inward height. -/
theorem chart_radialBlock (x : Block) (hs : depth x < 1/8) (ht : (x.2.2:ℝ) < 1/4) :
    radialBlock p hp right upper x ∈ (chart p hp right upper).source ∧
    AnnulusEndpoint.includeModel (chart p hp right upper (radialBlock p hp right upper x)) =
      (x.1,plane (depth x,(x.2.2:ℝ))) := by
  have hn : x ∈ (nativeChart p hp right upper).source := by
    refine ⟨(radialPoint right x,wallHeight upper x.2.2),?_,rfl⟩
    change ‖holeCenter right + _ - holeCenter right‖ < 3/8
    rw [add_sub_cancel_left,radial_norm _ (depth_bounds x).1]
    linarith
  have hModel : x ∈ modelChart.source := by
    have e : signed (modelBlock x) = (depth x,(x.2.2:ℝ)) := plane.symm_apply_apply _
    change (signed (modelBlock x)).1 < 1/8 ∧ (signed (modelBlock x)).2 < 1/4
    rw [e]
    exact ⟨hs,ht⟩
  have hi := (nativeChart p hp right upper).left_inv hn
  refine ⟨⟨(nativeChart p hp right upper).map_source hn,?_⟩,?_⟩
  · change (nativeChart p hp right upper).symm ((nativeChart p hp right upper) x) ∈ modelChart.source
    rwa [hi]
  · change AnnulusEndpoint.includeModel (modelChart ((nativeChart p hp right upper).symm
      ((nativeChart p hp right upper) x))) = _
    rw [hi]
    rfl

/-- Each of the four physical cuff circles lies in its chart and maps onto the
zero-normal meridian circle, with the original angle. -/
theorem chart_cuff (θ : Circle) :
    fromPants p hp (cuff right θ, AnnulusEndpoint.endpointHeight upper) ∈
      (chart p hp right upper).source ∧
    chart p hp right upper (fromPants p hp (cuff right θ,AnnulusEndpoint.endpointHeight upper)) =
      (θ,0,0) := by
  let x : Block := (θ,0,0)
  have h := chart_radialBlock p hp right upper x (by norm_num [x,depth]) (by norm_num [x])
  have e : radialBlock p hp right upper x =
      fromPants p hp (cuff right θ, AnnulusEndpoint.endpointHeight upper) := by
    apply congrArg (fromPants p hp)
    refine Prod.ext rfl ?_
    cases upper <;> apply Subtype.ext <;> norm_num [wallHeight,AnnulusEndpoint.endpointHeight,x]
  rw [e] at h
  refine ⟨h.1,?_⟩
  have hz : plane (depth x,(x.2.2:ℝ)) = (0,0) := by
    rw [plane_apply]
    norm_num [x,depth,AnnulusCorner.flat]
  rw [hz] at h
  exact Prod.ext (congrArg (fun q : Circle × ℝ × ℝ ↦ q.1) h.2)
    (Prod.ext (congrArg (fun q : Circle × ℝ × ℝ ↦ q.2.1) h.2)
      (Subtype.ext (congrArg (fun q : Circle × ℝ × ℝ ↦ q.2.2) h.2)))

/-- Exact source of the corner chart in the native radial parameters. -/
theorem mem_chart_source_iff (y : Bar p hp) :
    y ∈ (chart p hp right upper).source ↔
      ∃ x : Block, depth x < 1/8 ∧ (x.2.2 : ℝ) < 1/4 ∧ radialBlock p hp right upper x = y := by
  constructor
  · intro hy
    let x := (nativeChart p hp right upper).symm y
    have he : signed (modelBlock x) = (depth x,(x.2.2:ℝ)) := plane.symm_apply_apply _
    have h := hy.2
    change (signed (modelBlock x)).1 < 1/8 ∧ (signed (modelBlock x)).2 < 1/4 at h
    rw [he] at h
    exact ⟨x,h.1,h.2,(nativeChart p hp right upper).right_inv hy.1⟩
  · rintro ⟨x,hs,ht,rfl⟩
    exact (chart_radialBlock p hp right upper x hs ht).1

theorem chart_target : (chart p hp right upper).target = modelRegion := by
  ext q
  refine ⟨fun h ↦ h.1,fun hq ↦ ?_⟩
  obtain ⟨x,rfl⟩ := modelRegion_subset_range hq
  have he : signed (modelBlock x) = (depth x,(x.2.2:ℝ)) := plane.symm_apply_apply _
  have hx : x ∈ modelChart.source := hq
  change (signed (modelBlock x)).1 < 1/8 ∧ (signed (modelBlock x)).2 < 1/4 at hq
  rw [he] at hq
  refine ⟨hx,?_⟩
  change modelChart.symm (modelChart x) ∈ (nativeChart p hp right upper).source
  rw [modelChart.left_inv hx]
  exact (chart_radialBlock p hp right upper x hq.1 hq.2).1.1

/-- All four inner charts miss the block used for the outer meridional charts. -/
theorem disjoint_outer_patch : Disjoint (patch p hp right) (AnnulusEndpoint.patch p hp) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ he
  apply he
  refine Or.inl ⟨x,?_,rfl⟩
  change ¬ 7/4 < ‖(x.1 : ℂ)‖
  change ‖(x.1 : ℂ) - holeCenter right‖ < 3/8 at hx
  have hc : ‖holeCenter right‖ ≤ 1 := by cases right <;> norm_num [holeCenter]
  have h := norm_sub_norm_le (x.1:ℂ) (holeCenter right)
  linarith

/-- The signed transverse coordinate change and its inverse are smooth away from
the meeting point of the two faces. -/
theorem plane_smooth_off_corner :
    ContDiffOn ℝ ∞ plane ({(0,0)} : Set (ℝ × ℝ))ᶜ ∧
    ContDiffOn ℝ ∞ plane.symm ({(0,0)} : Set (ℝ × ℝ))ᶜ := by
  let d (q : ℝ × ℝ) := (-q.1 - -q.2, -q.1 + -q.2)
  let r (q : ℝ × ℝ) := (q.1,-q.2)
  let i (q : ℝ × ℝ) := (-((q.1+q.2)/2),-((q.2-q.1)/2))
  have hd : ContDiff ℝ ∞ d := by unfold d; fun_prop
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have hi : ContDiff ℝ ∞ i := by unfold i; fun_prop
  constructor
  · apply hr.comp_contDiffOn (AnnulusCorner.chart_smooth_off_corner.1.comp hd.contDiffOn ?_)
    intro z hz h
    change d z = (0,0) at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change -z.1 - -z.2 = 0 at h₁
    change -z.1 + -z.2 = 0 at h₂
    exact hz (Prod.ext (by linarith : z.1=0) (by linarith : z.2=0))
  · apply hi.comp_contDiffOn (AnnulusCorner.chart_smooth_off_corner.2.comp hr.contDiffOn ?_)
    intro z hz h
    change r z = (0,0) at h
    have he := congrArg Prod.snd h
    change -z.2 = 0 at he
    have h₁ := congrArg Prod.fst h
    change z.1 = 0 at h₁
    exact hz (Prod.ext h₁ (neg_eq_zero.mp he))

/-- Different punctures and opposite end heights give disjoint corner charts. -/
theorem disjoint_chart_sources {a b : Bool × Bool} (hab : a ≠ b) :
    Disjoint (chart p hp a.1 a.2).source (chart p hp b.1 b.2).source := by
  apply disjoint_left.mpr
  intro y h₁ h₂
  obtain ⟨x,hx,ht,he⟩ := (mem_chart_source_iff p hp a.1 a.2 y).mp h₁
  obtain ⟨z,hz,hv,hf⟩ := (mem_chart_source_iff p hp b.1 b.2 y).mp h₂
  have h := (fromPants_closed p hp).injective (he.trans hf.symm)
  by_cases hc : a.1 = b.1
  · have hu : a.2 ≠ b.2 := fun h' ↦ hab (Prod.ext hc h')
    have et := congrArg (fun w : Pants × I ↦ (w.2 : ℝ)) h
    change (wallHeight a.2 x.2.2 : ℝ) = (wallHeight b.2 z.2.2 : ℝ) at et
    cases ea : a.2 <;> cases eb : b.2 <;> simp [ea,eb] at hu <;>
      simp [wallHeight,ea,eb] at et <;> linarith
  · have hd : ‖holeCenter a.1 - holeCenter b.1‖ = 1 := by
      cases ea : a.1 <;> cases eb : b.1 <;> simp [ea,eb] at hc <;> norm_num [holeCenter]
    have e : (radialPoint a.1 x : ℂ) = radialPoint b.1 z := congrArg (fun w : Pants × I ↦ (w.1:ℂ)) h
    have hrad (c : Bool) (q : Block) :
        ‖(radialPoint c q : ℂ) - holeCenter c‖ = 1/4 + depth q := by
      change ‖holeCenter c + _ - holeCenter c‖ = _
      rw [add_sub_cancel_left,radial_norm _ (depth_bounds q).1]
    have hdist := dist_triangle (holeCenter a.1) (radialPoint a.1 x : ℂ) (holeCenter b.1)
    simp only [dist_eq_norm] at hdist
    rw [hd, norm_sub_rev (holeCenter a.1) _, hrad, e, hrad] at hdist
    linarith

end ExoticS4.KnotBar.Satellite.MarkedSatellite.InnerCorner
