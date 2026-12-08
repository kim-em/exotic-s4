import ExoticS4.Paper.Manifold.SatelliteInnerCorner
import ExoticS4.Lib.Movie.PuncturedSurface
import TauCeti.Geometry.Manifold.RegularValue.NormSq

/-!
# The regular native pants bank of a satellite bar

Off the outer attaching annulus and the four inner corner circles, at most
one of the four physical face equations vanishes. Their product cuts out all
the remaining pants points with a regular scalar inequality.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.RegularPants

private abbrev X := ℂ × ℝ
/-- Native smooth model for the complex pants coordinate and real height. -/
abbrev ambientModel := 𝓘(ℝ,ℂ).prod 𝓘(ℝ)

private def face : Fin 4 → X → ℝ :=
  ![fun q ↦ ‖q.1‖^2 - 1/16, fun q ↦ ‖q.1 - 1‖^2 - 1/16, Prod.snd, fun q ↦ 1 - q.2]

private theorem face_smooth (i : Fin 4) : ContMDiff ambientModel 𝓘(ℝ) ∞ (face i) := by
  fin_cases i
  · exact ((contDiff_norm_sq ℝ).contMDiff.comp contMDiff_fst).sub contMDiff_const
  · exact ((contDiff_norm_sq ℝ).contMDiff.comp (contMDiff_fst.sub contMDiff_const)).sub contMDiff_const
  · exact contMDiff_snd
  · exact contMDiff_const.sub contMDiff_snd

/-- The ambient region within the outer cuff in which distinct nonpositive face
conditions never meet. It contains each regular face and omits the corners. -/
def region : Opens (ℂ × ℝ) :=
  ⟨{q | ‖q.1‖ < 2 ∧ ∀ i j : Fin 4, i ≠ j → 0 < face i q ∨ 0 < face j q},by
    simp only [ofPred_and, ofPred_forall, ofPred_or]
    apply (isOpen_lt continuous_fst.norm continuous_const).inter
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    by_cases h : i = j
    · subst j
      simp
    · simpa [h] using (isOpen_lt continuous_const (face_smooth i).continuous).union
        (isOpen_lt continuous_const (face_smooth j).continuous)⟩

private def cut (x : region) : ℝ := -∏ i : Fin 4, face i x.val

private theorem cut_smooth : ContMDiff ambientModel 𝓘(ℝ) ∞ cut :=
  (ContMDiff.prod fun i _ ↦ (face_smooth i).comp contMDiff_subtypeVal).neg

private theorem cut_nonpos (x : region) : cut x ≤ 0 ↔ ∀ i, 0 ≤ face i x.val := by
  rw [cut,neg_nonpos]
  apply ExoticS4.Movie.prod_nonneg_iff_of_disjoint
  intro i j hij hi
  exact (x.property.2 i j hij).resolve_left hi.not_gt


private def shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : E) : E ≃ₘ[ℝ] E where
  toFun x := x - a
  invFun x := x + a
  left_inv _ := by simp
  right_inv _ := by simp
  contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

private theorem circle_regular (c : ℂ) (q : X) (h : ‖q.1 - c‖^2 - 1/16 = 0) :
    IsRegularPoint ambientModel 𝓘(ℝ) (fun q : X ↦ ‖q.1-c‖^2 - 1/16) q := by
  have hp : IsRegularPoint ambientModel 𝓘(ℝ,ℂ) (Prod.fst : X → ℂ) q := by
    rw [isRegularPoint_iff,mfderiv_fst]
    exact fun z ↦ ⟨(z,0),rfl⟩
  have hnorm := (TauCeti.isRegularValue_norm_sq (E := ℂ) (by norm_num : (1/16:ℝ) ≠ 0)).isRegularPoint
    (x := q.1 - c) (by linarith : ‖q.1 - c‖^2 = 1/16)
  have htrans : IsRegularPoint ambientModel 𝓘(ℝ,ℂ) (fun z : X ↦ z.1 - c) q :=
    ((shift c).isLocalDiffeomorph q.1 |>.isRegularPoint (by simp)).comp (g := Prod.fst) hp
  have hrad := hnorm.comp (g := fun z : X ↦ z.1-c) htrans
  exact ((shift (1/16:ℝ)).isLocalDiffeomorph (‖q.1-c‖^2) |>.isRegularPoint (by simp)).comp
    (g := fun z : X ↦ ‖z.1-c‖^2) hrad

private theorem face_regular (i : Fin 4) (q : X) (hz : face i q = 0) :
    IsRegularPoint ambientModel 𝓘(ℝ) (face i) q := by
  fin_cases i
  · simpa [face] using circle_regular 0 q (by simpa [face] using hz)
  · exact circle_regular 1 q hz
  · exact isRegularPoint_snd q
  · let d : ℝ ≃ₘ[ℝ] ℝ := {
      toFun := fun x ↦ 1-x, invFun := fun x ↦ 1-x
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp
      contMDiff_toFun := (contDiff_const.sub contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.sub contDiff_id).contMDiff }
    exact ((d.isLocalDiffeomorph _).isRegularPoint (by simp)).comp (isRegularPoint_snd q)

private theorem cut_regular : IsRegularValue ambientModel 𝓘(ℝ) cut 0 := by
  classical
  refine isRegularValue_iff.mpr fun x hx ↦ ?_
  obtain ⟨i,-,hi⟩ := Finset.prod_eq_zero_iff.mp
    (show ∏ i : Fin 4, face i x.val = 0 from neg_eq_zero.mp hx)
  let rest (y : region) := -(∏ j ∈ Finset.univ.erase i, face j y.val)
  have he : cut = (fun y : region ↦ face i y.val) * rest := by
    funext y
    simpa only [cut,rest,Pi.mul_apply,mul_neg] using congrArg Neg.neg
      (Finset.mul_prod_erase Finset.univ (fun j ↦ face j y.val) (Finset.mem_univ i)).symm
  have hpos : 0 < ∏ j ∈ Finset.univ.erase i, face j x.val := Finset.prod_pos fun j hj ↦
    (x.property.2 i j (Finset.mem_erase.mp hj).1.symm).resolve_left (by simp [hi])
  rw [he]
  apply ExoticS4.Movie.regularPoint_mul_of_zero ((face_smooth i).comp contMDiff_subtypeVal x)
    ((ContMDiff.prod fun j _ ↦ (face_smooth j).comp contMDiff_subtypeVal).neg x) hi (neg_ne_zero.mpr hpos.ne')
  exact (face_regular i x.val hi).comp (isRegularPoint_subtype_val x)

/-- The regular non-corner pants domain in ambient complex and height coordinates. -/
def Bank := {x : region // cut x ≤ 0}
deriving instance TopologicalSpace for Bank

instance bankChartedSpace : ChartedSpace (EuclideanHalfSpace 3) Bank :=
  scalarRegularSublevelChartedSpace (cut_smooth.of_le (by simp)) cut_regular (by simp)

instance bankIsManifold : IsManifold (𝓡∂ 3) ∞ Bank :=
  isManifold_scalarRegularSublevel cut_regular (by simp) (by simp) cut_smooth


/-- The native planar coordinate and product height of a point in the regular bank. -/
def position (x : Bank) : ℂ × ℝ := x.val.val

/-- Both original ambient coordinates of the bank are smooth through its boundary. -/
theorem position_smooth : ContMDiff (𝓡∂ 3) ambientModel ∞ position :=
  contMDiff_subtypeVal.comp (contMDiff_subtypeVal_scalarRegularSublevel cut_regular (by simp) (by simp) cut_smooth)

/-- The intrinsic boundary of the regular bank consists exactly of the surviving
portions of the two circular walls and the two horizontal faces. -/
theorem mem_boundary_iff (x : Bank) :
    x ∈ (𝓡∂ 3).boundary Bank ↔ ‖(position x).1‖ = 1/4 ∨ ‖(position x).1-1‖ = 1/4 ∨
      (position x).2 = 0 ∨ (position x).2 = 1 := by
  let : ChartedSpace (EuclideanHalfSpace 3) {v : region | cut v ≤ 0} := bankChartedSpace
  change x ∈ (𝓡∂ 3).boundary {v : region | cut v ≤ 0} ↔ _
  rw [boundary_scalarRegularSublevel cut_regular (by simp) (by simp) cut_smooth]
  change -(∏ i : Fin 4, face i x.val.val) = 0 ↔ _
  rw [neg_eq_zero,Fin.prod_univ_four]
  simp only [mul_eq_zero]
  have radial (z : ℂ) : ‖z‖^2 - 1/16 = 0 ↔ ‖z‖ = 1/4 := by
    constructor
    · intro h
      nlinarith [norm_nonneg z]
    · intro h
      rw [h]
      norm_num
  change (((‖(position x).1‖^2 - 1/16 = 0 ∨ ‖(position x).1-1‖^2 - 1/16 = 0) ∨
    (position x).2 = 0) ∨ 1-(position x).2 = 0) ↔ _
  rw [radial,radial,sub_eq_zero,eq_comm (a := (1:ℝ))]
  tauto

/-- A map into the regular bank is smooth precisely when its ambient coordinates
are smooth. This tests the corner and seam transitions in the original coordinates. -/
theorem contMDiffWithinAt_position_comp_iff {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    {g : Y → Bank} {s : Set Y} {y : Y} :
    ContMDiffWithinAt J ambientModel ∞ (position ∘ g) s y ↔
      ContMDiffWithinAt J (𝓡∂ 3) ∞ g s y := by
  let h := fun v ↦ (g v).val
  have hoff : ContMDiffWithinAt J ambientModel ∞ (position ∘ g) s y ↔
      ContMDiffWithinAt J ambientModel ∞ h s y := by
    exact ContMDiffWithinAt.subtypeVal_comp_iff region h s y
  exact hoff.trans (contMDiffWithinAt_subtypeVal_comp_scalarRegularSublevel_iff cut_regular
    (by simp) (by simp) cut_smooth le_rfl)

private def coordinates (q : Pants × I) : X := ((q.1 : ℂ),(q.2 : ℝ))

private theorem coordinates_cont : Continuous coordinates :=
  (continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)

/-- The regular bank in the actual native pants and height coordinates. -/
def nativeOpen : Opens (Pants × I) :=
  ⟨coordinates ⁻¹' region,region.isOpen.preimage coordinates_cont⟩

private theorem separated_iff (a : Fin 4 → ℝ) (hc : 0 < a 0 ∨ 0 < a 1) (ht : 0 < a 2 ∨ 0 < a 3) :
    (∀ i j, i ≠ j → 0 < a i ∨ 0 < a j) ↔
      (0 < a 0 ∧ 0 < a 1) ∨ (0 < a 2 ∧ 0 < a 3) := by
  constructor
  · intro h
    by_cases h0 : 0 < a 0
    · by_cases h1 : 0 < a 1
      · exact Or.inl ⟨h0,h1⟩
      · exact Or.inr ⟨(h 1 2 (by decide)).resolve_left h1,(h 1 3 (by decide)).resolve_left h1⟩
    · exact Or.inr ⟨(h 0 2 (by decide)).resolve_left h0,(h 0 3 (by decide)).resolve_left h0⟩
  · intro h i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> tauto

private theorem radial_pos (z : ℂ) : 0 < ‖z‖^2 - 1/16 ↔ 1/4 < ‖z‖ := by
  rw [sub_pos,show (1/16:ℝ) = (1/4:ℝ)^2 by norm_num,sq_lt_sq₀ (by norm_num) (norm_nonneg _)]

/-- The native regular bank contains the entire open-height or open-pants part
off the outer cuff. The four omitted points in each angular cross-section are
the two inner cuff choices at the two endpoint heights. -/
theorem mem_nativeOpen_iff (q : Pants × I) : q ∈ nativeOpen ↔
    ‖(q.1 : ℂ)‖ < 2 ∧ ((1/4 < ‖(q.1 : ℂ)‖ ∧ 1/4 < ‖(q.1 : ℂ)-1‖) ∨
      (0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1)) := by
  let z := (q.1 : ℂ)
  have hc : 1/4 < ‖z‖ ∨ 1/4 < ‖z-1‖ := by
    have hh := dist_triangle (0:ℂ) z 1
    simp only [dist_eq_norm,zero_sub,norm_neg,norm_one] at hh
    by_contra! h
    linarith
  have ht : 0 < (q.2 : ℝ) ∨ 0 < 1 - (q.2 : ℝ) := by by_contra! h; linarith
  have h0 : 0 < face 0 (coordinates q) ↔ 1/4 < ‖z‖ := radial_pos _
  have h1 : 0 < face 1 (coordinates q) ↔ 1/4 < ‖z-1‖ := radial_pos _
  change (‖z‖ < 2 ∧ ∀ i j : Fin 4, i ≠ j → 0 < face i (coordinates q) ∨ 0 < face j (coordinates q)) ↔ _
  rw [separated_iff _ (hc.imp h0.mpr h1.mpr) ht,h0,h1]
  change _ ∧ (_ ∨ _ ∧ 0 < 1-(q.2 : ℝ)) ↔ _
  rw [sub_pos]
  rfl

private theorem native_faces_nonneg (q : Pants × I) (i : Fin 4) : 0 ≤ face i (coordinates q) := by
  obtain ⟨h0,h1,-⟩ := q.1.property
  fin_cases i
  · change 0 ≤ ‖(q.1 : ℂ)‖^2 - 1/16
    nlinarith [sq_nonneg (‖(q.1 : ℂ)‖-1/4)]
  · change 0 ≤ ‖(q.1 : ℂ)-1‖^2 - 1/16
    nlinarith [sq_nonneg (‖(q.1 : ℂ)-1‖-1/4)]
  · exact q.2.property.1
  · exact sub_nonneg.mpr q.2.property.2

private def toPants (x : Bank) : Pants × I := by
  have hn := (cut_nonpos x.val).mp x.property
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have h3 := hn 3
  change 0 ≤ ‖x.val.val.1‖^2 - 1/16 at h0
  change 0 ≤ ‖x.val.val.1 - 1‖^2 - 1/16 at h1
  refine (⟨x.val.val.1,?_,?_,x.val.property.1.le⟩,⟨x.val.val.2,h2,sub_nonneg.mp h3⟩)
  · nlinarith [norm_nonneg x.val.val.1]
  · nlinarith [norm_nonneg (x.val.val.1-1)]

/-- The sublevel parametrizes precisely the regular bank in the original pants product. -/
def nativeHomeomorph : Bank ≃ₜ nativeOpen where
  toFun x := ⟨toPants x,x.val.property⟩
  invFun q := ⟨⟨coordinates q.val,q.property⟩,(cut_nonpos _).mpr (native_faces_nonneg q.val)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (((continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _).prodMk
      ((continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _))
  continuous_invFun := ((coordinates_cont.comp continuous_subtypeVal).subtype_mk _).subtype_mk _

/-- Inclusion of the smooth regular bank in the physical compact satellite bar. -/
def toBar (p : ℕ) (hp : Odd p) (x : Bank) : Bar p hp :=
  fromPants p hp (nativeHomeomorph x).val

/-- The physical inclusion identifies the regular bank with an open subset of the bar. -/
theorem toBar_isOpenEmbedding (p : ℕ) (hp : Odd p) : IsOpenEmbedding (toBar p hp) := by
  let V : Set (Pants × I) := (range pantsAnnulus)ᶜ
  have hV : IsOpen V := (isCompact_range pantsAnnulus.continuous).isClosed.isOpen_compl
  have hsub : (nativeOpen : Set (Pants × I)) ⊆ V := by
    intro q hq
    rintro ⟨u,rfl⟩
    have hh := (show coordinates (pantsAnnulus u) ∈ region from hq).1
    change ‖2*(u.1 : ℂ)‖ < 2 at hh
    simp at hh
  let j := Set.inclusion hsub
  have hj : IsOpenEmbedding j := (IsOpenEmbedding.of_comp_iff j hV.isOpenEmbedding_subtypeVal).mp
    nativeOpen.isOpenEmbedding'
  exact (AnnulusEndpoint.pantsOffAnnulus_isOpenEmbedding p hp).comp (hj.comp nativeHomeomorph.isOpenEmbedding)


private theorem on_cuff {z : Pants} {c : Bool} (hr : ‖(z : ℂ) - InnerCorner.holeCenter c‖ = 1/4) :
    ∃ θ : Circle, InnerCorner.cuff c θ = z := by
  let v := (z : ℂ) - InnerCorner.holeCenter c
  let θ : Circle := ⟨4*v,mem_sphere_zero_iff_norm.mpr (by rw [norm_mul,show ‖v‖ = 1/4 from hr]; norm_num)⟩
  refine ⟨θ,Subtype.ext ?_⟩
  rw [InnerCorner.cuff_coe]
  change InnerCorner.holeCenter c + (1/4 : ℂ)*(4*((z:ℂ)-InnerCorner.holeCenter c)) = _
  ring

private theorem on_outer {z : Pants} (hr : ‖(z : ℂ)‖ = 2) : ∃ θ : Circle, outerCuff θ = z := by
  let θ : Circle := ⟨(z : ℂ)/2,mem_sphere_zero_iff_norm.mpr (by rw [norm_div,hr]; norm_num)⟩
  refine ⟨θ,Subtype.ext ?_⟩
  change 2*((z:ℂ)/2) = _
  ring

/-- Each physical point of the native pants off the contact annulus belongs to
the embedded regular bank or one of the four marked corner charts. -/
theorem native_or_innerCorner (p : ℕ) (hp : Odd p) (q : Pants × I) (hq : q ∉ range pantsAnnulus) :
    fromPants p hp q ∈ range (toBar p hp) ∨
      ∃ (right upper : Bool), fromPants p hp q ∈ (InnerCorner.chart p hp right upper).source := by
  have hr : ‖(q.1:ℂ)‖ < 2 := by
    apply lt_of_le_of_ne q.1.property.2.2
    intro he
    obtain ⟨u,hu⟩ := on_outer he
    exact hq ⟨(u,q.2),Prod.ext hu rfl⟩
  by_cases hq' : q ∈ nativeOpen
  · let Q : nativeOpen := ⟨q,hq'⟩
    exact Or.inl ⟨nativeHomeomorph.symm Q,
      congrArg (fun w : nativeOpen ↦ fromPants p hp w.val) (nativeHomeomorph.apply_symm_apply Q)⟩
  · right
    have h := fun hfaces ↦ hq' ((mem_nativeOpen_iff q).mpr ⟨hr,hfaces⟩)
    have hz : ∃ c : Bool, ‖(q.1:ℂ) - InnerCorner.holeCenter c‖ = 1/4 := by
      by_cases h0 : 1/4 < ‖(q.1:ℂ)‖
      · exact ⟨true,le_antisymm (le_of_not_gt (fun h1 ↦ h (Or.inl ⟨h0,h1⟩))) q.1.property.2.1⟩
      · exact ⟨false,by simpa [InnerCorner.holeCenter] using le_antisymm (le_of_not_gt h0) q.1.property.1⟩
    have ht : ∃ u : Bool, q.2 = AnnulusEndpoint.endpointHeight u := by
      by_cases h0 : 0 < (q.2:ℝ)
      · exact ⟨true,Subtype.ext (le_antisymm q.2.property.2 (le_of_not_gt (fun h1 ↦ h (Or.inr ⟨h0,h1⟩))))⟩
      · exact ⟨false,Subtype.ext (le_antisymm (le_of_not_gt h0) q.2.property.1)⟩
    obtain ⟨c,hc⟩ := hz
    obtain ⟨u,ht⟩ := ht
    obtain ⟨θ,hθ⟩ := on_cuff hc
    exact ⟨c,u,(show (InnerCorner.cuff c θ,AnnulusEndpoint.endpointHeight u) = q from
      Prod.ext hθ ht.symm) ▸ (InnerCorner.chart_cuff p hp c u θ).1⟩


/-- The regular bank, the four inner corners, the unglued exterior, and the three
annular charts cover the entire compact satellite bar. -/
theorem bar_cover (p : ℕ) (hp : Odd p) (y : Bar p hp) :
    y ∈ range (toBar p hp) ∨ (∃ (right upper : Bool), y ∈ (InnerCorner.chart p hp right upper).source) ∨
      y ∈ range ((range (meridionalAnnulus p hp))ᶜ.domRestrict (fromExterior p hp)) ∨
      y ∈ (AnnulusEndpoint.interiorChart p hp).source ∨
      y ∈ (AnnulusEndpoint.chart p hp false).source ∨ y ∈ (AnnulusEndpoint.chart p hp true).source := by
  rcases AnnulusEndpoint.native_and_annulus_cover p hp y with ⟨q,rfl⟩ | he
  · rcases native_or_innerCorner p hp q.val q.property with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr he)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.RegularPants
