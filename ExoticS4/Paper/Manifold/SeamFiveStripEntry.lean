import ExoticS4.Paper.Manifold.StationaryNodeCorePath

/-!
# The receiving cuff of the polygon-0 strip 7

The physical 5|7 connector ends at a marked point in the seam-five
pants. We identify both of its native circle parameters and the depth
along that entire entry cuff (X l.505–509, 537–539, 597–605, 658–669).
-/

set_option autoImplicit false

noncomputable section

open Set Topology

namespace ExoticS4.KnotBar.CableBar

open BarPantsCollar

/-- At the strip-7 entry the seam's circle coordinate is the inverse
regular fibre and the pants coordinate has phase minus the orbit phase
divided by the regular fibre. Its radius is the original cuff depth. -/
theorem outerCableSeamFiveParameter_coordinates (s : cuffRegion fixedCuffBase) (h : Band) :
    let p := outerCableSeamFiveParameter s h
    let u := (fixedCuffTorus s).1.1
    let v := (fixedCuffTorus s).2
    p.1 = v⁻¹ ∧ (p.2.1 : ℂ) = -((cuffDepth s : ℂ) * ((u / v : Circle) : ℂ)) ∧ p.2.2 = outerCableStationaryHeight s := by
  let f := (outerCableNodeParam s h).1 - 2
  let u := (fixedCuffTorus s).1.1
  let v := (fixedCuffTorus s).2
  let δ := cuffDepth s
  have hd : 0 < δ := (cuffDepth_bounds s).1
  have hr : 0 < 2 + δ := by linarith
  obtain ⟨ht, he⟩ := outerCableNode_overlap s h
  have htori := outerCableNode_torus s h
  dsimp only at htori
  rw [← he, slotFiveSevenChart.right_inv ht] at htori
  have hf : PantsShear.phase f = (u : ℂ) / (v : ℂ) := congrArg Prod.fst htori
  have hunit : ‖PantsShear.phase f‖ = 1 := by rw [hf, norm_div, Circle.norm_coe, Circle.norm_coe, div_one]
  refine ⟨Circle.ext (congrArg Prod.snd htori), ?_, rfl⟩
  change outerFiberInv (2 - (2 + (((2 + δ : ℝ) : ℂ) * PantsShear.phase f))) = -((δ : ℂ) * ((u / v : Circle) : ℂ))
  rw [sub_add_cancel_left, outerFiberInv, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hunit,
    mul_one, mul_neg, ← mul_assoc, ← Complex.ofReal_mul]
  have hδ : (1 - 2 / (2 + δ)) * (2 + δ) = δ := by field_simp [hr.ne']; ring
  rw [hδ, hf]
  rfl

private abbrev OuterRadius := Ioo (5 / 4 : ℝ) (3 / 2)
private abbrev Depth := Ioo (0 : ℝ) (1 / 4)
private abbrev Punctured := {z : ℂ // 0 < ‖z - 0‖ ∧ ‖z - 0‖ < 1 / 4}

private def reverseRadius : OuterRadius ≃ₜ Depth where
  toFun r := ⟨3 / 2 - r.val, by constructor <;> linarith [r.property.1, r.property.2]⟩
  invFun δ := ⟨3 / 2 - δ.val, by constructor <;> linarith [δ.property.1, δ.property.2]⟩
  left_inv r := Subtype.ext (by dsimp; ring)
  right_inv δ := Subtype.ext (by dsimp; ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def entryAngles : (Circle × OuterRadius) × Circle ≃ₜ Circle × (Circle × Depth) where
  toFun p := (p.2⁻¹, -(p.1.1 / p.2), reverseRadius p.1.2)
  invFun q := ((-(q.2.1 / q.1), reverseRadius.symm q.2.2), q.1⁻¹)
  left_inv p := by
    obtain ⟨⟨u, r⟩, v⟩ := p
    simp [div_eq_mul_inv, mul_assoc]
  right_inv q := by
    obtain ⟨v, t, δ⟩ := q
    simp [div_eq_mul_inv, mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def puncturedPants (q : Punctured) : ↥PantsShear.pants :=
  ⟨q.val, norm_pos_iff.mp (by simpa only [sub_zero] using q.property.1), fun he ↦ by
    have hu := q.property.2
    norm_num [he] at hu⟩

private theorem puncturedPants_open : IsOpenEmbedding puncturedPants := by
  apply PantsShear.isOpen_pants.isOpenEmbedding_subtypeVal.of_comp puncturedPants
  have hc : Continuous (fun z : ℂ ↦ ‖z - 0‖) := (continuous_id.sub continuous_const).norm
  have ho : IsOpen {z : ℂ | 0 < ‖z - 0‖ ∧ ‖z - 0‖ < 1 / 4} :=
    hc.isOpen_preimage (Ioo 0 (1 / 4)) isOpen_Ioo
  exact ho.isOpenEmbedding_subtypeVal

/-- The cable cuff section identifies the entire punctured seam-five entry
cuff, with its circle and pants coordinates taken in the bar's ordered marking. -/
def seamFiveEntryCuff (s : cuffRegion fixedCuffBase) : Circle × ↥PantsShear.pants :=
  let q := entryAngles (fixedCuffTorus s)
  (q.1, puncturedPants ((orbitAnnulusPolar 0 le_rfl).symm q.2))

theorem seamFiveEntryCuff_open : IsOpenEmbedding seamFiveEntryCuff :=
  (IsOpenEmbedding.id.prodMap (puncturedPants_open.comp (orbitAnnulusPolar 0 le_rfl).symm.isOpenEmbedding)).comp
    (entryAngles.isOpenEmbedding.comp fixedCuffTorus.isOpenEmbedding)

/-- This explicit cuff chart reads the physical connector's two native
parameters, independently of the chosen cable band height. -/
theorem seamFiveEntryCuff_eq (s : cuffRegion fixedCuffBase) (h : Band) :
    seamFiveEntryCuff s = ((outerCableSeamFiveParameter s h).1, (outerCableSeamFiveParameter s h).2.1) := by
  obtain ⟨hb, hp, _⟩ := outerCableSeamFiveParameter_coordinates s h
  apply Prod.ext hb.symm (Subtype.ext ?_)
  rw [hp]
  change 0 + (((3 / 2 - ((fixedCuffTorus s).1.2 : ℝ) : ℝ) : ℂ) * ((-((fixedCuffTorus s).1.1 / (fixedCuffTorus s).2) : Circle) : ℂ)) = _
  rw [zero_add, Circle.coe_neg, mul_neg]
  rfl

theorem seamFiveEntryCuff_range :
    range seamFiveEntryCuff = {q : Circle × ↥PantsShear.pants | ‖(q.2 : ℂ)‖ < 1 / 4} := by
  ext q
  constructor
  · rintro ⟨s, rfl⟩
    rw [seamFiveEntryCuff_eq s (outerCrossingBand s)]
    exact (outerCableSeamFiveParameter_norm s _).trans_lt (cuffDepth_bounds s).2
  · intro hq
    change ‖(q.2 : ℂ)‖ < 1 / 4 at hq
    let z : Punctured := ⟨q.2.val, by simpa only [sub_zero] using And.intro (norm_pos_iff.mpr q.2.property.1) hq⟩
    let a := (q.1, orbitAnnulusPolar 0 le_rfl z)
    refine ⟨fixedCuffTorus.symm (entryAngles.symm a), ?_⟩
    simp only [seamFiveEntryCuff, Homeomorph.apply_symm_apply]
    change (q.1, puncturedPants ((orbitAnnulusPolar 0 le_rfl).symm ((orbitAnnulusPolar 0 le_rfl) z))) = q
    rw [Homeomorph.symm_apply_apply]
    rfl

private theorem continuous_outerCableStationaryHeight : Continuous outerCableStationaryHeight := by
  apply contDiffOn_unitLogit.continuousOn.comp_continuous
    (continuous_const.sub (continuous_const.mul continuous_cuffDepth))
  intro s
  change 0 < 1 - 4 * cuffDepth s ∧ 1 - 4 * cuffDepth s < 1
  constructor <;> linarith [(cuffDepth_bounds s).1, (cuffDepth_bounds s).2]

private def entryHeightShift : (cuffRegion fixedCuffBase × ℝ) ≃ₜ (cuffRegion fixedCuffBase × ℝ) where
  toFun q := (q.1, outerCableStationaryHeight q.1 + q.2)
  invFun q := (q.1, q.2 - outerCableStationaryHeight q.1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_left _ _)
  right_inv _ := Prod.ext rfl (add_sub_cancel _ _)
  continuous_toFun := continuous_fst.prodMk ((continuous_outerCableStationaryHeight.comp continuous_fst).add continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (continuous_outerCableStationaryHeight.comp continuous_fst))

/-- The full receiving neighborhood in seam-five collar parameters.
The last variable is the height offset from the physical connector endpoint. -/
def seamFiveStripEntryParam (q : cuffRegion fixedCuffBase × ℝ) : Domain :=
  ((seamFiveEntryCuff q.1).1, (seamFiveEntryCuff q.1).2, outerCableStationaryHeight q.1 + q.2)

theorem seamFiveStripEntryParam_open : IsOpenEmbedding seamFiveStripEntryParam :=
  (Homeomorph.prodAssoc _ _ _).isOpenEmbedding.comp
    ((seamFiveEntryCuff_open.prodMap IsOpenEmbedding.id).comp entryHeightShift.isOpenEmbedding)

theorem seamFiveStripEntryParam_zero (s : cuffRegion fixedCuffBase) (h : Band) :
    seamFiveStripEntryParam (s, 0) = outerCableSeamFiveParameter s h := by
  simp only [seamFiveStripEntryParam, seamFiveEntryCuff_eq s h, add_zero]
  rfl

theorem seamFiveStripEntryParam_range :
    range seamFiveStripEntryParam = {q : Domain | ‖(q.2.1 : ℂ)‖ < 1 / 4} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact (Set.ext_iff.mp seamFiveEntryCuff_range (seamFiveEntryCuff p.1)).mp (mem_range_self p.1)
  · intro hq
    obtain ⟨s, hs⟩ := (Set.ext_iff.mp seamFiveEntryCuff_range (q.1, q.2.1)).mpr hq
    refine ⟨(s, q.2.2 - outerCableStationaryHeight s), ?_⟩
    simp only [seamFiveStripEntryParam, hs, add_sub_cancel]

end ExoticS4.KnotBar.CableBar

namespace ExoticS4.KnotBar.FourBarAttachment

open CableBar ProductBar BarAttachment BarPantsCollar

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)

local notation "K" => roundedProductBarPiece
local notation "Y" => Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "bar" => barFortyFiveMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- An open parametrization of the receiving seam-five cuff of strip 7 in the
actual four-bar space; height offset zero marks the incoming connector. -/
def seamFiveStripEntry (q : cuffRegion fixedCuffBase × ℝ) : Y :=
  j (seamFiveCollar (seamFiveStripEntryParam q))

local notation "entry" => seamFiveStripEntry H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃

/-- On the whole entry neighborhood the native knot-bar collar and the
original core represent the same four-bar point. -/
theorem seamFiveStripEntry_eq_rounded (q : cuffRegion fixedCuffBase × ℝ) :
    entry q = bar (collar K 1 (a₄₅ 1) (b₄₅ 1) (seamFiveStripEntryParam q)) := by
  let S := barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H₁₂ a₁₂ b₁₂
  let T := threeBarMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
  let A := CableHandleAttachment.handlesMap H₁₂ K a₁₂ b₁₂ a₄₅ b₄₅ taperedEndCollars
  apply congrArg ((T).comp A)
  exact (core_eq_bar_iff S K a₄₅ b₄₅ _ _).mpr ⟨.inr (seamFiveStripEntryParam q), rfl, rfl⟩

theorem seamFiveStripEntry_open : IsOpenEmbedding entry := by
  have hj : IsOpenEmbedding j := OpenGlue.isOpenEmbedding_inl.comp (OpenGlue.isOpenEmbedding_inl.comp
    (OpenGlue.isOpenEmbedding_inl.comp OpenGlue.isOpenEmbedding_inl))
  exact hj.comp (isOpenEmbedding_seamFiveCollar.comp seamFiveStripEntryParam_open)

/-- The receiving chart of the four-bar space in cuff-and-height coordinates. -/
def seamFiveStripEntryChart : OpenPartialHomeomorph Y (cuffRegion fixedCuffBase × ℝ) := by
  letI : Nonempty (cuffRegion fixedCuffBase × ℝ) := ⟨(cNodeMarkedSection 0 1, 0)⟩
  exact ((seamFiveStripEntry_open H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃).toOpenPartialHomeomorph entry).symm

/-- The entire native region is attained, with no restriction on height. -/
theorem seamFiveStripEntry_range :
    range entry = (fun d : Domain ↦ j (seamFiveCollar d)) '' {d | ‖(d.2.1 : ℂ)‖ < 1 / 4} := by
  rw [← seamFiveStripEntryParam_range, ← range_comp]
  rfl

/-- The connector at time one lies at height offset zero in this chart
for every original cuff phase, depth and choice of crossing band. -/
theorem seamFiveStripEntry_connector (s : cuffRegion fixedCuffBase) (h : Band) :
    polygonZeroNodeConnector H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ s h 1 = entry (s, 0) := by
  rw [Path.target, seamFiveStripEntry, seamFiveStripEntryParam_zero s h]

/-- Every incoming physical connector has a terminal neighborhood in the
receiving chart, for fixed cable section and arbitrary initial cable band. -/
theorem polygonZeroNodeConnector_eventually_stripEntry (s : cuffRegion fixedCuffBase) (h : Band) :
    ∀ᶠ t in 𝓝 (1 : unitInterval),
      polygonZeroNodeConnector H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ s h t ∈ range entry := by
  let γ := polygonZeroNodeConnector H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ s h
  have he : γ 1 ∈ range entry := ⟨(s, 0), (seamFiveStripEntry_connector H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ s h).symm⟩
  exact γ.continuous.continuousAt ((seamFiveStripEntry_open H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃).isOpen_range.mem_nhds he)

end ExoticS4.KnotBar.FourBarAttachment
