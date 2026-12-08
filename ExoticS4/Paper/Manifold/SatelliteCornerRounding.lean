import ExoticS4.Paper.Manifold.SatelliteAnnulusEndpoint
import ExoticS4.Paper.Manifold.SatelliteSeparatingSlit
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Marked rounding in the actual endpoint charts of the satellite slit

The end chord meets the complementary meridian annulus at a corner. In the native
endpoint chart the signed real coordinate runs through this corner. Near zero we
hold the meridian angle fixed while the signed coordinate continues to increase.
A cutoff restores the original end chord and wound annulus outside this neighborhood.
All intervening graphs keep the corner itself fixed (X l.864–883).
-/

open Set Topology
open scoped unitInterval ContDiff NNReal Manifold

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace CornerRounding

/-- Signed depth across one of the compact-bar endpoint corners. -/
abbrev Band := Icc (-(1/8) : ℝ) (1/8)

/-- Signed radial displacement on the pants side during the rounding. -/
def negative (s : I) (v : ℝ) :=
  (1 - s.val) * min v 0 + s.val * (v * Real.smoothTransition (-32*v - 1))

/-- Signed longitude distance on the exterior side during the rounding. -/
def positive (s : I) (v : ℝ) :=
  (1 - s.val) * max v 0 + s.val * (v * Real.smoothTransition (32*v - 1))

/-- The deformed pants displacement stays above the inner edge of the chart. -/
theorem negative_bound (s : I) {v : ℝ} (hv : -(1/4) < v) : -(1/4) < negative s v := by
  have hb₀ : -(1/4 : ℝ) < min v 0 := lt_min hv (by norm_num)
  have hc := Real.smoothTransition.nonneg (-32*v - 1)
  have hd := Real.smoothTransition.le_one (-32*v - 1)
  have h : -(1/4 : ℝ) < v * Real.smoothTransition (-32*v - 1) := by
    rcases le_total 0 v with h | h
    · linarith [mul_nonneg h hc]
    · linarith [mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr hd)]
  unfold negative
  rcases s.property.1.eq_or_lt with hs | hs
  · rw [← hs]
    simpa using hb₀
  · nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr hb₀.le),
      mul_pos hs (sub_pos.mpr h)]

theorem profile_zero (s : I) : negative s 0 = 0 ∧ positive s 0 = 0 := by
  simp [negative, positive]

theorem profile_near {v : ℝ} (hv : |v| ≤ 1 / 32) : negative 1 v = 0 ∧ positive 1 v = 0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  unfold negative positive
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : -32*v - 1 ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : 32*v - 1 ≤ 0)]
  simp

theorem profile_far (s : I) {v : ℝ} (hv : 1 / 16 ≤ |v|) :
    negative s v = min v 0 ∧ positive s v = max v 0 := by
  rcases le_total v 0 with h | h
  · rw [abs_of_nonpos h] at hv
    unfold negative positive
    rw [min_eq_left h, max_eq_right h,
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -32*v-1),
      Real.smoothTransition.zero_of_nonpos (by linarith : 32*v-1 ≤ 0)]
    constructor <;> ring
  · rw [abs_of_nonneg h] at hv
    unfold negative positive
    rw [min_eq_right h, max_eq_left h,
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 32*v-1),
      Real.smoothTransition.zero_of_nonpos (by linarith : -32*v-1 ≤ 0)]
    constructor <;> ring

/-- Sign of the meridian branch or oriented endpoint. -/
def sign (plus : Bool) : ℝ := if plus then 1 else -1

/-- Meridional angle per unit of signed physical longitude distance on the wound outside annulus.
The winding reverses with the choice of endpoint. -/
def windingRate (upper : Bool) (n : ℤ) := sign upper * (n * (2 * Real.pi) / (2 * Real.pi - 1))

/-- The polar angle of a strand of the chord slab, during the marked rounding.
The variable `x` is the transverse real pants coordinate; `v` is the signed endpoint coordinate. -/
def polar (s : I) (upper plus : Bool) (n : ℤ) (x v : ℝ) :=
  sign plus * Real.arccos (x / (2 + negative s v)) + windingRate upper n * positive s v

theorem polar_initial (upper plus : Bool) (n : ℤ) (x v : ℝ) :
    polar 0 upper plus n x v =
      sign plus * Real.arccos (x / (2 + min v 0)) + windingRate upper n * max v 0 := by
  simp [polar,negative,positive]

/-- Every intermediate angular graph fixes the original corner and the basing point there. -/
theorem polar_corner (s : I) (upper plus : Bool) (n : ℤ) (x : ℝ) :
    polar s upper plus n x 0 = sign plus * Real.arccos (x / 2) := by
  simp [polar,(profile_zero s).1,(profile_zero s).2]

theorem polar_fixed_outside (s : I) (upper plus : Bool) (n : ℤ) (x : ℝ) {v : ℝ}
    (hv : 1/16 ≤ |v|) : polar s upper plus n x v = polar 0 upper plus n x v := by
  rw [polar_initial,polar,(profile_far s hv).1,(profile_far s hv).2]

/-- In a neighborhood of the seam the final graph has constant meridian phase in the signed direction. -/
theorem polar_rounded_near (upper plus : Bool) (n : ℤ) (x : ℝ) {v : ℝ} (hv : |v| ≤ 1/32) :
    polar 1 upper plus n x v = sign plus * Real.arccos (x / 2) := by
  simp [polar,(profile_near hv).1,(profile_near hv).2]

private theorem ratio_bounds (s : I) {x v : ℝ} (hx : x ∈ Ioo (1/4) (3/4)) (hv : -(1/4) < v) :
    x / (2 + negative s v) ∈ Ioo (-1) 1 := by
  have hb := negative_bound s hv
  have hd : 0 < 2 + negative s v := by linarith
  constructor
  · apply (lt_div_iff₀ hd).mpr
    linarith [hx.1]
  · apply (div_lt_one hd).mpr
    linarith [hx.2]

/-- The final strip has a smooth angular coordinate on a full neighborhood of every physical corner. -/
theorem polar_rounded_smooth (upper plus : Bool) (n : ℤ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ polar 1 upper plus n q.1 q.2)
      (Ioo (1/4) (3/4) ×ˢ Ioo (-(1/4)) (1/4)) := by
  let D : Set (ℝ × ℝ) := Ioo (1/4) (3/4) ×ˢ Ioo (-(1/4)) (1/4)
  have hn : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ negative 1 q.2) := by
    simp only [negative, Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    fun_prop
  have hp : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ positive 1 q.2) := by
    simp only [positive, Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    fun_prop
  have hratio : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ q.1 / (2 + negative 1 q.2)) D :=
    contDiffOn_fst.div (contDiffOn_const.add hn.contDiffOn) fun q hq ↦ by linarith [negative_bound (1:I) hq.2.1]
  have ha := Real.contDiffOn_arccos.comp hratio (fun q hq ↦ by
    have hr := ratio_bounds (1:I) hq.1 hq.2.1
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff]
    exact not_or.mpr ⟨hr.1.ne',hr.2.ne⟩)
  exact (contDiffOn_const.mul ha).add (contDiffOn_const.mul hp.contDiffOn)

/-- The angular graph of the rounded strip is smooth in the physical meridian cylinder. -/
theorem meridianGraph_smooth (upper plus : Bool) (n : ℤ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ,ℝ)) ∞
      (fun q : ℝ × ℝ ↦ (Circle.exp (polar 1 upper plus n q.1 q.2),q.2))
      (Ioo (1/4) (3/4) ×ˢ Ioo (-(1/4)) (1/4)) :=
  (contMDiff_circleExp.comp_contMDiffOn (polar_rounded_smooth upper plus n).contMDiffOn).prodMk
    contDiff_snd.contMDiff.contMDiffOn

/-- Recover the strip parameter from the native meridian coordinates by undoing the winding phase. -/
def readStrip (s : I) (upper : Bool) (n : ℤ) (w : ℂ) (v : ℝ) : ℝ :=
  (2 + negative s v) * (w * (Circle.exp (-(windingRate upper n * positive s v)) : ℂ)).re

/-- The inverse transverse coordinate extends smoothly across both seam faces in the angular chart. -/
theorem readStrip_smooth (upper : Bool) (n : ℤ) :
    ContDiff ℝ ∞ (fun q : ℂ × ℝ ↦ readStrip 1 upper n q.1 q.2) := by
  have hn : ContDiff ℝ ∞ (fun q : ℂ × ℝ ↦ negative 1 q.2) := by
    simp only [negative, Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    fun_prop
  have hp : ContDiff ℝ ∞ (fun q : ℂ × ℝ ↦ positive 1 q.2) := by
    simp only [positive, Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    fun_prop
  unfold readStrip
  simp only [Circle.coe_exp]
  apply (contDiff_const.add hn).mul
  have h : ContDiff ℝ ∞ (fun q : ℂ × ℝ ↦ Complex.exp ((-(windingRate upper n * positive 1 q.2) : ℝ) * Complex.I)) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hp).neg).mul contDiff_const).cexp
  exact Complex.reCLM.contDiff.comp (contDiff_fst.mul h)

private theorem polar_continuous (upper plus : Bool) (n : ℤ) :
    Continuous (fun q : I × Ioo (1/4 : ℝ) (3/4) × Band ↦ polar q.1 upper plus n q.2.1 q.2.2) := by
  let T := I × Ioo (1/4 : ℝ) (3/4) × Band
  have hs : Continuous (fun q : T ↦ q.1.val) := continuous_subtypeVal.comp continuous_fst
  have hx : Continuous (fun q : T ↦ q.2.1.val) := continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)
  have hv : Continuous (fun q : T ↦ q.2.2.val) := continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)
  have negc : Continuous (fun q : T ↦ negative q.1 q.2.2) :=
    ((continuous_const.sub hs).mul (hv.min continuous_const)).add (hs.mul (hv.mul
      (Real.smoothTransition.continuous.comp ((continuous_const.mul hv).sub continuous_const))))
  have posc : Continuous (fun q : T ↦ positive q.1 q.2.2) :=
    ((continuous_const.sub hs).mul (hv.max continuous_const)).add (hs.mul (hv.mul
      (Real.smoothTransition.continuous.comp ((continuous_const.mul hv).sub continuous_const))))
  exact (continuous_const.mul (Real.continuous_arccos.comp (hx.div (continuous_const.add negc)
    fun q ↦ by
      change 2 + negative q.1 q.2.2 ≠ 0
      linarith [negative_bound q.1 (show -(1/4) < q.2.2.val by linarith [q.2.2.property.1])]))).add
    (continuous_const.mul posc)

private def nativeHeight (upper : Bool) (v : ℝ) : ℝ :=
  if upper then 1 + max v 0 else -max v 0

private theorem native_bounds (upper : Bool) (v : Band) :
    nativeHeight upper v ∈ Icc (-(1/4) : ℝ) (5/4) := by
  have h₀ : 0 ≤ max v.val 0 := le_max_right _ _
  have h₁ : max v.val 0 ≤ 1/8 := max_le v.property.2 (by norm_num)
  cases upper <;> simp only [nativeHeight, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith

private theorem native_inward (upper : Bool) (v : ℝ) :
    (if upper then 1 - nativeHeight upper v else nativeHeight upper v) = -(max v 0) := by
  cases upper <;> simp [nativeHeight]

private theorem native_at_end (upper : Bool) {v : ℝ} (hv : v ≤ 0) :
    nativeHeight upper v = (AnnulusEndpoint.endpointHeight upper : ℝ) := by
  cases upper <;> simp [nativeHeight, AnnulusEndpoint.endpointHeight, max_eq_right hv]

/-- The corner point of the native block at a given meridian and signed depth. -/
def boundaryBlock (upper : Bool) (w : Circle) (v : Band) : AnnulusEndpoint.Block :=
  ⟨(w,⟨min v.val 0, (by exact ⟨le_min (by linarith [v.property.1]) (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩)⟩,⟨nativeHeight upper v,native_bounds upper v⟩), by
    rcases le_total 0 v.val with h | h
    · exact Or.inl (by change 0 ≤ min v.val 0; simp [min_eq_right h])
    · right
      change nativeHeight upper v ∈ Icc 0 1
      rw [native_at_end upper h]
      exact (AnnulusEndpoint.endpointHeight upper).property⟩

private theorem boundaryBlock_cont (upper : Bool) :
    Continuous (fun q : Circle × Band ↦ boundaryBlock upper q.1 q.2) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk continuous_fst
  apply Continuous.prodMk <;> apply Continuous.subtype_mk
  · fun_prop
  · cases upper <;> simp only [nativeHeight, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

variable (p : ℕ) (hp : Odd p)

private theorem boundaryBlock_chart (upper : Bool) (w : Circle) (v : Band) :
    AnnulusEndpoint.chart p hp upper (AnnulusEndpoint.toBar p hp (boundaryBlock upper w v)) = (w,v.val,0) := by
  let b := boundaryBlock upper w v
  have hn : AnnulusEndpoint.normal b = min v.val 0 := rfl
  have hh : AnnulusEndpoint.height b = nativeHeight upper v := rfl
  have hmin : |min v.val 0| < 1 / 4 := by
    rw [abs_lt]
    exact ⟨lt_min (by linarith [v.property.1]) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hmax : |-(max v.val 0)| < 1 / 4 := by
    rw [abs_neg,abs_of_nonneg (le_max_right _ _)]
    exact max_lt (by linarith [v.property.2]) (by norm_num)
  have hsrc := AnnulusEndpoint.mem_chart_of_bounds p hp upper b (hn ▸ hmin) (by rwa [hh,native_inward])
  have he := AnnulusEndpoint.chart_coordinates p hp upper b hsrc
  dsimp only at he
  rw [hn,hh,native_inward] at he
  have hdiag : (min v.val 0 - -max v.val 0, min v.val 0 + -max v.val 0) = (v.val,-|v.val|) := by
    rcases le_total v.val 0 with h | h
    · simp [min_eq_left h,max_eq_right h,abs_of_nonpos h]
    · simp [min_eq_right h,max_eq_left h,abs_of_nonneg h]
  rw [hdiag, ← AnnulusCorner.chart_symm_boundary v.val, Homeomorph.apply_symm_apply] at he
  exact Prod.ext (congrArg (fun z : Circle × ℝ × ℝ ↦ z.1) he) (Prod.ext (congrArg (fun z : Circle × ℝ × ℝ ↦ z.2.1) he)
    (Subtype.ext (congrArg (fun z : Circle × ℝ × ℝ ↦ z.2.2) he)))

/-- The actual local arc in the compact satellite bar, throughout its corner rounding. -/
def arc (s : I) (upper plus : Bool) (n : ℤ) (x : ℝ) (v : Band) : Bar p hp :=
  AnnulusEndpoint.toBar p hp (boundaryBlock upper (Circle.exp (polar s upper plus n x v)) v)

/-- Its native chart image is the graph of the explicit meridian phase in the zero-height boundary plane. -/
theorem arc_chart (s : I) (upper plus : Bool) (n : ℤ) (x : ℝ) (v : Band) :
    AnnulusEndpoint.chart p hp upper (arc p hp s upper plus n x v) =
      (Circle.exp (polar s upper plus n x v),v.val,0) :=
  boundaryBlock_chart p hp upper _ v

private theorem arc_cont (upper plus : Bool) (n : ℤ) (x : Ioo (1/4 : ℝ) (3/4)) :
    Continuous (fun q : I × Band ↦ arc p hp q.1 upper plus n x q.2) :=
  (AnnulusEndpoint.toBar_continuous p hp).comp ((boundaryBlock_cont upper).comp
    ((Circle.exp.continuous.comp ((polar_continuous upper plus n).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))).prodMk continuous_snd))

/-- Each stage is an embedded physical arc, even at the junction of its two original faces. -/
theorem arc_closed (s : I) (upper plus : Bool) (n : ℤ) (x : Ioo (1/4 : ℝ) (3/4)) :
    IsClosedEmbedding (arc p hp s upper plus n x) := by
  have hc := (arc_cont p hp upper plus n x).comp (continuous_const (y := s) |>.prodMk continuous_id)
  apply hc.isClosedEmbedding
  intro i j h
  change arc p hp s upper plus n x i = arc p hp s upper plus n x j at h
  have he := congrArg (AnnulusEndpoint.chart p hp upper) h
  rw [arc_chart,arc_chart] at he
  exact Subtype.ext (congrArg (fun z : AnnulusEndpoint.Model ↦ z.2.1) he)

/-- Rounding is relative to both outer ends of the graph and to the seam corner used for basing. -/
theorem arc_fixed (s : I) (upper plus : Bool) (n : ℤ) (x : ℝ) (v : Band)
    (hv : v.val = 0 ∨ 1/16 ≤ |v.val|) :
    arc p hp s upper plus n x v = arc p hp 0 upper plus n x v := by
  unfold arc
  congr 3
  rcases hv with h | h
  · rw [h,polar_corner,polar_corner]
  · exact polar_fixed_outside s upper plus n x h

/-- On the pants side the corner point lies in the corresponding horizontal end. -/
theorem pants_end (upper : Bool) (w : Circle) (v : Band) (hv : v.val ≤ 0) :
    AnnulusEndpoint.toBar p hp (boundaryBlock upper w v) =
      fromPants p hp (AnnulusEndpoint.pantsPoint (boundaryBlock upper w v),AnnulusEndpoint.endpointHeight upper) := by
  let b := boundaryBlock upper w v
  have hh : AnnulusEndpoint.height b = (AnnulusEndpoint.endpointHeight upper : ℝ) := native_at_end upper hv
  rw [AnnulusEndpoint.toBar_pants p hp b (min_le_right _ _) (hh ▸ (AnnulusEndpoint.endpointHeight upper).property)]
  exact congrArg (fromPants p hp) (Prod.ext rfl (Subtype.ext hh))

/-- The height on the complementary annulus at a nonnegative signed depth. -/
def wallParam (upper : Bool) (v : Band) (hv : 0 ≤ v.val) : I := by
  have hd : 1 < 2 * Real.pi - 1 := by linarith [Real.pi_gt_three]
  let a := v.val / (2 * Real.pi - 1)
  have ha : a ∈ Icc 0 1 := ⟨div_nonneg hv (by linarith), (div_le_one (by linarith)).mpr (by linarith [v.property.2])⟩
  exact if upper then σ ⟨a,ha⟩ else ⟨a,ha⟩

/-- On the annular side the corner point lies at the signed complementary height. -/
theorem outer_end (upper : Bool) (w : Circle) (v : Band) (hv : 0 ≤ v.val) :
    AnnulusEndpoint.toBar p hp (boundaryBlock upper w v) = outsideAnnulus p hp (w,wallParam upper v hv) := by
  let b := boundaryBlock upper w v
  have hn : AnnulusEndpoint.normal b = 0 := min_eq_right hv
  rw [AnnulusEndpoint.toBar_exterior p hp b hn.ge]
  have hzero : (⟨AnnulusEndpoint.normal b, hn.ge⟩ : ℝ≥0) = 0 := Subtype.ext hn
  rw [hzero]
  change fromExterior p hp (knotBoundaryCollar p hp ((w,Circle.exp (nativeHeight upper v - 1/2)),0)) = _
  rw [knotBoundaryCollar_zero]
  apply congrArg (fromExterior p hp)
  apply congrArg (knotBoundary p hp)
  refine Prod.ext rfl ?_
  change Circle.exp (nativeHeight upper v - 1/2) = Circle.exp (-(1/2) - (2 * Real.pi - 1) * (wallParam upper v hv).val)
  have hL : 2 * Real.pi - 1 ≠ 0 := by linarith [Real.pi_gt_three]
  cases upper
  · apply congrArg Circle.exp
    change -max v.val 0 - 1/2 = -(1/2) - (2 * Real.pi - 1) * (v.val / (2 * Real.pi - 1))
    rw [max_eq_left hv]
    field_simp
    ring
  · rw [← Circle.exp_add_two_pi (-(1/2) - (2 * Real.pi - 1) * (wallParam true v hv).val)]
    apply congrArg Circle.exp
    change 1 + max v.val 0 - 1/2 = -(1/2) - (2 * Real.pi - 1) * (1 - v.val / (2 * Real.pi - 1)) + 2 * Real.pi
    rw [max_eq_left hv]
    field_simp
    ring

private theorem trace_mem (s : I) (upper plus : Bool) (n : ℤ) (x : ℝ) (v : Band) :
    arc p hp s upper plus n x v ∈ range (boundarySurface p hp) := by
  let w := Circle.exp (polar s upper plus n x v)
  rcases le_total v.val 0 with hv | hv
  · let z := AnnulusEndpoint.pantsPoint (boundaryBlock upper w v)
    let e := AnnulusEndpoint.endpointHeight upper
    have ht : e = 0 ∨ e = 1 := by cases upper <;> simp [e,AnnulusEndpoint.endpointHeight]
    let q : retainedFaces := ⟨(z,e), ht.imp_right Or.inl⟩
    exact ⟨_, (boundarySurface_retained p hp q).trans (pants_end p hp upper w v hv).symm⟩
  · exact ⟨_, (boundarySurface_outer p hp (w,wallParam upper v hv)).trans (outer_end p hp upper w v hv).symm⟩

open DrilledTube SeparatingSlit

/-- The marked arc takes values on the actual physical compact boundary throughout the isotopy. -/
def physicalArc (s : I) (upper plus : Bool) (n : ℤ) (x : ℝ) (v : Band) : boundaryFaces p hp :=
  ⟨physicalBar p hp (arc p hp s upper plus n x v), _, trace_mem p hp s upper plus n x v, rfl⟩

theorem physicalArc_closed (s : I) (upper plus : Bool) (n : ℤ) (x : Ioo (1/4 : ℝ) (3/4)) :
    IsClosedEmbedding (physicalArc p hp s upper plus n x) := by
  apply Continuous.isClosedEmbedding
  · exact ((physicalBar p hp).continuous.comp (arc_closed p hp s upper plus n x).continuous).subtype_mk _
  · intro i j h
    exact (arc_closed p hp s upper plus n x).injective ((physicalBar p hp).injective (congrArg Subtype.val h))

/-- The embedding of the whole signed corner interval at each stage. -/
def physicalArcMap (s : I) (upper plus : Bool) (n : ℤ) (x : Ioo (1/4 : ℝ) (3/4)) :
    C(Band, boundaryFaces p hp) :=
  ⟨_,(physicalArc_closed p hp s upper plus n x).continuous⟩

/-- An isotopy of the physical corner arc relative to the seam and to both end subintervals.
In particular its basepoint and the attachment to the remainder of the original cuff are fixed. -/
def physicalArcIsotopy (upper plus : Bool) (n : ℤ) (x : Ioo (1/4 : ℝ) (3/4)) :
    (physicalArcMap p hp 0 upper plus n x).HomotopyRel (physicalArcMap p hp 1 upper plus n x)
      {v : Band | v.val = 0 ∨ 1/16 ≤ |v.val|} where
  toFun q := physicalArc p hp q.1 upper plus n x q.2
  continuous_toFun := ((physicalBar p hp).continuous.comp (arc_cont p hp upper plus n x)).subtype_mk _
  map_zero_left _ := rfl
  map_one_left _ := rfl
  prop' s z hz := Subtype.ext (congrArg (physicalBar p hp) (arc_fixed p hp s upper plus n x z hz))

/-- The relative homotopy consists entirely of embedded arcs. -/
theorem physicalArcIsotopy_closed (upper plus : Bool) (n : ℤ) (x : Ioo (1/4 : ℝ) (3/4)) (s : I) :
    IsClosedEmbedding (fun v ↦ physicalArcIsotopy p hp upper plus n x (s,v)) :=
  physicalArc_closed p hp s upper plus n x

/-- The meridian of the original chord at its positive or negative endpoint. -/
def corePhase (plus : Bool) (x : ℝ) := Circle.exp (sign plus * Real.arccos (x / 2))

private theorem phase_re (plus : Bool) {a : ℝ} (ha : a ∈ Icc (-1) 1) :
    (Circle.exp (sign plus * Real.arccos a) : ℂ).re = a := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  cases plus <;> simpa [sign] using Real.cos_arccos ha.1 ha.2

/-- The inverse formula sends every intervening strip point back to its exact chord coordinate. -/
theorem readStrip_graph (s : I) (upper plus : Bool) (n : ℤ) {x v : ℝ}
    (hx : x ∈ Ioo (1/4) (3/4)) (hv : -(1/4) < v) :
    readStrip s upper n (Circle.exp (polar s upper plus n x v)) v = x := by
  unfold readStrip polar
  rw [← Circle.coe_mul,← Circle.exp_add]
  simp only [add_neg_cancel_right]
  rw [phase_re plus ⟨(ratio_bounds s hx hv).1.le,(ratio_bounds s hx hv).2.le⟩]
  have h : 0 < 2 + negative s v := by linarith [negative_bound s hv]
  field_simp

private theorem raw_pants_re (upper plus : Bool) (n : ℤ) (x : Ioo (1/4 : ℝ) (3/4))
    (v : Band) (hv : v.val ≤ 0) :
    let w := Circle.exp (polar 0 upper plus n x v)
    (AnnulusEndpoint.pantsPoint (boundaryBlock upper w v) : ℂ).re = x := by
  dsimp only
  rw [AnnulusEndpoint.pantsPoint_eq_of_nonpos _ (min_le_right _ _)]
  change (((2 + min v.val 0 : ℝ) : ℂ) * _).re = _
  rw [Complex.re_ofReal_mul,polar_initial, max_eq_right hv, mul_zero, add_zero]
  change (2 + min v.val 0) * (Circle.exp (sign plus * Real.arccos (x.val / (2 + min v.val 0))) : ℂ).re = _
  rw [phase_re]
  · have hd : 0 < 2 + min v.val 0 := by rw [min_eq_left hv]; linarith [v.property.1]
    field_simp
  · have h := ratio_bounds (0 : I) x.property (show -(1/4) < v.val by linarith [v.property.1])
    simpa [negative] using And.intro h.1.le h.2.le

/-- The initial endpoint phase records the original winding of the complementary annulus. -/
theorem raw_outer_angle (upper plus : Bool) (n : ℤ) (x : ℝ) (v : Band) (hv : 0 ≤ v.val) :
    Circle.exp (polar 0 upper plus n x v) =
      (outerWallTurn n (corePhase plus x, wallParam upper v hv)).1 := by
  rw [polar_initial,min_eq_right hv,max_eq_left hv,add_zero]
  change Circle.exp (_ + windingRate upper n * v.val) =
    Circle.exp (n * (2 * Real.pi) * (1 - (wallParam upper v hv).val)) * Circle.exp _
  rw [add_comm, Circle.exp_add]
  apply congrArg (· * corePhase plus x)
  have hL : 2 * Real.pi - 1 ≠ 0 := by linarith [Real.pi_gt_three]
  cases upper
  · have he : n * (2 * Real.pi) * (1 - (wallParam false v hv).val) =
        windingRate false n * v.val + 2 * Real.pi * n := by
      change _ * (1 - v.val / (2 * Real.pi - 1)) = -1 * _ * v.val + _
      field_simp
      ring
    rw [he, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
  · apply congrArg Circle.exp
    change 1 * _ * v.val = _ * (1 - (1 - v.val / (2 * Real.pi - 1)))
    field_simp
    ring

/-- The original arc at transverse coordinate one half is exactly on the published wound slit. -/
theorem physicalArc_initial_mem_cuff (upper plus : Bool) (n : ℤ) (v : Band) :
    (physicalArc p hp 0 upper plus n (1/2) v).val ∈ range (cuff p hp n) := by
  let x : Ioo (1/4 : ℝ) (3/4) := ⟨1/2, by norm_num⟩
  let w := Circle.exp (polar 0 upper plus n x v)
  suffices ∃ a : pantsProductBoundary, realCoordinate a = 1/2 ∧
      placement p hp n a = (physicalArc p hp 0 upper plus n (1/2) v).val by
    obtain ⟨a, ha, he⟩ := this
    obtain ⟨u, rfl⟩ : a ∈ range modelCuff := modelCuff_range ▸ ha
    exact ⟨u, he⟩
  rcases le_total v.val 0 with hv | hv
  · let z := AnnulusEndpoint.pantsPoint (boundaryBlock upper w v)
    let e := AnnulusEndpoint.endpointHeight upper
    have ht : e = 0 ∨ e = 1 := by cases upper <;> simp [e,AnnulusEndpoint.endpointHeight]
    let q : retainedFaces := ⟨(z,e), ht.imp_right Or.inl⟩
    refine ⟨⟨q.val,Or.inl q.property⟩,raw_pants_re upper plus n x v hv,?_⟩
    change physicalBar p hp (boundarySurface p hp (boundaryTwist n _)) = _
    rw [boundaryTwist_retained n q, boundarySurface_retained p hp q]
    exact congrArg (physicalBar p hp) (pants_end p hp upper w v hv).symm
  · let a := (corePhase plus x,wallParam upper v hv)
    refine ⟨⟨pantsAnnulus a, Or.inr ⟨_,rfl⟩⟩, ?_, ?_⟩
    · change (2 * (Circle.exp (sign plus * Real.arccos ((1/2)/2)) : ℂ)).re = _
      rw [Complex.mul_re, phase_re plus (by norm_num : (1/2 : ℝ)/2 ∈ Icc (-1) 1)]
      norm_num
    · change physicalBar p hp (boundarySurface p hp (boundaryTwist n _)) = _
      rw [boundaryTwist_outer, boundarySurface_outer]
      have he : outerWallTurn n a = (w,wallParam upper v hv) := Prod.ext (raw_outer_angle upper plus n x v hv).symm rfl
      rw [he]
      exact congrArg (physicalBar p hp) (outer_end p hp upper w v hv).symm

end CornerRounding
end ExoticS4.KnotBar.Satellite.MarkedSatellite
