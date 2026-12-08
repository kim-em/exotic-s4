import ExoticS4.Paper.Manifold.SatelliteStrictSelfLegs
import ExoticS4.Paper.Manifold.GenusTwoPantsEnds

/-!
# Both finite standard end bands on the physical middle meridian

The complete closed unit band in the standard genus-two self collar has a
continuous native wall placement. On each signed punctured half-band it is the
inverse normalized planar pants chart on the standard attaching coordinates
(X l.652–656, 864–883).
-/

open Set Metric Topology
open scoped unitInterval ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit CornerRounding StandardMarking

/-- The compact height interval between the two standard marked self legs. -/
abbrev UnitBandHeight := Icc (-1:ℝ) 1

private def offset (R v : ℝ) := 16*R*v/(1+(3+4*R)*|v|)

private theorem offset_small {R : ℝ} (hR : R ∈ Ioo (0:ℝ) (1/15)) (v : UnitBandHeight) :
    |offset R v| < 1/4 := by
  have hv : |v.val| ≤ 1 := abs_le.mpr v.property
  have hd : 0 < 1+(3+4*R)*|v.val| := by positivity [hR.1]
  rw [offset,abs_div,abs_of_pos hd,abs_mul,abs_of_pos (by linarith [hR.1] : 0<16*R),div_lt_iff₀ hd]
  by_cases h : |v.val|=0
  · rw [h]; norm_num
  · nlinarith [mul_pos (by linarith [hR.2] : 0<4-60*R) (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h))]

/-- Native middle height corresponding to standard signed height. -/
def standardSelfHeight {R : ℝ} (hR : R ∈ Ioo (0:ℝ) (1/15)) (v : UnitBandHeight) : InnerHeight :=
  ⟨1/2-offset R v, by have h := abs_lt.mp (offset_small hR v); constructor <;> linarith [h.1,h.2]⟩

private theorem height_cont {R : ℝ} (hR : R ∈ Ioo (0:ℝ) (1/15)) : Continuous (standardSelfHeight hR) := by
  apply Continuous.subtype_mk
  unfold offset
  apply continuous_const.sub
  exact (continuous_const.mul continuous_subtypeVal).div
    (continuous_const.add (continuous_const.mul (continuous_abs.comp continuous_subtypeVal))) (fun v ↦ by
      change 1+(3+4*R)*|v.val| ≠ 0
      positivity [hR.1])

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The single continuous native placement of a whole closed standard self band. -/
def standardSelfBand (b : Bool) {R : ℝ} (hR : R ∈ Ioo (0:ℝ) (1/15)) :
    C(Circle × UnitBandHeight,boundaryFaces p hp) where
  toFun x := selfCollar p hp n b (x.1⁻¹,standardSelfHeight hR x.2)
  continuous_toFun := (continuousOn_univ.mp (by simpa using (selfCollar p hp n b).continuousOn)).comp
    (continuous_fst.inv.prodMk ((height_cont hR).comp continuous_snd))

theorem standardSelfBand_zero (b : Bool) {R : ℝ} (hR : R ∈ Ioo (0:ℝ) (1/15)) (w : Circle) :
    standardSelfBand p hp n b hR (w,⟨0,by norm_num⟩) = strandMeridian p hp n b w⁻¹ := by
  change selfCollar p hp n b (w⁻¹,_) = _
  rw [← selfCollar_mid]
  apply congrArg (selfCollar p hp n b)
  refine Prod.ext rfl (Subtype.ext ?_)
  norm_num [standardSelfHeight,offset]

private theorem offset_ratio {R h : ℝ} (hR : 0<R) (hh : 0<h) :
    let d := 16*R*h/(1+(3+4*R)*h)
    d/(4-d) = 4*R*(h/(1+3*h)) := by
  intro d
  have hd : 0<1+(3+4*R)*h := by positivity
  have hs : 0<1+3*h := by positivity
  have H : 4-d = 4*(1+3*h)/(1+(3+4*R)*h) := by
    dsimp [d]
    field_simp
    ring
  rw [H]
  dsimp [d]
  field_simp
  ring

private theorem height_bank {R : ℝ} (hR : R ∈ Ioo (0:ℝ) (1/15)) (v : UnitBandHeight) (hv : v.val ≠ 0) :
    onBank (decide (v.val<0)) (standardSelfHeight hR v) ∧
      bankParameter (decide (v.val<0)) (standardSelfHeight hR v) = 4*R*cuffRadius |v.val| ∧
      4*R*cuffRadius |v.val| ≤ R := by
  have hR₀ := hR.1
  have ha := abs_pos.mpr hv
  have hd : 0 < 1+(3+4*R)*|v.val| := by positivity
  have hu := (cuffRadius_le_quarter_iff ha).mpr (abs_le.mpr v.property)
  refine ⟨?_,?_,by nlinarith [mul_nonneg hR₀.le (sub_nonneg.mpr hu)]⟩
  · cases lt_or_gt_of_ne hv with
    | inl h =>
      simp only [decide_eq_true h,onBank,ite_true,standardSelfHeight]
      have hh : offset R v.val < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) h) hd
      linarith
    | inr h =>
      simp only [decide_eq_false h.not_gt,onBank,standardSelfHeight]
      exact sub_lt_self _ (div_pos (by positivity [h]) hd)
  · rw [cuffRadius,max_eq_left ha.le]
    rcases lt_or_gt_of_ne hv with h|h
    · rw [decide_eq_true h]
      change (((9/2-(1/2-offset R v.val))/((1/2-offset R v.val)-1/2))⁻¹) = _
      rw [inv_div,abs_of_neg h]
      apply Eq.trans _ (offset_ratio hR₀ (neg_pos.mpr h))
      unfold offset
      rw [abs_of_neg h]
      congr 1 <;> ring
    · rw [decide_eq_false h.not_gt]
      change (1/2-(1/2-offset R v.val))/(7/2+(1/2-offset R v.val)) = _
      rw [abs_of_pos h]
      apply Eq.trans _ (offset_ratio hR₀ h)
      unfold offset
      rw [abs_of_pos h]
      congr 1 <;> ring

private theorem finite_standard_value (i : Fin 2) (r : Fin 3) (hr : r ≠ 2) (w : Circle) (v : UnitBandHeight)
    (hv : (w,v.val) ∈ (cuffToPants i r).source) :
    v.val ≠ 0 ∧ (r=0 ↔ v.val<0) ∧ ((cuffToPants i r (w,v.val) : planarPants):ℂ) =
      if v.val<0 then (cuffRadius |v.val|:ℂ)*(w:ℂ) else 1+(cuffRadius |v.val|:ℂ)*((w⁻¹:Circle):ℂ) := by
  have he := (cuffToPants_eq_iff i r (w,v.val) (cuffToPants i r (w,v.val))).mp ⟨hv,rfl⟩
  rw [cuffToPants_source] at hv
  fin_cases r
  · change 0< -v.val at hv
    have h := neg_pos.mp hv
    refine ⟨h.ne,iff_of_true rfl h,?_⟩
    rw [ite_eq_left h,abs_of_neg h]
    exact he.symm
  · change 0<v.val at hv
    refine ⟨hv.ne',iff_of_false (by decide) hv.not_gt,?_⟩
    rw [ite_eq_right hv.not_gt,abs_of_pos hv]
    change (cuffRadius v.val:ℂ)*((w⁻¹:Circle):ℂ) = _-1 at he
    linear_combination -he
  · exact (hr rfl).elim

/-- A single planar diffeomorphism per strand realizes the entire standard finite
half-bands at every winding and rounding time. Both sides extend continuously to
one parametrized middle meridian. -/
theorem exists_standardSelfBands (b : Bool) :
    ∃ (R : ℝ) (hR : R ∈ Ioo (0:ℝ) (1/15)) (e : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ),
      e 0 = 0 ∧ e 1 = 1 ∧ EqOn e id (ball 0 (1/3) ∪ ball 1 (1/3))ᶜ ∧
      ∀ (s : I) (i : Fin 2) (r : Fin 3), r ≠ 2 → ∀ (w : Circle) (v : UnitBandHeight),
        (w,v.val) ∈ (cuffToPants i r).source →
        (normalizedChart p hp n s b e).symm (cuffToPants i r (w,v.val) : planarPants).val =
          standardSelfBand p hp n b hR (w,v) := by
  obtain ⟨R,hR,e,h₀,h₁,hfix,he⟩ := exists_linearSelfBanks p hp n b
  refine ⟨R,hR,e,h₀,h₁,hfix,?_⟩
  intro s i r hr w v hv
  obtain ⟨hn,_,hz⟩ := finite_standard_value i r hr w v hv
  obtain ⟨ht,hρ,hsmall⟩ := height_bank hR v hn
  let t := standardSelfHeight hR v
  let q := selfCollar p hp n b (w⁻¹,t)
  have hq : q ∈ (normalizedChart p hp n s b e).source := by
    exact ⟨selfCollar_mem_roundedChart p hp n s b _ _ _ ht, mem_univ _⟩
  have h := he s (decide (v.val<0)) t ht (hρ.trans_le hsmall) w⁻¹
  rw [show bankParameter _ t = _ from hρ] at h
  have hd : 4*R*cuffRadius |v.val|/R = 4*cuffRadius |v.val| := by field_simp [hR.1.ne']
  rw [hd] at h
  have hh : (normalizedChart p hp n s b e) q = (cuffToPants i r (w,v.val)).val := by
    apply h.trans
    rw [hz]
    by_cases hneg : v.val<0 <;> simp [hneg] <;> ring
  rw [← hh]
  exact (normalizedChart p hp n s b e).left_inv hq

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
