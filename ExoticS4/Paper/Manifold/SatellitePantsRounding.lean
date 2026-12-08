import ExoticS4.Paper.Manifold.SatelliteBoundarySurface
import ExoticS4.Lib.Movie.PuncturedSurface
import TauCeti.Geometry.Manifold.RegularValue.NormSq
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Boundary
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Orientation
import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# An oriented rounding model for the sharp satellite boundary

The planar factor changes sign on the three circles of the compact pants.
A flat height function retains the three vertical walls and replaces the two
horizontal faces by graphs. Clipping height recovers the original boundary.
-/

open TauCeti Set Topology TopologicalSpace Function Metric
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.PantsRounding

private def planar (z : ℂ) : ℝ := (4-‖z‖^2)*(‖z‖^2-1/16)*(‖z-1‖^2-1/16)/1024

private theorem radial (z : ℂ) :
    1 ≤ ‖z‖ + ‖z-1‖ ∧ ‖z‖ ≤ ‖z-1‖ + 1 ∧ ‖z-1‖ ≤ ‖z‖ + 1 := by
  refine ⟨?_,?_,?_⟩
  · simpa [dist_eq_norm,dist_comm (0:ℂ) z,dist_comm (1:ℂ) z] using dist_triangle (0:ℂ) z 1
  · simpa only [sub_add_cancel,norm_one] using norm_add_le (z-1) (1:ℂ)
  · simpa using norm_sub_le z (1:ℂ)

private theorem planar_nonneg (z : ℂ) : 0 ≤ planar z ↔ z ∈ StandardMarking.compactPants := by
  change 0 ≤ _ ↔ 1/4 ≤ ‖z‖ ∧ 1/4 ≤ ‖z-1‖ ∧ ‖z‖ ≤ 2
  obtain ⟨h₁,h₂,h₃⟩ := radial z
  have hn := norm_nonneg z
  have hm := norm_nonneg (z-1)
  have hc : 0 ≤ planar z ↔ 0 ≤ (4-‖z‖^2)*(‖z‖^2-1/16)*(‖z-1‖^2-1/16) :=
    by unfold planar; constructor <;> intro h <;> linarith
  rw [hc]
  constructor
  · intro h
    by_contra! hbad
    by_cases h₀ : ‖z‖ < 1/4
    · have ha : 0 < 4-‖z‖^2 := by nlinarith
      have hb : ‖z‖^2-1/16 < 0 := by nlinarith
      have hc : 0 < ‖z-1‖^2-1/16 := by nlinarith [sq_nonneg (‖z-1‖-1)]
      exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha hb) hc)
    by_cases h₁' : ‖z-1‖ < 1/4
    · have ha : 0 < 4-‖z‖^2 := by nlinarith
      have hb : 0 < ‖z‖^2-1/16 := by nlinarith [sq_nonneg (‖z‖-1)]
      have hc : ‖z-1‖^2-1/16 < 0 := by nlinarith
      exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg (mul_pos ha hb) hc)
    have h₂' : 2 < ‖z‖ := hbad (le_of_not_gt h₀) (le_of_not_gt h₁')
    have ha : 4-‖z‖^2 < 0 := by nlinarith
    have hb : 0 < ‖z‖^2-1/16 := by nlinarith
    have hc : 0 < ‖z-1‖^2-1/16 := by nlinarith [sq_nonneg (‖z-1‖-1)]
    exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha hb) hc)
  · rintro ⟨h₀,h₁',h₂'⟩
    exact mul_nonneg (mul_nonneg (by nlinarith) (by nlinarith)) (by nlinarith)

private theorem planar_bound {z : ℂ} (hz : z ∈ StandardMarking.compactPants) : planar z < 1/2 := by
  obtain ⟨h₀,h₁,h₂⟩ := hz
  have h₃ := (radial z).2.2
  have ha : 0 ≤ 4-‖z‖^2 := by nlinarith [norm_nonneg z]
  have hb : 0 ≤ ‖z‖^2-1/16 := by nlinarith
  have hc : 0 ≤ ‖z-1‖^2-1/16 := by nlinarith
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul (show 4-‖z‖^2 ≤ 4 by nlinarith) (show ‖z‖^2-1/16 ≤ 4 by nlinarith) hb (by norm_num)) hc
  unfold planar
  nlinarith [norm_nonneg (z-1)]

private theorem planar_zero (z : ℂ) : planar z = 0 ↔
    ‖z‖ = 2 ∨ ‖z‖ = 1/4 ∨ ‖z-1‖ = 1/4 := by
  simp only [planar, div_eq_zero_iff, mul_eq_zero]
  have h := norm_nonneg z
  have h' := norm_nonneg (z-1)
  constructor <;> intro he
  · rcases he with ((h|h)|h)|h <;> first | left; nlinarith | right; left; nlinarith | right; right; nlinarith
  · rcases he with h|h|h <;> rw [h] <;> norm_num

/-- Smooth equation rounding the complete sharp pants-product boundary. -/
def equation (x : ℂ × ℝ) : ℝ := expNegInvGlue (x.2^2-1) - planar x.1

private theorem equation_smooth : ContDiff ℝ ∞ equation := by
  have h₀ : ContDiff ℝ ∞ (fun q : ℂ × ℝ ↦ ‖q.1‖^2) := (contDiff_norm_sq ℝ).comp contDiff_fst
  have h₁ : ContDiff ℝ ∞ (fun q : ℂ × ℝ ↦ ‖q.1-1‖^2) := (contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_const)
  exact (expNegInvGlue.contDiff.comp ((contDiff_snd.pow 2).sub contDiff_const)).sub
    ((((contDiff_const.sub h₀).mul (h₀.sub contDiff_const)).mul (h₁.sub contDiff_const)).div_const _)

private theorem height_bound {z : ℂ} {t : ℝ} (h : equation (z,t) ≤ 0) :
    z ∈ StandardMarking.compactPants ∧ t ∈ Icc (-2:ℝ) 2 := by
  change expNegInvGlue (t^2-1) - planar z ≤ 0 at h
  have hp := (planar_nonneg z).mp ((expNegInvGlue.nonneg _).trans (sub_nonpos.mp h))
  refine ⟨hp,?_⟩
  have hβ : (1:ℝ)/2 < expNegInvGlue 3 := by
    rw [expNegInvGlue, ite_eq_right (by norm_num : ¬ (3:ℝ) ≤ 0)]
    linarith [Real.add_one_le_exp (-(3:ℝ)⁻¹)]
  have he : t^2-1 < 3 := by
    by_contra! hn
    linarith [expNegInvGlue.monotone hn,planar_bound hp]
  exact ⟨by nlinarith [sq_nonneg (t+2)],by nlinarith [sq_nonneg (t-2)]⟩

private abbrev Level := {x : ℂ × ℝ // equation x = 0}

private instance : CompactSpace Level := by
  apply (isCompact_iff_compactSpace (s := {x : ℂ × ℝ | equation x = 0})).mp
  apply (StandardMarking.isCompact_compactPants.prod (isCompact_Icc (a := (-2:ℝ)) (b := 2))).of_isClosed_subset
    (isClosed_eq equation_smooth.continuous continuous_const)
  rintro ⟨z,t⟩ ht
  exact height_bound ht.le

private def clipped (t : ℝ) : I :=
  ⟨max 0 (min 1 ((t+1)/2)), le_max_left .., max_le zero_le_one (min_le_left ..)⟩

private theorem clipped_sides (t : ℝ) : (clipped t = 0 ↔ t ≤ -1) ∧ (clipped t = 1 ↔ 1 ≤ t) := by
  have h₀ : clipped t = 0 ↔ max 0 (min 1 ((t+1)/2)) = 0 := Subtype.ext_iff
  have h₁ : clipped t = 1 ↔ max 0 (min 1 ((t+1)/2)) = 1 := Subtype.ext_iff
  rw [h₀,h₁]
  constructor <;> constructor <;> intro h <;> grind

private theorem clipped_mid {t : ℝ} (hl : -1 ≤ t) (hu : t ≤ 1) :
    (clipped t).val = (t+1)/2 := by
  change max 0 (min 1 _) = _
  rw [min_eq_right (by linarith),max_eq_right (by linarith)]

private def toSharp (y : Level) : pantsProductBoundary := by
  let z : Pants := ⟨y.val.1,(height_bound y.property.le).1⟩
  let q := (z,clipped y.val.2)
  refine ⟨q,?_⟩
  by_cases lo : y.val.2 ≤ -1
  · exact Or.inl (Or.inl ((clipped_sides _).1.mpr lo))
  by_cases hi : 1 ≤ y.val.2
  · exact Or.inl (Or.inr (Or.inl ((clipped_sides _).2.mpr hi)))
  have hz : planar y.val.1 = 0 := by
    have he := sub_eq_zero.mp y.property
    exact he.symm.trans (expNegInvGlue.zero_of_nonpos (by nlinarith))
  rcases (planar_zero _).mp hz with h|h|h
  · exact Or.inr ((mem_outerWall q).mpr h)
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))

private theorem toSharp_cont : Continuous toSharp :=
  ((continuous_fst.comp continuous_subtypeVal).subtype_mk _ |>.prodMk
    ((show Continuous fun t : ℝ ↦ max 0 (min 1 ((t+1)/2)) by fun_prop).subtype_mk _ |>.comp
     (continuous_snd.comp continuous_subtypeVal))).subtype_mk _

private theorem glue_strict : StrictMonoOn expNegInvGlue (Ici 0) := by
  intro a ha b hb hab
  change (0:ℝ) ≤ a at ha
  rcases eq_or_lt_of_le ha with rfl | ha
  · simpa using expNegInvGlue.pos_of_pos hab
  · have hb' := ha.trans hab
    simp only [expNegInvGlue, ite_eq_right ha.not_ge, ite_eq_right hb'.not_ge]
    exact Real.exp_lt_exp.mpr (neg_lt_neg (inv_lt_inv₀ hb' ha |>.mpr hab))

private theorem level_height_inj {t u : ℝ} (hc : clipped t = clipped u)
    (hg : expNegInvGlue (t^2-1) = expNegInvGlue (u^2-1)) : t = u := by
  have hsq (ht : 1 ≤ t^2) (hu : 1 ≤ u^2) : t^2 = u^2 := by
    have := glue_strict.injOn (show t^2-1 ∈ Ici (0:ℝ) from sub_nonneg.mpr ht)
      (show u^2-1 ∈ Ici (0:ℝ) from sub_nonneg.mpr hu) hg
    linarith
  by_cases hl : t ≤ -1
  · have hu := (clipped_sides u).1.mp (hc.symm.trans ((clipped_sides _).1.mpr hl))
    have h := hsq (by nlinarith) (by nlinarith)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;> linarith
  by_cases hh : 1 ≤ t
  · have hu := (clipped_sides u).2.mp (hc.symm.trans ((clipped_sides _).2.mpr hh))
    have h := hsq (by nlinarith) (by nlinarith)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;> linarith
  have hu₀ : ¬u ≤ -1 := fun h ↦ hl ((clipped_sides t).1.mp (hc.trans ((clipped_sides _).1.mpr h)))
  have hu₁ : ¬1 ≤ u := fun h ↦ hh ((clipped_sides t).2.mp (hc.trans ((clipped_sides _).2.mpr h)))
  have h := congrArg Subtype.val hc
  rw [clipped_mid (by linarith) (by linarith),clipped_mid (by linarith) (by linarith)] at h
  linarith

private theorem toSharp_inj : Injective toSharp := by
  rintro ⟨⟨z,t⟩,ht⟩ ⟨⟨w,u⟩,hu⟩ h
  have hzw := congrArg (fun q : pantsProductBoundary ↦ q.val.1.val) h
  change z = w at hzw
  subst w
  have htu := congrArg (fun q : pantsProductBoundary ↦ q.val.2) h
  apply Subtype.ext
  exact Prod.ext rfl (level_height_inj htu ((sub_eq_zero.mp ht).trans (sub_eq_zero.mp hu).symm))

private theorem reaches {z : ℂ} (hz : z ∈ StandardMarking.compactPants) :
    ∃ t ∈ Icc (1:ℝ) 2, expNegInvGlue (t^2-1) = planar z := by
  have h : Continuous (fun t : ℝ ↦ expNegInvGlue (t^2-1)) :=
    (expNegInvGlue.contDiff (n := 1)).continuous.comp (by fun_prop)
  refine intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num) h.continuousOn ⟨?_,?_⟩
  · simpa using (planar_nonneg z).mpr hz
  · change planar z ≤ expNegInvGlue (2^2-1)
    norm_num [expNegInvGlue]
    linarith [planar_bound hz,Real.add_one_le_exp (-(3:ℝ)⁻¹)]

private theorem toSharp_surj : Surjective toSharp := by
  rintro ⟨⟨z,t⟩,hx⟩
  have hz := z.property
  obtain ⟨u,hu,he⟩ := reaches hz
  by_cases h₀ : t = 0
  · refine ⟨⟨(z.val,-u),?_⟩,Subtype.ext (Prod.ext rfl ?_)⟩
    · change expNegInvGlue ((-u)^2-1)-planar z.val = 0
      rw [neg_sq,he,sub_self]
    · exact ((clipped_sides _).1.mpr (by linarith [hu.1])).trans h₀.symm
  by_cases h₁ : t = 1
  · refine ⟨⟨(z.val,u),sub_eq_zero.mpr he⟩,Subtype.ext (Prod.ext rfl ?_)⟩
    exact ((clipped_sides _).2.mpr hu.1).trans h₁.symm
  have hf : planar z.val = 0 := by
    refine (planar_zero _).mpr ?_
    rcases hx with (hh|hh|hh|hh)|hh
    · exact (h₀ hh).elim
    · exact (h₁ hh).elim
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr hh)
    · exact Or.inl ((mem_outerWall _).mp hh)
  have hlo : -1 ≤ 2*t.val-1 := by linarith [t.property.1]
  have hhi : 2*t.val-1 ≤ 1 := by linarith [t.property.2]
  refine ⟨⟨(z.val,2*t.val-1),?_⟩,Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
  · change expNegInvGlue ((2*t.val-1)^2-1)-planar z.val = 0
    rw [hf,sub_zero]
    exact expNegInvGlue.zero_of_nonpos (by nlinarith)
  · change (clipped (2*t.val-1)).val = t.val
    rw [clipped_mid hlo hhi]
    ring

private def sharpEquiv : Level ≃ₜ pantsProductBoundary :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toSharp ⟨toSharp_inj,toSharp_surj⟩) toSharp_cont

private def center : Fin 3 → ℂ := ![0,0,1]
private def radius : Fin 3 → ℝ := ![2,1/4,1/4]
private def factor (i : Fin 3) (z : ℂ) : ℝ := ‖z-center i‖^2 - (radius i)^2

private theorem factor_smooth (i : Fin 3) : ContDiff ℝ ∞ (factor i) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const

private theorem factorization (z : ℂ) : -planar z = (∏ i : Fin 3, factor i z)/1024 := by
  simp [factor,center,radius,planar,Fin.prod_univ_three]
  ring

private theorem radius_pos (i : Fin 3) : 0 < radius i := by fin_cases i <;> norm_num [radius]

private theorem factor_zero (i : Fin 3) (z : ℂ) :
    factor i z = 0 ↔ ‖z-center i‖ = radius i := by
  unfold factor
  constructor
  · intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h) with h | h <;> linarith [radius_pos i,norm_nonneg (z-center i)]
  · intro h
    rw [h,sub_self]

private theorem factor_distinct {i j : Fin 3} (hij : i ≠ j) {z : ℂ}
    (hi : factor i z = 0) : factor j z ≠ 0 := by
  intro hj
  rw [factor_zero] at hi hj
  obtain ⟨ha,hb,hc⟩ := radial z
  fin_cases i <;> fin_cases j <;> norm_num [center,radius] at * <;> linarith

private theorem factor_regular (i : Fin 3) (z : ℂ) (hz : factor i z = 0) :
    IsRegularPoint 𝓘(ℝ,ℂ) 𝓘(ℝ) (factor i) z := by
  have hr := (isRegularValue_norm_sub_sq (center i) (pow_ne_zero 2 (radius_pos i).ne')).isRegularPoint
    (x := z) (sub_eq_zero.mp hz)
  rw [isRegularPoint_iff_surjective_fderiv] at hr ⊢
  unfold factor
  rw [fderiv_sub_const]
  exact hr

private theorem planar_regular (z : ℂ) (hz : planar z = 0) :
    IsRegularPoint 𝓘(ℝ,ℂ) 𝓘(ℝ) (fun u ↦ -planar u) z := by
  have hprod : ∏ i : Fin 3, factor i z = 0 := by
    have := factorization z; rw [hz,neg_zero] at this; linarith
  obtain ⟨i,-,hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  let g (u : ℂ) := (∏ j ∈ Finset.univ.erase i, factor j u)/1024
  have he : (fun u ↦ -planar u) = (factor i)*g := by
    funext u
    rw [factorization,← Finset.mul_prod_erase Finset.univ (fun j ↦ factor j u) (Finset.mem_univ i)]
    simp only [Pi.mul_apply,g]
    ring
  have hg : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ g :=
    (ContMDiff.prod fun j _ ↦ (factor_smooth j).contMDiff).div_const _
  have hn : g z ≠ 0 := div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦
    factor_distinct (Finset.mem_erase.mp hj).1.symm hi) (by norm_num)
  rw [he]
  exact ExoticS4.Movie.regularPoint_mul_of_zero ((factor_smooth i).contMDiff z) (hg z) hi hn (factor_regular i z hi)

/-- Zero is a regular value of the rounding equation, including the junctions
of the vertical walls with the two graph faces. -/
theorem equation_regular : IsRegularValue 𝓘(ℝ,ℂ × ℝ) 𝓘(ℝ) equation 0 := by
  rw [isRegularValue_iff]
  rintro ⟨z,t⟩ ht
  have hd : MDifferentiableAt 𝓘(ℝ,ℂ × ℝ) 𝓘(ℝ) equation (z,t) := equation_smooth.contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  by_cases h : t^2-1 ≤ 0
  · have hb := expNegInvGlue.zero_of_nonpos h
    have hz : planar z = 0 := by
      change expNegInvGlue (t^2-1)-planar z = 0 at ht
      linarith
    have hr : IsRegularPoint 𝓘(ℝ,ℂ) 𝓘(ℝ) (equation ∘ fun u : ℂ ↦ (u,t)) z := by
      simpa only [Function.comp_def,equation,hb,zero_sub] using planar_regular z hz
    exact hr.of_comp hd ((contDiff_id.prodMk contDiff_const).contMDiff.mdifferentiableAt (n := ∞) (by simp))
  · have hp : 0 < t^2-1 := lt_of_not_ge h
    have hdg (v : ℝ) : HasDerivAt expNegInvGlue (v⁻¹^2*expNegInvGlue v) v := by
      simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1:Polynomial ℝ) v
    have hdt : HasDerivAt (equation ∘ fun s : ℝ ↦ (z,s))
        (((t^2-1)⁻¹^2*expNegInvGlue (t^2-1))*(2*t)) t := by
      simpa [equation,Function.comp_def] using (((hdg _).comp t (((hasDerivAt_id t).pow 2).sub_const 1)).sub_const (planar z))
    have hr : IsRegularPoint 𝓘(ℝ) 𝓘(ℝ) (equation ∘ fun s : ℝ ↦ (z,s)) t :=
      isRegularPoint_iff.mpr ((hdt.isInvertible_mfderiv (mul_ne_zero (mul_ne_zero
        (pow_ne_zero _ (inv_ne_zero hp.ne')) (expNegInvGlue.pos_of_pos hp).ne')
        (mul_ne_zero (by norm_num) (by intro ht; subst t; norm_num at hp)))).surjective)
    exact hr.of_comp hd ((contDiff_const.prodMk contDiff_id).contMDiff.mdifferentiableAt (n := ∞) (by simp))

/-- The oriented compact pants thickening with rounded horizontal faces. -/
def Solid : Set (ℂ × ℝ) := {x | equation x ≤ 0}

private theorem dim : Module.finrank ℝ (ℂ × ℝ) = 2+1 := by simp [Module.finrank_prod]

instance : ChartedSpace (EuclideanHalfSpace (2+1)) Solid :=
  scalarRegularSublevelChartedSpace (equation_smooth.contMDiff.of_le (by simp)) equation_regular dim

instance : IsManifold (𝓡∂ (2+1)) ∞ Solid :=
  isManifold_scalarRegularSublevel equation_regular dim (by simp) equation_smooth.contMDiff

instance : CompactSpace Solid := by
  apply (isCompact_iff_compactSpace (s := Solid)).mp
  exact (StandardMarking.isCompact_compactPants.prod (isCompact_Icc (a := (-2:ℝ)) (b := 2))).of_isClosed_subset
    (isClosed_le equation_smooth.continuous continuous_const) (fun x hx ↦ height_bound hx)

/-- The entire oriented smooth boundary maps to the five original faces by clipping the height. -/
def boundaryHomeomorph : (𝓡∂ (2+1)).boundary Solid ≃ₜ pantsProductBoundary :=
  (scalarRegularSublevelBoundaryHomeomorph (equation_smooth.contMDiff.of_le (by simp)) equation_regular dim).trans sharpEquiv

/-- Outward-normal-first orientation inherited from the standard real three-space. -/
def boundaryOrientation : TauCeti.Manifold.Orientation (𝓡 2) ((𝓡∂ (2+1)).boundary Solid) (Fin 2) :=
  TauCeti.boundaryOrientation
    ((TauCeti.Manifold.Orientation.model (((Complex.basisOneI.prod (Module.Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv).orientation) (by simp [Module.finrank_prod])).scalarRegularSublevel
      (equation_smooth.contMDiff.of_le (by simp)) equation_regular dim)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.PantsRounding
