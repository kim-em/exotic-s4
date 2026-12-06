import ExoticS4.Paper.Manifold.AEndOrbits
import ExoticS4.Paper.Manifold.TableOneHomology
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Topology.Circle.Degree

/-!
# The regular circle loops in the A-end collar

The A-end model is path connected. The orbit loops at any two points
are joined by the cylinder obtained by moving their initial points
along a path (X l.492–504, 587).
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar

private abbrev orbitPants := {c : ℂ // c ∈ ({0, 4} : Set ℂ)ᶜ}
private abbrev puncturedDisk := ↥(Metric.ball (0 : ℂ) 1 \ {0})

private theorem orbitPants_pathConnected : PathConnectedSpace orbitPants :=
  isPathConnected_iff_pathConnectedSpace.mp (by
    exact ((Set.toFinite _).countable).isPathConnected_compl_of_one_lt_rank (E := ℂ)
      (by simp [Complex.rank_real_complex]))

private theorem puncturedDisk_pathConnected : PathConnectedSpace puncturedDisk :=
  isPathConnected_iff_pathConnectedSpace.mp
    (TauCeti.isPathConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex])
      (0 : ℂ) (r := 1) zero_lt_one)

private def orbitFirst (p : puncturedDisk × orbitPants) : ℂ :=
  (p.1 : ℂ) * (Real.sqrt ‖(p.2 : ℂ)‖ : ℝ)

private theorem orbitFirst_ne (p : puncturedDisk × orbitPants) : orbitFirst p ≠ 0 := by
  have hp : (p.2 : ℂ) ≠ 0 := fun h ↦ p.2.property (by simp [h])
  exact mul_ne_zero p.1.property.2
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr hp)).ne')

private theorem orbitFirst_normSq (p : puncturedDisk × orbitPants) :
    ‖orbitFirst p‖ ^ 2 = ‖(p.1 : ℂ)‖ ^ 2 * ‖(p.2 : ℂ)‖ := by
  rw [orbitFirst, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (norm_nonneg _)]

private def collarParam : C(puncturedDisk × orbitPants, aEndModelRegion) :=
  ⟨fun p ↦ ⟨(orbitFirst p, (p.2 : ℂ) / orbitFirst p ^ 2), by
    have hp₀ : (p.2 : ℂ) ≠ 0 := fun h ↦ p.2.property (by simp [h])
    have hf₀ := orbitFirst_ne p
    refine ⟨?_, hf₀, ?_⟩
    · rw [norm_div, norm_pow, orbitFirst_normSq]
      have hn : 0 < ‖(p.1 : ℂ)‖ := norm_pos_iff.mpr p.1.property.2
      have hlt : ‖(p.1 : ℂ)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using p.1.property.1
      rw [lt_div_iff₀ (mul_pos (sq_pos_of_pos hn) (norm_pos_iff.mpr hp₀)), one_mul]
      exact (mul_lt_iff_lt_one_left (norm_pos_iff.mpr hp₀)).2 (by nlinarith)
    · change orbitFirst p ^ 2 * ((p.2 : ℂ) / orbitFirst p ^ 2) ≠ 4
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hf₀)]
      exact fun h ↦ p.2.property (by simp [h])⟩, by
    have hf : Continuous orbitFirst := by unfold orbitFirst; fun_prop
    have hs : Continuous (fun p : puncturedDisk × orbitPants ↦ (p.2 : ℂ)) :=
      continuous_subtypeVal.comp continuous_snd
    exact (hf.prodMk (hs.div (hf.pow 2) (fun p ↦ pow_ne_zero 2 (orbitFirst_ne p)))).subtype_mk _⟩

private theorem collarParam_surjective : Function.Surjective collarParam := by
  intro p
  let c := p.val.1 ^ 2 * p.val.2
  have h₁ := p.property.2.1
  have h₂ : p.val.2 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans p.property.1)
  have hc₀ : c ≠ 0 := mul_ne_zero (pow_ne_zero 2 h₁) h₂
  have hs : 0 < Real.sqrt ‖c‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hc₀)
  have hs₀ : ((Real.sqrt ‖c‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hc : ‖c‖ = ‖p.val.1‖ ^ 2 * ‖p.val.2‖ := by simp [c, norm_pow]
  have hlt : ‖p.val.1 / ((Real.sqrt ‖c‖ : ℝ) : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_lt_one hs]
    have hsq : ‖p.val.1‖ ^ 2 < ‖c‖ := by
      rw [hc]
      exact lt_mul_of_one_lt_right (sq_pos_of_pos (norm_pos_iff.mpr h₁)) p.property.1
    nlinarith [Real.sq_sqrt (norm_nonneg c), norm_nonneg p.val.1]
  let r : puncturedDisk := ⟨p.val.1 / (Real.sqrt ‖c‖ : ℝ), by
    constructor
    · simpa [Metric.mem_ball, dist_zero_right] using hlt
    · exact div_ne_zero h₁ hs₀⟩
  let s : orbitPants := ⟨c, by
    simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using
      (And.intro hc₀ p.property.2.2)⟩
  have hfirst : orbitFirst (r, s) = p.val.1 := div_mul_cancel₀ _ hs₀
  refine ⟨(r, s), Subtype.ext (Prod.ext hfirst ?_)⟩
  change c / orbitFirst (r, s) ^ 2 = p.val.2
  rw [hfirst]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 h₁)

theorem aEndModelRegion_pathConnected : PathConnectedSpace aEndModelRegion := by
  let := puncturedDisk_pathConnected
  let := orbitPants_pathConnected
  rw [pathConnectedSpace_iff_univ, ← range_eq_univ.mpr collarParam_surjective]
  exact isPathConnected_range collarParam.continuous

private theorem orbitMove_continuous :
    Continuous (fun p : Circle × aEndModelRegion ↦ aEndOrbitMove p.1 p.2) := by
  change Continuous (fun p : Circle × aEndModelRegion ↦
    (⟨((p.1 : ℂ) * p.2.val.1, p.2.val.2 / (p.1 : ℂ) ^ 2), _⟩ : aEndModelRegion))
  have hu : Continuous (fun p : Circle × aEndModelRegion ↦ (p.1 : ℂ)) :=
    (show Continuous (fun u : Circle ↦ (u : ℂ)) from continuous_subtypeVal).comp continuous_fst
  have ha : Continuous (fun p : Circle × aEndModelRegion ↦ p.2.val.1) :=
    continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)
  have hw : Continuous (fun p : Circle × aEndModelRegion ↦ p.2.val.2) :=
    continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)
  exact ((hu.mul ha).prodMk (hw.div (hu.pow 2)
    (fun p ↦ pow_ne_zero 2 p.1.coe_ne_zero))).subtype_mk _

/-- The positively parametrized regular orbit in the global A-end model. -/
def aEndRegularOrbit (p : aEndModelRegion) : Path p p where
  toFun t := aEndOrbitMove (Circle.expLoop t) p
  continuous_toFun := orbitMove_continuous.comp (Circle.expLoop.continuous.prodMk continuous_const)
  source' := by
    change Circle.expLoop 0 • p = p
    rw [Path.source, one_smul]
  target' := by
    change Circle.expLoop 1 • p = p
    rw [Path.target, one_smul]

/-- A path between the marked points transports their regular orbit loops by
conjugation, directly in the global A-end collar (X l.492–504). -/
theorem aEndRegularOrbit_transport {p q : aEndModelRegion} (τ : Path p q) :
    (τ.trans (aEndRegularOrbit q)).Homotopic ((aEndRegularOrbit p).trans τ) := by
  let H : C(I × I, aEndModelRegion) :=
    ⟨fun s ↦ aEndOrbitMove (Circle.expLoop s.2) (τ s.1),
      orbitMove_continuous.comp ((Circle.expLoop.continuous.comp continuous_snd).prodMk
        (τ.continuous.comp continuous_fst))⟩
  refine homotopic_of_square H τ (aEndRegularOrbit q) (aEndRegularOrbit p) τ ?_ ?_ ?_ ?_
  · intro t
    change τ t = (Circle.expLoop 0) • τ t
    rw [Path.source, one_smul]
  · intro t
    change aEndOrbitMove (Circle.expLoop t) q = aEndOrbitMove (Circle.expLoop t) (τ 1)
    rw [Path.target]
  · intro t
    change aEndOrbitMove (Circle.expLoop t) p = aEndOrbitMove (Circle.expLoop t) (τ 0)
    rw [Path.source]
  · intro t
    change τ t = (Circle.expLoop 1) • τ t
    rw [Path.target, one_smul]

/-- The inverse of the actual A-end chart as a continuous map into `O`. -/
def aEndModelInCore : C(aEndModelRegion, OSpace) :=
  ⟨fun p ↦ aEndChart.symm p, aEndChart.continuousOn_symm.comp_continuous continuous_subtypeVal
    (fun p ↦ aEndChart_target.symm ▸ p.property)⟩

private theorem basedLoop_nested {X : Type} [TopologicalSpace X] {x y z : X}
    (τ : Path x y) (connector : Path y z) (γ : Path z z) :
    (basedLoop τ (basedLoop connector γ)).Homotopic (basedLoop (τ.trans connector) γ) := by
  rw [← Path.Homotopic.Quotient.eq]
  simp [basedLoop, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

/-- The regular orbit class is unchanged when the basing tail is extended
along a path in the A-end model (X l.492–504, 587). -/
theorem aEndRegularOrbit_coreClass_transport {p q : aEndModelRegion} (τ : Path p q)
    (β : Path oBase (aEndModelInCore p)) :
    oLoopClass (basedLoop (β.trans (τ.map aEndModelInCore.continuous))
      ((aEndRegularOrbit q).map aEndModelInCore.continuous)) =
    oLoopClass (basedLoop β ((aEndRegularOrbit p).map aEndModelInCore.continuous)) := by
  let connector := τ.map aEndModelInCore.continuous
  let γ := (aEndRegularOrbit p).map aEndModelInCore.continuous
  let δ := (aEndRegularOrbit q).map aEndModelInCore.continuous
  have h : (connector.trans δ).Homotopic (γ.trans connector) := by
    rw [← Path.map_trans, ← Path.map_trans]
    exact (aEndRegularOrbit_transport τ).map aEndModelInCore
  have h' : (basedLoop connector δ).Homotopic γ := by
    apply (h.hcomp (Path.Homotopic.refl connector.symm)).trans
    rw [← Path.Homotopic.Quotient.eq]
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  have h'' := (basedLoop_nested β connector δ).symm.trans (basedLoop_homotopic β h')
  exact congrArg (fun g ↦ (ospaceHurewicz g).toAdd) (pathClass_eq h'')

private theorem farTwists_fixed (z : ℂ) (hz : 4 < ‖z - 1‖) :
    rightHalfTwist z = z ∧ fullTwist (-1) z = z ∧ aEndReturn z = z := by
  have h₂ : 2 < ‖z - 2‖ := by
    have h := norm_add_le (z - 2) (1 : ℂ)
    rw [show z - 2 + 1 = z - 1 by ring, norm_one] at h
    linarith
  have h₀ : 2 < ‖z‖ := by
    have h := norm_sub_le z (1 : ℂ)
    rw [norm_one] at h
    linarith
  have hs₂ : (2 : ℝ) ^ 2 ≤ Complex.normSq (z - 2) := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (z - 2)]
  have hs₀ : (2 : ℝ) ^ 2 ≤ Complex.normSq (z - 0) := by
    rw [sub_zero, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hfull := fullTwist_of_outer (-1) hs₂
  exact ⟨twist_of_ge 2 _ twistProfile_lt hs₂, hfull,
    by rw [aEndReturn, hfull, halfTwist_of_outer (-1) hs₀]⟩

/-- The two original slit charts read the exact far-exterior coordinate in
the model of seam 3. The left root branch applies the framed clockwise
rotation about the middle puncture. The right branch in the second block
leaves the exterior coordinate unchanged (X l.492–504, 525–530). -/
theorem aEndSector_far (K : AEndFramedIsotopy) :
    ∃ R : ℝ, 4 < R ∧ ∀ w g : ℂ, R ≤ ‖g - 1‖ →
      let f := 1 + (g - 1) *
        Complex.exp (-((aEndAngle (Real.smoothTransition (aEndClock w)) : ℂ) * Complex.I))
      aEndFirstSector K w g = f ∧ aEndSecondSector K w g = if w.re < 1 / 2 then f else g := by
  obtain ⟨ε, R, hε, hR, hinner, hou⟩ := K.germs
  refine ⟨R, hR, fun w g hg ↦ ?_⟩
  let f := 1 + (g - 1) *
    Complex.exp (-((aEndAngle (Real.smoothTransition (aEndClock w)) : ℂ) * Complex.I))
  have hm : K.motion.atTime (aEndClock w) g = f := hou _ _ hg
  have hn : ‖f - 1‖ = ‖g - 1‖ := by
    unfold f
    rw [add_sub_cancel_left, norm_mul, ← neg_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  obtain ⟨hr, hc, hb⟩ := farTwists_fixed f (hn.symm ▸ hR.trans_le hg)
  have hg' := (farTwists_fixed g (hR.trans_le hg)).1
  change aEndFirstSector K w g = f ∧
    aEndSecondSector K w g = if w.re < 1 / 2 then f else g
  constructor
  · simp only [aEndFirstSector, hm, hr, hc, hb, ite_self]
  · simp only [aEndSecondSector, hm, hr, hb, hg']

end ExoticS4.KnotBar
