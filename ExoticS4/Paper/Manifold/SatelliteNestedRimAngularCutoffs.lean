import ExoticS4.Lib.Topology.CurveCollarSetup
import ExoticS4.Paper.Manifold.SatelliteOuterRimProtectedSlabCoordinates

/-!
# Nested angular arcs and cutoffs for the regular rim patches

On each side of the separating line, a compact interval of lifted angles covers
the rim outside the preferred collar margin. A larger interval allows a smooth
cutoff whose transition lies within that margin (X, lines 652–656 and 864–883).
-/

open TauCeti Set Topology
open scoped ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open ExoticS4.CurveCollar

private def rimAngleCenter (b : Bool) : ℝ := if b then 0 else Real.pi
private def rimAngleSign (b : Bool) : ℝ := if b then 1 else -1

/-- Signed distance of the native rim phase from the line of real part `1 / 4`,
with the positive side selected by `b` (X, lines 652–656 and 864–883). -/
def rimAngleSide (b : Bool) (w : Circle) : ℝ :=
  rimAngleSign b * ((w : ℂ).re - 1 / 4)

/-- Positive signed distance characterizes the corresponding open half-plane
(X, lines 652–656 and 864–883). -/
theorem rimAngleSide_pos_iff (b : Bool) (w : Circle) :
    0 < rimAngleSide b w ↔
      if b then 1 / 4 < (w : ℂ).re else (w : ℂ).re < 1 / 4 := by
  cases b <;> simp [rimAngleSide, rimAngleSign, sub_pos]

private abbrev rimAngleInterval (b : Bool) (r : ℝ) : Set ℝ :=
  Icc (rimAngleCenter b - r) (rimAngleCenter b + r)

private theorem rimAngleRe (b : Bool) (t : ℝ) :
    rimAngleSign b * (Circle.exp (rimAngleCenter b + t) : ℂ).re = Real.cos t := by
  cases b <;>
    simp [rimAngleSign, rimAngleCenter, Circle.coe_exp, Complex.exp_mul_I,
      Complex.cos_ofReal_re]

private theorem rimAngleSide_exp (b : Bool) (θ : ℝ) :
    rimAngleSide b (Circle.exp θ) =
      Real.cos (θ - rimAngleCenter b) - rimAngleSign b / 4 := by
  have hc := rimAngleRe b (θ - rimAngleCenter b)
  rw [show rimAngleCenter b + (θ - rimAngleCenter b) = θ by ring] at hc
  rw [rimAngleSide, mul_sub, hc]
  ring

private theorem rimAngleInterval_iff (b : Bool) (θ r : ℝ) :
    θ ∈ rimAngleInterval b r ↔ |θ - rimAngleCenter b| ≤ r := by
  rw [abs_le]
  exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩

private theorem rimAngleInterval_exp_injOn (b : Bool) {r : ℝ} (hr : r < Real.pi) :
    InjOn Circle.exp (rimAngleInterval b r) := by
  intro x hx y hy hxy
  have h : Circle.exp (x - rimAngleCenter b) = Circle.exp (y - rimAngleCenter b) := by
    simpa [sub_eq_add_neg, Circle.exp_add] using
      congrArg (fun z : Circle ↦ z * Circle.exp (-rimAngleCenter b)) hxy
  have hb (z : ℝ) (hz : z ∈ rimAngleInterval b r) :
      z - rimAngleCenter b ∈ Ioc (-Real.pi) Real.pi := by
    rcases abs_le.mp ((rimAngleInterval_iff b z r).mp hz) with ⟨hl, hu⟩
    exact ⟨by linarith, hu.trans hr.le⟩
  have he := (Circle.invOn_arg_exp.1.injOn) (hb _ hx) (hb _ hy) h
  linarith

private theorem rimAngleInterval_level (b : Bool) {δ : ℝ}
    (hlo : -1 < rimAngleSign b / 4 + δ) (hhi : rimAngleSign b / 4 + δ < 1) :
    Circle.exp '' rimAngleInterval b (Real.arccos (rimAngleSign b / 4 + δ)) =
      {w | δ ≤ rimAngleSide b w} := by
  let a := Real.arccos (rimAngleSign b / 4 + δ)
  have hcos : Real.cos a = rimAngleSign b / 4 + δ := Real.cos_arccos hlo.le hhi.le
  have ha : a ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  ext w
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hab := (rimAngleInterval_iff b θ a).mp hθ
    have harg : |θ - rimAngleCenter b| ∈ Icc 0 Real.pi :=
      ⟨abs_nonneg _, hab.trans ha.2⟩
    have hle := Real.strictAntiOn_cos.antitoneOn harg ha hab
    rw [Real.cos_abs, hcos] at hle
    change δ ≤ rimAngleSide b (Circle.exp θ)
    rw [rimAngleSide_exp]
    linarith
  · intro hw
    let v := (Circle.exp (rimAngleCenter b))⁻¹ * w
    let x := Complex.arg (v : ℂ)
    let θ := rimAngleCenter b + x
    have hexp : Circle.exp θ = w := by
      rw [show θ = rimAngleCenter b + x from rfl, Circle.exp_add]
      change Circle.exp (rimAngleCenter b) * Circle.exp (Complex.arg (v : ℂ)) = w
      rw [Circle.exp_arg]
      simp [v]
    have hx : |x| ∈ Icc 0 Real.pi :=
      ⟨abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩
    have hle : Real.cos a ≤ Real.cos |x| := by
      change δ ≤ rimAngleSide b w at hw
      rw [← hexp, rimAngleSide_exp, show θ - rimAngleCenter b = x by dsimp [θ]; ring] at hw
      rw [hcos, Real.cos_abs]
      linarith
    have hax : |x| ≤ a := (Real.strictAntiOn_cos.le_iff_ge ha hx).mp hle
    refine ⟨θ, (rimAngleInterval_iff b θ a).mpr ?_, hexp⟩
    simpa [θ] using hax

/-- Given a strict rim side `b` and `0 < ε < 1 / 8`, there are nested compact
intervals of lifted angles. The inner interval covers the phases at signed distance
at least `ε`. The outer interval stays on the strict side, and its points outside the open
inner interval have distance less than `ε`. The cutoff is locally constant
at one on the closed inner interval and at zero at both outer endpoints
(X, lines 652–656 and 864–883). -/
theorem exists_nested_regularRim_angularCutoff (b : Bool) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < 1 / 8) :
    ∃ (l l' u' u : ℝ) (η : ℝ → ℝ),
      l < l' ∧ l' < u' ∧ u' < u ∧ u - l < 2 * Real.pi ∧
      InjOn Circle.exp (Icc l u) ∧ ContDiff ℝ ∞ η ∧ (∀ t, η t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc l' u', ∀ᶠ θ in 𝓝 t, η θ = 1) ∧
      (∀ᶠ θ in 𝓝 l, η θ = 0) ∧ (∀ᶠ θ in 𝓝 u, η θ = 0) ∧
      (∀ w : Circle, ε ≤ rimAngleSide b w → w ∈ Circle.exp '' Icc l' u') ∧
      (∀ θ ∈ Icc l u, 0 < rimAngleSide b (Circle.exp θ)) ∧
      ∀ θ ∈ Icc l u, θ ∉ Ioo l' u' →
        |(Circle.exp θ : ℂ).re - 1 / 4| < ε := by
  let c := rimAngleCenter b
  let q := rimAngleSign b / 4
  let a := Real.arccos (q + 3 * ε / 4)
  let a₁ := Real.arccos (q + ε / 2)
  let b₁ := Real.arccos (q + ε / 4)
  let d := Real.arccos (q + ε / 8)
  have hq : -(1 / 4 : ℝ) ≤ q ∧ q ≤ 1 / 4 := by
    cases b <;> norm_num [q, rimAngleSign]
  have bounds {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ ε) : -1 < q + x ∧ q + x < 1 :=
    ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have ha₀ : 0 < a := Real.arccos_pos.mpr (bounds (by positivity) (by linarith)).2
  have haa₁ : a < a₁ :=
    Real.arccos_lt_arccos (bounds (by positivity) (by linarith)).1.le (by linarith)
      (bounds (by positivity) (by linarith)).2.le
  have ha₁b₁ : a₁ < b₁ :=
    Real.arccos_lt_arccos (bounds (by positivity) (by linarith)).1.le (by linarith)
      (bounds (by positivity) (by linarith)).2.le
  have hb₁d : b₁ < d :=
    Real.arccos_lt_arccos (bounds (by positivity) (by linarith)).1.le (by linarith)
      (bounds (by positivity) (by linarith)).2.le
  have had : a < d := haa₁.trans (ha₁b₁.trans hb₁d)
  have hd₀ := ha₀.trans had
  have hdπ : d < Real.pi := Real.arccos_lt_pi.mpr (bounds (by positivity) (by linarith)).1
  let η (θ : ℝ) := smoothCutoff (a₁ ^ 2) (b₁ ^ 2) ((θ - c) ^ 2)
  have hab : a₁ ^ 2 < b₁ ^ 2 := by nlinarith [ha₀.trans haa₁]
  have ηzero {θ : ℝ} (hθ : b₁ < |θ - c|) : η θ = 0 := by
    apply smoothCutoff_eq_zero hab
    nlinarith [sq_abs (θ - c), ha₀.trans (haa₁.trans ha₁b₁)]
  have he1 : (c - d) - c = -d := by ring
  have he2 : (c + d) - c = d := by ring
  refine ⟨c - d, c - a, c + a, c + d, η, by linarith, by linarith, by linarith,
    by linarith, rimAngleInterval_exp_injOn b hdπ,
    (contDiff_smoothCutoff _ _).comp ((contDiff_id.sub contDiff_const).pow 2),
    fun θ ↦ ⟨smoothCutoff_nonneg _ _ _, smoothCutoff_le_one _ _ _⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ hθ
    have hθa := (rimAngleInterval_iff b θ a).mp hθ
    have hθa₁ : |θ - c| < a₁ := hθa.trans_lt haa₁
    have hcont : Continuous fun x : ℝ ↦ |x - c| :=
      continuous_abs.comp (continuous_id.sub continuous_const)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hθa₁)] with x hx
    apply smoothCutoff_eq_one hab
    change |x - c| < a₁ at hx
    nlinarith [sq_abs (x - c), abs_nonneg (x - c)]
  · have hleft : b₁ < |(c - d) - c| := by simpa only [he1, abs_neg, abs_of_pos hd₀] using hb₁d
    exact Filter.mem_of_superset ((continuous_abs.comp
      (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds hleft)) fun θ hθ ↦ ηzero hθ
  · have hright : b₁ < |(c + d) - c| := by simpa only [he2, abs_of_pos hd₀] using hb₁d
    exact Filter.mem_of_superset ((continuous_abs.comp
      (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds hright)) fun θ hθ ↦ ηzero hθ
  · intro w hw
    change w ∈ Circle.exp '' rimAngleInterval b a
    rw [rimAngleInterval_level b (δ := 3 * ε / 4)
      (bounds (by positivity) (by linarith)).1 (bounds (by positivity) (by linarith)).2]
    exact (by linarith : 3 * ε / 4 ≤ ε).trans hw
  · intro θ hθ
    have hm : Circle.exp θ ∈ Circle.exp '' rimAngleInterval b d := ⟨θ, hθ, rfl⟩
    rw [rimAngleInterval_level b (δ := ε / 8)
      (bounds (by positivity) (by linarith)).1 (bounds (by positivity) (by linarith)).2] at hm
    exact (show 0 < ε / 8 by positivity).trans_le hm
  · intro θ hθ hθ'
    have hθd := (rimAngleInterval_iff b θ d).mp hθ
    have hreg : |θ - c| ∈ Icc 0 Real.pi := ⟨abs_nonneg _, hθd.trans hdπ.le⟩
    have hθa : a ≤ |θ - c| := by
      by_contra hn
      apply hθ'
      obtain ⟨hl, hu⟩ := abs_lt.mp (lt_of_not_ge hn)
      exact ⟨by linarith, by linarith⟩
    have hcos := Real.strictAntiOn_cos.antitoneOn
      (show a ∈ Icc 0 Real.pi from ⟨ha₀.le, Real.arccos_le_pi _⟩) hreg hθa
    have he := Real.cos_arccos
      (bounds (by positivity : 0 ≤ 3 * ε / 4) (by linarith)).1.le
      (bounds (by positivity : 0 ≤ 3 * ε / 4) (by linarith)).2.le
    rw [Real.cos_abs, show Real.cos a = q + 3 * ε / 4 from he] at hcos
    have hs : rimAngleSide b (Circle.exp θ) ≤ 3 * ε / 4 := by
      rw [rimAngleSide_exp]
      exact sub_le_iff_le_add.mpr (by simpa [c, q, add_comm] using hcos)
    have hnonneg : 0 ≤ rimAngleSide b (Circle.exp θ) := by
      have hm : Circle.exp θ ∈ Circle.exp '' rimAngleInterval b d := ⟨θ, hθ, rfl⟩
      rw [rimAngleInterval_level b (δ := ε / 8)
        (bounds (by positivity) (by linarith)).1 (bounds (by positivity) (by linarith)).2] at hm
      exact (by positivity : 0 ≤ ε / 8).trans hm
    have heq : |(Circle.exp θ : ℂ).re - 1 / 4| = rimAngleSide b (Circle.exp θ) := by
      cases b
      · simp only [rimAngleSide, rimAngleSign, Bool.false_eq_true, ite_false, neg_one_mul]
          at hnonneg ⊢
        exact abs_of_nonpos (neg_nonneg.mp hnonneg)
      · simp only [rimAngleSide, rimAngleSign, ite_true, one_mul] at hnonneg ⊢
        exact abs_of_nonneg hnonneg
    rw [heq]
    exact hs.trans_lt (by linarith)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
