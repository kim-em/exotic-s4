import ExoticS4.Paper.Manifold.PantsDegree
import TauCeti.Geometry.Manifold.Diffeomorph.Germ

/-!
# Straightening the finite marked Möbius coordinates

The satellite pants chart is Möbius on both meridian banks. Two
orientation-preserving germs at the finite punctures turn those exact
coordinates into linear circles. Palais extension realizes both germs
simultaneously, with disjoint supports away from the external end
(X l.652–656, 864–883).
-/

open Filter Metric Set Topology
open scoped ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.PantsShear

private def straightenZero (z : ℂ) := z / (1-z)
private def straightenOne (z : ℂ) := 2-z⁻¹

private theorem det_one_of_deriv {g : ℂ → ℂ} {a : ℂ} (h : HasDerivAt g 1 a) :
    0 < (fderiv ℝ g a).det := by
  have he : HasFDerivAt g (ContinuousLinearMap.id ℝ ℂ) a := by
    convert (h.hasFDerivAt.restrictScalars ℝ) using 1
    ext x; simp
  change 0 < (fderiv ℝ g a).toLinearMap.det
  rw [he.fderiv]
  change 0 < (LinearMap.id : ℂ →ₗ[ℝ] ℂ).det
  simp

private theorem zero_germ :
    ∃ (e : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ), e 0 = 0 ∧ EqOn e id (ball 0 (1/3))ᶜ ∧
      ⇑e =ᶠ[𝓝 0] straightenZero := by
  have hn : ∀ᶠ z : ℂ in 𝓝 0, z ≠ 1 := isOpen_compl_singleton.mem_nhds (by norm_num)
  have hc : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ straightenZero z := by
    filter_upwards [hn] with z hz
    unfold straightenZero
    simp only [div_eq_mul_inv]
    exact contDiffAt_id.mul ((contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.mpr hz.symm))
  have hd : HasDerivAt straightenZero 1 0 := by
    convert (hasDerivAt_id (0:ℂ)).div ((hasDerivAt_const (0:ℂ) (1:ℂ)).sub (hasDerivAt_id (0:ℂ))) (by norm_num) using 1 <;> first | rfl | norm_num
  obtain ⟨e, K, _, hK, hf, he⟩ := TauCeti.exists_diffeomorph_eventuallyEq_of_det_fderiv_pos
    (n := ⊤) (by simp) hc (by simp [straightenZero]) (det_one_of_deriv hd)
    (ball_mem_nhds 0 (by norm_num : (0:ℝ) < 1/3))
  exact ⟨e, by simpa [straightenZero] using he.eq_of_nhds, hf.mono (compl_subset_compl.mpr hK), he⟩

private theorem one_germ :
    ∃ (e : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ), e 1 = 1 ∧ EqOn e id (ball 1 (1/3))ᶜ ∧
      ⇑e =ᶠ[𝓝 1] straightenOne := by
  have hn : ∀ᶠ z : ℂ in 𝓝 1, z ≠ 0 := isOpen_compl_singleton.mem_nhds (by norm_num)
  have hc : ∀ᶠ z in 𝓝 1, ContDiffAt ℝ ∞ straightenOne z := by
    filter_upwards [hn] with z hz
    exact contDiffAt_const.sub (contDiffAt_id.inv hz)
  have hd : HasDerivAt straightenOne 1 1 := by
    convert (hasDerivAt_const (1:ℂ) (2:ℂ)).sub ((hasDerivAt_id (1:ℂ)).inv (by norm_num)) using 1 <;> first | rfl | norm_num
  obtain ⟨e, K, _, hK, hf, he⟩ := TauCeti.exists_diffeomorph_eventuallyEq_of_det_fderiv_pos
    (n := ⊤) (by simp) hc (by norm_num [straightenOne]) (det_one_of_deriv hd)
    (ball_mem_nhds 1 (by norm_num : (0:ℝ) < 1/3))
  exact ⟨e, he.eq_of_nhds.trans (by norm_num [straightenOne]), hf.mono (compl_subset_compl.mpr hK), he⟩

private theorem far_zero : ∀ᶠ z : ℂ in 𝓝 1, z ∈ (ball 0 (1/3))ᶜ :=
  Filter.mem_of_superset (isClosed_closedBall.isOpen_compl.mem_nhds (show (1:ℂ) ∈ (closedBall 0 (1/3))ᶜ by norm_num [Metric.mem_closedBall]))
    (fun _ hz ↦ compl_subset_compl.mpr ball_subset_closedBall hz)

private theorem far_one : ∀ᶠ z : ℂ in 𝓝 0, z ∈ (ball 1 (1/3))ᶜ :=
  Filter.mem_of_superset (isClosed_closedBall.isOpen_compl.mem_nhds (show (0:ℂ) ∈ (closedBall 1 (1/3))ᶜ by norm_num [Metric.mem_closedBall]))
    (fun _ hz ↦ compl_subset_compl.mpr ball_subset_closedBall hz)

private theorem lower_mobius_tendsto : Tendsto (fun u : ℂ ↦ (1-u)⁻¹) (𝓝 0) (𝓝 1) := by
  have h : ContinuousAt (fun u : ℂ ↦ (1-u)⁻¹) 0 := by fun_prop (disch := norm_num)
  simpa only [sub_zero, inv_one] using h.tendsto

private theorem upper_mobius_tendsto : Tendsto (fun u : ℂ ↦ u/(u-1)) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun u : ℂ ↦ u/(u-1)) 0 := by fun_prop (disch := norm_num)
  simpa only [zero_div] using h.tendsto

/-- A single compactly supported smooth change of plane coordinates straightens both
finite ends, fixing their punctures and the full exterior of the two indicated disks. -/
theorem exists_straightenedFiniteLegs :
    ∃ e : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ, e 0 = 0 ∧ e 1 = 1 ∧
      EqOn e id (ball 0 (1/3) ∪ ball 1 (1/3))ᶜ ∧
      ∀ᶠ u : ℂ in 𝓝 0, e ((1-u)⁻¹) = 1+u ∧ e (u/(u-1)) = -u := by
  obtain ⟨e₀, h₀, hf₀, he₀⟩ := zero_germ
  obtain ⟨e₁, h₁, hf₁, he₁⟩ := one_germ
  let e := e₀.trans e₁
  have hg₀ : ⇑e =ᶠ[𝓝 0] straightenZero := by
    have H : Tendsto e₀ (𝓝 0) (𝓝 0) := by simpa only [h₀] using (e₀.continuous.continuousAt : ContinuousAt e₀ 0).tendsto
    filter_upwards [H.eventually far_one, he₀] with z hz he
    exact (hf₁ hz).trans he
  have hg₁ : ⇑e =ᶠ[𝓝 1] straightenOne := by
    filter_upwards [far_zero, he₁] with z hz he
    exact (congrArg e₁ (hf₀ hz)).trans he
  refine ⟨e, by simpa [straightenZero] using hg₀.eq_of_nhds,
    hg₁.eq_of_nhds.trans (by norm_num [straightenOne]), ?_, ?_⟩
  · intro z hz
    change e₁ (e₀ z) = z
    rw [show e₀ z = z from hf₀ (fun h ↦ hz (Or.inl h))]
    exact hf₁ (fun h ↦ hz (Or.inr h))
  · have hne : ∀ᶠ u : ℂ in 𝓝 0, u ≠ 1 := isOpen_compl_singleton.mem_nhds (by norm_num)
    filter_upwards [lower_mobius_tendsto.eventually hg₁, upper_mobius_tendsto.eventually hg₀, hne] with u hl hu hn
    refine ⟨hl.trans (by simp [straightenOne]; ring), hu.trans ?_⟩
    change (u/(u-1))/(1-u/(u-1)) = -u
    have hd : 1-u/(u-1) = -(u-1)⁻¹ := by field_simp [sub_ne_zero.mpr hn]; ring
    rw [hd]; field_simp [sub_ne_zero.mpr hn]

end ExoticS4.KnotBar.PantsShear
