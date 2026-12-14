import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Holder.C2HolderBoundary.Basic
import TauCeti.Analysis.Holder.MeanValue

/-!
# Hölder boundary regularity of locally defined regular sublevels

At a regular frontier point, apply the implicit function theorem in a direction
on which the defining function has nonzero derivative. A cutoff in the tangential
variables gives the global graph function in `Set.HasC2HolderBoundary`.
This is used for the planar side-annulus boundaries associated with the cuff marking
and knot-bar boundary in Paper X, §2.2, lines 652–656, and §2.4, lines 864–883.
-/

open Filter Function InnerProductSpace Metric Set TauCeti Topology
open scoped ContDiff NNReal RealInnerProductSpace

namespace ExoticS4.KnotBar.Satellite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem bounded_norm_comp_of_hasCompactSupport
    {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ F] [NormedSpace ℝ G] {f : E → F} (hf : Continuous f)
    (hfc : HasCompactSupport f) (L : F →L[ℝ] G) (p : E →L[ℝ] E) :
    ∃ C : ℝ≥0, ∀ x, ‖L (f (p x))‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    ((hfc.isCompact_range hf).image L.continuous).isBounded
  exact ⟨⟨max C 0, le_max_right _ _⟩, fun x ↦ (hC _ ⟨f (p x), mem_range_self _, rfl⟩).trans
    (le_max_left _ _)⟩

omit [FiniteDimensional ℝ E] in
private theorem exists_derivative_bounds_comp_of_hasCompactSupport {α : ℝ≥0} (hα : α ≤ 1)
    {g : E → ℝ} (hg : ContDiff ℝ 3 g) (hgc : HasCompactSupport g) (p : E →L[ℝ] E) :
    ∃ C : ℝ≥0, (∀ x, ‖fderiv ℝ (g ∘ p) x‖ ≤ C) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (g ∘ p)) x‖ ≤ C) ∧
      HolderWith C α (fderiv ℝ (fderiv ℝ (g ∘ p))) := by
  let F₁ := E →L[ℝ] ℝ
  let F₂ := E →L[ℝ] F₁
  let F₃ := E →L[ℝ] F₂
  let L₁ : F₁ →L[ℝ] F₁ := (ContinuousLinearMap.compL ℝ E E ℝ).flip p
  let L₂ : F₂ →L[ℝ] F₂ := ((ContinuousLinearMap.compL ℝ E F₁ F₁) L₁).comp
    ((ContinuousLinearMap.compL ℝ E E F₁).flip p)
  let L₃ : F₃ →L[ℝ] F₃ := ((ContinuousLinearMap.compL ℝ E F₂ F₂) L₂).comp
    ((ContinuousLinearMap.compL ℝ E E F₂).flip p)
  have hg₁ : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hg₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ g)) := hg₁.fderiv_right (by norm_num)
  have hD₁ : fderiv ℝ (g ∘ p) = L₁ ∘ fderiv ℝ g ∘ p := by
    funext x
    exact (((hg.differentiable (by norm_num)) (p x)).hasFDerivAt.comp x p.hasFDerivAt).fderiv
  have hD₂ : fderiv ℝ (fderiv ℝ (g ∘ p)) = L₂ ∘ fderiv ℝ (fderiv ℝ g) ∘ p := by
    rw [hD₁]
    funext x
    exact (L₁.hasFDerivAt.comp x
      (((hg₁.differentiable (by norm_num)) (p x)).hasFDerivAt.comp x p.hasFDerivAt)).fderiv
  have hD₃ : fderiv ℝ (fderiv ℝ (fderiv ℝ (g ∘ p))) =
      L₃ ∘ fderiv ℝ (fderiv ℝ (fderiv ℝ g)) ∘ p := by
    rw [hD₂]
    funext x
    exact (L₂.hasFDerivAt.comp x
      (((hg₂.differentiable one_ne_zero) (p x)).hasFDerivAt.comp x p.hasFDerivAt)).fderiv
  obtain ⟨C₁, hC₁⟩ := bounded_norm_comp_of_hasCompactSupport hg₁.continuous
    (hgc.fderiv (𝕜 := ℝ)) L₁ p
  obtain ⟨C₂, hC₂⟩ := bounded_norm_comp_of_hasCompactSupport hg₂.continuous
    ((hgc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)) L₂ p
  obtain ⟨C₃, hC₃⟩ := bounded_norm_comp_of_hasCompactSupport (hg₂.continuous_fderiv one_ne_zero)
    (((hgc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)) L₃ p
  have h₁ : ∀ x, ‖fderiv ℝ (g ∘ p) x‖ ≤ C₁ := hD₁.symm ▸ hC₁
  have h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ (g ∘ p)) x‖ ≤ C₂ := hD₂.symm ▸ hC₂
  have h₃ : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (g ∘ p))) x‖ ≤ C₃ := hD₃.symm ▸ hC₃
  have hγ : ContDiff ℝ 3 (g ∘ p) := hg.comp p.contDiff
  have hγ₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (g ∘ p))) :=
    (hγ.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hH := holderWith_of_norm_le_of_norm_fderiv_le hα
    (hγ₂.differentiable one_ne_zero) h₂ h₃
  let C := max C₁ (max C₂ (C₃ + 2 * C₂))
  have hC₁ : C₁ ≤ C := le_max_left _ _
  have hC₂ : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃ : C₃ + 2 * C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨C, fun x ↦ (h₁ x).trans (by exact_mod_cast hC₁),
    fun x ↦ (h₂ x).trans (by exact_mod_cast hC₂), hH.mono hC₃⟩

private theorem exists_regular_sublevel_graph {Ω : Set E} {z : E} {ρ : E → ℝ}
    (hρ : ContDiffAt ℝ ∞ ρ z) (hρz : ρ z = 0) (hDρ : fderiv ℝ ρ z ≠ 0)
    (hsub : ∀ᶠ x in 𝓝 z, x ∈ Ω ↔ ρ x < 0) :
    ∃ (ν : E) (p : E →L[ℝ] E) (g : E → ℝ), ‖ν‖ = 1 ∧ p ν = 0 ∧
      ContDiff ℝ 3 g ∧ HasCompactSupport g ∧
      ∀ᶠ x in 𝓝 z, x ∈ Ω ↔ g (p x) < ⟪x, ν⟫ := by
  let D := fderiv ℝ ρ z
  obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
    by_contra! h
    exact hDρ (ContinuousLinearMap.ext h)
  let w := -(D v)⁻¹ • v
  have hwD : D w = -1 := by
    simp [w, hv]
  have hw : w ≠ 0 := by
    intro he
    rw [he, map_zero] at hwD
    norm_num at hwD
  let ν := ‖w‖⁻¹ • w
  have hν : ‖ν‖ = 1 := by
    simp [ν, norm_smul, hw]
  have hνD : 0 < -(D ν) := by
    rw [show D ν = ‖w‖⁻¹ * D w by simp [ν], hwD, mul_neg_one, neg_neg]
    exact inv_pos.mpr (norm_pos_iff.mpr hw)
  let l := innerSL ℝ ν
  let p := ContinuousLinearMap.id ℝ E - l.smulRight ν
  have hlν : l ν = 1 := by simp [l, hν]
  have hpν : p ν = 0 := by simp [p, hlν]
  let F : ℝ × E →L[ℝ] E := ContinuousLinearMap.snd ℝ ℝ E +
    (ContinuousLinearMap.fst ℝ ℝ E).smulRight ν
  have hF (x : E) : F (l x, p x) = x := by simp [F, p]
  have hFν : F (1, 0) = ν := by simp [F]
  let w₀ := (l z, p z)
  have hρ₃ : ContDiffAt ℝ 3 ρ z := hρ.of_le (by simp)
  obtain ⟨U, hρU, hU, hzU⟩ := _root_.eventually_nhds_iff.1 (hρ₃.eventually (by norm_num))
  have hρ' : ContDiffOn ℝ 3 ρ U := fun x hx ↦ (hρU x hx).contDiffWithinAt
  let O := F ⁻¹' U
  let H : ℝ × E → ℝ := -(ρ ∘ F)
  have hO : IsOpen O := hU.preimage F.continuous
  have hw₀O : w₀ ∈ O := by simpa [O, w₀, hF] using hzU
  have hH : ContDiffOn ℝ 3 H O := (hρ'.comp F.contDiff.contDiffOn fun _ hx ↦ hx).neg
  have hH₀ : H w₀ = 0 := by simp [H, w₀, hF, hρz]
  have hD : HasFDerivAt H (-(D.comp F)) w₀ := by
    have h : HasFDerivAt ρ D (F w₀) := by
      simpa [w₀, hF] using (hρ₃.differentiableAt (by norm_num)).hasFDerivAt
    exact (h.comp w₀ F.hasFDerivAt).neg
  have hpositive : 0 < fderiv ℝ H w₀ (1, 0) := by
    simpa [hD.fderiv, hFν] using hνD
  let c := fderiv ℝ H w₀ (1, 0)
  let m := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hm : m ((-(D.comp F)) (1, 0)) = 1 := by
    rw [← hD.fderiv]
    simpa [m, c] using inv_mul_cancel₀ hpositive.ne'
  obtain ⟨Λ, V, hV, hw₀V, hΛ, hΛ₀, -, hroot, -⟩ :=
    hH.exists_isOpen_contDiffOn_implicitParameter hO hw₀O (by norm_num) hD hH₀ m hm
  have hroot' (y : E) (hy : y ∈ V) : H (Λ y, y) = 0 := by
    exact (mul_eq_zero.mp (hroot y hy).2).resolve_left (inv_ne_zero hpositive.ne')
  have hcontinuous : ContinuousAt (fun q : ℝ × E ↦ fderiv ℝ H q (1, 0)) w₀ :=
    (((hH.continuousOn_fderiv_of_isOpen hO (by norm_num)) w₀ hw₀O).continuousAt
      (hO.mem_nhds hw₀O)).clm_apply continuousAt_const
  have hpos : {q | 0 < fderiv ℝ H q (1, 0)} ∈ 𝓝 w₀ :=
    continuousAt_const.eventually_lt hcontinuous hpositive
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 (inter_mem (hO.mem_nhds hw₀O) hpos)
  have hbox (t : ℝ) (y : E) (ht : t ∈ ball w₀.1 r) (hy : y ∈ ball w₀.2 r) :
      (t, y) ∈ O ∧ 0 < fderiv ℝ H (t, y) (1, 0) := by
    exact hrO (by simpa only [mem_ball, Prod.dist_eq, max_lt_iff] using And.intro ht hy)
  have hmono (y : E) (hy : y ∈ ball w₀.2 r) : StrictMonoOn (fun t ↦ H (t, y)) (ball w₀.1 r) := by
    refine strictMonoOn_of_deriv_pos (convex_ball _ _) ?_ ?_
    · exact hH.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ (hbox t y ht hy).1
    · intro t ht
      have h := hbox t y (interior_subset ht) hy
      have hline : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      have hdiff := (hH.contDiffAt (hO.mem_nhds h.1)).differentiableAt (by norm_num)
      exact (hdiff.hasFDerivAt.comp_hasDerivAt t hline).deriv.symm ▸ h.2
  obtain ⟨δ, hδ, hδV⟩ := nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hw₀V)
  let χ : ContDiffBump w₀.2 := ⟨δ / 2, δ, half_pos hδ, by linarith⟩
  let g (y : E) := χ y • Λ y
  have hg : ContDiff ℝ 3 g := hΛ.contDiff_smul_of_tsupport_subset hV
    (χ.contDiff.contDiffOn) (χ.tsupport_eq ▸ hδV)
  have hgc : HasCompactSupport g := χ.hasCompactSupport.smul_right
  have hp : ContinuousAt p z := p.continuous.continuousAt
  have hΛat : ContinuousAt Λ (p z) :=
    (hΛ.continuousOn w₀.2 hw₀V).continuousAt (hV.mem_nhds hw₀V)
  have hΛp : ContinuousAt (Λ ∘ p) z := hΛat.comp hp
  have h_l : ∀ᶠ x in 𝓝 z, l x ∈ ball w₀.1 r :=
    l.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
  have h_p : ∀ᶠ x in 𝓝 z, p x ∈ ball w₀.2 r := hp.preimage_mem_nhds (ball_mem_nhds _ hr)
  have h_Λp : ∀ᶠ x in 𝓝 z, Λ (p x) ∈ ball w₀.1 r :=
    hΛp.preimage_mem_nhds (by simpa [Function.comp_def, w₀, hΛ₀] using ball_mem_nhds w₀.1 hr)
  have h_cut : ∀ᶠ x in 𝓝 z, p x ∈ ball w₀.2 (δ / 2) :=
    hp.preimage_mem_nhds (ball_mem_nhds _ (half_pos hδ))
  refine ⟨ν, p, g, hν, hpν, hg, hgc, ?_⟩
  filter_upwards [hsub, h_l, h_p, h_Λp, h_cut] with x hx hxl hxp hxΛ hxcut
  have hxV := hδV (ball_subset_closedBall (ball_subset_ball (by linarith : δ / 2 ≤ δ) hxcut))
  have hχ : χ (p x) = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hxcut)
  have hmono' := (hmono (p x) hxp).lt_iff_lt hxΛ hxl
  rw [hroot' _ hxV, show H (l x, p x) = -ρ x by simp [H, hF]] at hmono'
  simpa [g, hχ, l, real_inner_comm ν x] using hx.trans (neg_pos.symm.trans hmono')

/-- Given a subset `Ω` of a finite-dimensional real inner product space and a Hölder
exponent `0 ≤ α ≤ 1`, suppose that at each frontier point `z` there is a real-valued
function `ρ` smooth at `z` with `ρ z = 0` and nonzero Fréchet derivative at `z`, and that
`Ω` agrees with the strict negative sublevel of `ρ` near `z`. Then `Ω` has
`C^{2,α}` boundary (used for the planar side-annulus boundaries associated with
Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem hasC2HolderBoundary_of_locally_regular_sublevel {Ω : Set E} {α : ℝ≥0} (hα : α ≤ 1)
    (h : ∀ z ∈ frontier Ω, ∃ ρ : E → ℝ, ContDiffAt ℝ ∞ ρ z ∧ ρ z = 0 ∧ fderiv ℝ ρ z ≠ 0 ∧
      ∀ᶠ x in 𝓝 z, x ∈ Ω ↔ ρ x < 0) : Ω.HasC2HolderBoundary α := by
  intro z hz
  obtain ⟨ρ, hρ, hρz, hDρ, hsub⟩ := h z hz
  obtain ⟨ν, p, g, hν, hpν, hg, hgc, hgraph⟩ := exists_regular_sublevel_graph hρ hρz hDρ hsub
  obtain ⟨r, hr, hrgraph⟩ := Metric.mem_nhds_iff.1 hgraph
  obtain ⟨G, hG₁, hG₂, hG⟩ := exists_derivative_bounds_comp_of_hasCompactSupport hα hg hgc p
  refine ⟨ν, g ∘ p, G, r, hν, (hg.of_le (by norm_num)).comp p.contDiff, ?_, hG₁, hG₂, hG, hr, ?_⟩
  · intro x t
    simp [hpν]
  · ext x
    exact and_congr_left fun hx ↦ hrgraph hx

end ExoticS4.KnotBar.Satellite
