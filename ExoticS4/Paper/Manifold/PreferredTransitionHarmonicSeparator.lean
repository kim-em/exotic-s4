import ExoticS4.Paper.Manifold.JordanDomainPeakFunction
import ExoticS4.Paper.Manifold.PreferredTransitionPlanarAnnulus
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.Perron.Barrier

/-! # Harmonic separation of the actual outer level and the selected latitude -/

open Bornology Function InnerProductSpace Metric Set Topology TauCeti

namespace ExoticS4.KnotBar.Satellite

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω C₀ C₁ : Set E}

/-- Given a bounded preconnected open set whose frontier is the union of two disjoint nonempty
compact sets, and a barrier at each frontier point, Perron's method extends the boundary
values zero and one to a harmonic function continuous on the closure. The maximum principles
give strict interior inequalities. The Dirichlet theorem used is
`TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier`
(`TauCeti.Analysis.PDE.Perron.Barrier`, lines 232–239). -/
theorem exists_harmonic_separator_of_barriers
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hconn : IsPreconnected Ω)
    (hfrontier : frontier Ω = C₀ ∪ C₁) (hC₀ : IsCompact C₀) (hC₁ : IsCompact C₁)
    (hne₀ : C₀.Nonempty) (hne₁ : C₁.Nonempty) (hdisj : Disjoint C₀ C₁)
    (hreg : ∀ ξ ∈ frontier Ω, ∃ w, IsBarrier Ω ξ w) :
    ∃ u : E → ℝ, HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧
      EqOn u (fun _ ↦ 0) C₀ ∧ EqOn u (fun _ ↦ 1) C₁ ∧ MapsTo u Ω (Ioo 0 1) := by
  classical
  obtain ⟨p, hp⟩ := hne₀
  obtain ⟨q, hq⟩ := hne₁
  have : Nontrivial E := ⟨⟨p, q, fun h ↦ disjoint_left.1 hdisj hp (h.symm ▸ hq)⟩⟩
  let g (x : E) : ℝ := if x ∈ C₀ then 0 else 1
  have hg₀ : EqOn g (fun _ ↦ 0) C₀ := fun x hx ↦ by simp [g, hx]
  have hg₁ : EqOn g (fun _ ↦ 1) C₁ := fun x hx ↦ by
    have hn : x ∉ C₀ := fun hx₀ ↦ disjoint_left.1 hdisj hx₀ hx
    simp [g, hn]
  have hg : ContinuousOn g (frontier Ω) := by
    rw [hfrontier]
    exact (continuousOn_const.congr hg₀).union_of_isClosed (continuousOn_const.congr hg₁)
      hC₀.isClosed hC₁.isClosed
  obtain ⟨u, hu, huc, hug⟩ := exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier hΩ hb hreg hg
  have hsub₀ : C₀ ⊆ frontier Ω := by rw [hfrontier]; exact subset_union_left
  have hsub₁ : C₁ ⊆ frontier Ω := by rw [hfrontier]; exact subset_union_right
  have h₀ : EqOn u (fun _ ↦ 0) C₀ := (hug.mono hsub₀).trans hg₀
  have h₁ : EqOn u (fun _ ↦ 1) C₁ := (hug.mono hsub₁).trans hg₁
  have hle₀ : ∀ x ∈ closure Ω, 0 ≤ u x :=
    (harmonicOnNhd_const (0 : ℝ)).subharmonicOn.le_of_le_frontier hΩ hb
      continuousOn_const hu huc (fun x hx ↦ by
        rcases hfrontier ▸ hx with hx | hx
        · rw [h₀ hx]
        · simp [h₁ hx])
  have hle₁ : ∀ x ∈ closure Ω, u x ≤ 1 :=
    hu.subharmonicOn.le_of_le_frontier hΩ hb huc (harmonicOnNhd_const 1)
      continuousOn_const (fun x hx ↦ by
        rcases hfrontier ▸ hx with hx | hx
        · simp [h₀ hx]
        · rw [h₁ hx])
  have hpcl : p ∈ closure Ω := frontier_subset_closure (hsub₀ hp)
  have hqcl : q ∈ closure Ω := frontier_subset_closure (hsub₁ hq)
  have hneq (c : ℝ) : ¬ EqOn u (const E c) Ω := by
    intro heq
    have hcl := heq.of_subset_closure huc continuousOn_const subset_closure Subset.rfl
    have hp' : u p = c := hcl hpcl
    have hq' : u q = c := hcl hqcl
    exact zero_ne_one ((h₀ hp).symm.trans (hp'.trans (hq'.symm.trans (h₁ hq))))
  refine ⟨u, hu, huc, h₀, h₁, fun x hx ↦ ⟨?_, ?_⟩⟩
  · refine lt_of_le_of_ne (hle₀ x (subset_closure hx)) fun heq ↦ hneq (u x) ?_
    exact eqOn_const_of_harmonicOnNhd_of_isMinOn_of_isOpen hΩ hx hconn hu
      (isMinOn_iff.mpr fun y hy ↦ heq ▸ hle₀ y (subset_closure hy))
  · refine lt_of_le_of_ne (hle₁ x (subset_closure hx)) fun heq ↦ hneq (u x) ?_
    exact eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen hΩ hx hconn hu
      (isMaxOn_iff.mpr fun y hy ↦ heq.symm ▸ hle₁ y (subset_closure hy))

end

/-- Given a Jordan curve and a closed disk of positive radius contained in its bounded
complementary component, the boundary values zero on the Jordan curve and one on the
inner circle extend harmonically to the open annulus. The extension is continuous on the
closed annulus and is strictly between zero and one in the open annulus. This supplies
the planar Dirichlet solution for the side annuli associated to X, §2.2, lines 652–656,
and §2.4, lines 864–883. -/
theorem exists_harmonic_separator_jordanAnnulus {C : Set ℂ} {r : ℝ}
    (hC : IsJordanCurve C) (hr : 0 < r)
    (hsub : closedBall (0 : ℂ) r ⊆ filledHull C \ C) :
    let Ω := (filledHull C \ C) \ closedBall (0 : ℂ) r
    ∃ u : ℂ → ℝ, HarmonicOnNhd u Ω ∧ ContinuousOn u (filledHull C \ ball (0 : ℂ) r) ∧
      EqOn u (fun _ ↦ 0) C ∧ EqOn u (fun _ ↦ 1) (sphere (0 : ℂ) r) ∧ MapsTo u Ω (Ioo 0 1) := by
  let U := filledHull C \ C
  let Ω := U \ closedBall (0 : ℂ) r
  obtain ⟨ho, hb, hconn, hcl, hfront⟩ := jordanAnnulus_topology hC hr hsub
  have hinner := isJordanCurve_sphere (0 : ℂ) hr
  have hdis : Disjoint C (sphere (0 : ℂ) r) :=
    disjoint_left.mpr fun _ hz hzr ↦ (hsub (sphere_subset_closedBall hzr)).2 hz
  have hbarrier : ∀ ξ ∈ frontier Ω, ∃ w, IsBarrier Ω ξ w := by
    intro ξ hξ
    have hξcl := frontier_subset_closure hξ
    rw [hfront] at hξ
    rcases hξ with hξ | hξ
    · have hξ' : ξ ∈ frontier U := hC.frontier_filledHull_sdiff.symm ▸ hξ
      obtain ⟨w, hw, hwc, hwξ, hpos⟩ :=
        exists_harmonic_peak_function_of_isJordanDomain hC.isJordanDomain_filledHull_sdiff hξ'
      have hclosure : closure Ω ⊆ closure U := closure_mono sdiff_subset
      exact ⟨w, (hw.mono sdiff_subset).neg.subharmonicOn, hwc.mono hclosure, hwξ,
        fun z hz ↦ hpos z (hclosure hz)⟩
    · have hsub' : closure Ω ⊆ (ball (0 : ℂ) r)ᶜ := by
        rw [hcl]
        exact fun _ hz ↦ hz.2
      obtain ⟨w, hw, hwc, hwξ, hpos⟩ :=
        exists_harmonic_peak_function_of_round_hole ho hr hsub' hξcl hξ
      exact ⟨w, hw.neg.subharmonicOn, hwc, hwξ, hpos⟩
  obtain ⟨u, hu, huc, hu₀, hu₁, huI⟩ := exists_harmonic_separator_of_barriers
    ho hb hconn.isPreconnected hfront hC.isCompact hinner.isCompact hC.nonempty hinner.nonempty
    hdis hbarrier
  exact ⟨u, hu, hcl ▸ huc, hu₀, hu₁, huI⟩

/-- Given an open buffer embedding that fixes the depth-zero circle and preserves the
positive depth half-cylinder in both directions, choose a positive source outer level
and a target latitude below its entire image. In positively oriented polar coordinates,
the harmonic separator on the open annulus extends continuously to the closed annulus,
takes values zero on the outer level and one on the latitude, and is strictly between zero
and one in the interior (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransition_harmonicSeparator {J : Circle × ℝ → Circle × ℝ}
    (hJ : IsOpenEmbedding J) (h0 : ∀ w, J (w, 0) = (w, 0))
    (hpos : ∀ q, 0 < (J q).2 ↔ 0 < q.2) {a d : ℝ} (ha : 0 < a)
    (hdout : ∀ w : Circle, d < (J (w, a)).2) :
    let C := range (fun w : Circle ↦ Real.exp (J (w, a)).2 • ((J (w, a)).1 : ℂ))
    let r := Real.exp d
    let Ω := (filledHull C \ C) \ closedBall (0 : ℂ) r
    ∃ u : ℂ → ℝ, HarmonicOnNhd u Ω ∧ ContinuousOn u (filledHull C \ ball (0 : ℂ) r) ∧
      EqOn u (fun _ ↦ 0) C ∧ EqOn u (fun _ ↦ 1) (sphere (0 : ℂ) r) ∧ MapsTo u Ω (Ioo 0 1) := by
  obtain ⟨hC, hsub⟩ := preferredTransition_planar_outerCurve hJ h0 hpos ha hdout
  exact exists_harmonic_separator_jordanAnnulus hC (Real.exp_pos _) hsub

end ExoticS4.KnotBar.Satellite
