import ExoticS4.Paper.Manifold.SatelliteRelativeExteriorBicollarExtension
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.Closure
import TauCeti.Topology.Frontier

/-!
# Open planar regions between the actual outer levels and the selected latitudes

After orienting depth positively on each side, exponential polar coordinates send
the selected latitude to a round circle and the actual outer level to a Jordan curve
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Bornology Function Metric Set Topology TauCeti
open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite

open private cylPolar norm_cylPolar capEdge capParam positiveCap cap_eq_filledHull
  from ExoticS4.Paper.Manifold.SatelliteRelativeExteriorBicollarExtension

/-- Given a Jordan curve `C` and a closed disk of positive radius `r` contained in
`filledHull C \ C`, the open region between them is bounded and connected, its closure is the
closed Jordan annulus `filledHull C \ ball 0 r`, and its frontier is `C ∪ sphere 0 r` (for the
planar regions associated with Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem jordanAnnulus_topology {C : Set ℂ} {r : ℝ} (hC : IsJordanCurve C) (hr : 0 < r)
    (hsub : closedBall (0 : ℂ) r ⊆ filledHull C \ C) :
    let Ω := (filledHull C \ C) \ closedBall (0 : ℂ) r
    IsOpen Ω ∧ IsBounded Ω ∧ IsConnected Ω ∧
      closure Ω = filledHull C \ ball (0 : ℂ) r ∧
      frontier Ω = C ∪ sphere (0 : ℂ) r := by
  let U := filledHull C \ C
  let Ω := U \ closedBall (0 : ℂ) r
  let A := filledHull C \ ball (0 : ℂ) r
  have hU : IsOpen U := hC.isClosed.isOpen_filledHull_sdiff
  have hcl : closure Ω = A := by
    dsimp [Ω, A, U]
    rw [hU.closure_sdiff_of_isClosed isClosed_closedBall hsub,
      hC.closure_filledHull_sdiff, interior_closedBall _ hr.ne']
  have hfront : frontier Ω = C ∪ sphere (0 : ℂ) r := by
    dsimp [Ω, U]
    rw [hU.frontier_sdiff_of_isClosed isClosed_closedBall hsub,
      hC.frontier_filledHull_sdiff, frontier_closedBall _ hr.ne']
  have ho : IsOpen Ω := hU.sdiff isClosed_closedBall
  have hΩ : Ω = A \ (C ∪ sphere (0 : ℂ) r) := by
    rw [← hfront, ← hcl, closure_sdiff_frontier, ho.interior_eq]
  obtain ⟨F, hF₀, hF₁⟩ := hC.exists_homeomorph_sphere_prod_unitInterval
    (isJordanCurve_sphere (0 : ℂ) hr) (sphere_subset_closedBall.trans hsub)
  have hA : filledHull C \ (filledHull (sphere (0 : ℂ) r) \ sphere 0 r) = A := by
    simp only [A, filledHull_sphere _ hr.le, closedBall_sdiff_sphere]
  let G := F.trans (Homeomorph.setCongr hA)
  let g (p : sphere (0 : ℂ) 1 × I) := (G p : ℂ)
  have hg : Continuous g := continuous_subtypeVal.comp G.continuous
  have hgi : Injective g := Subtype.val_injective.comp G.injective
  change g '' (univ ×ˢ {0}) = C at hF₀
  change g '' (univ ×ˢ {1}) = sphere (0 : ℂ) r at hF₁
  have himg : g '' (univ ×ˢ Ioo (0 : I) 1) = Ω := by
    rw [hΩ, ← hF₀, ← hF₁, ← image_union]
    have hrange : range g = A := by
      change range (Subtype.val ∘ G) = A
      rw [G.surjective.range_comp, Subtype.range_coe]
    rw [← hrange, ← image_univ, ← image_sdiff hgi]
    congr 1
    ext p
    rcases p with ⟨w, t⟩
    simp only [mem_prod, mem_univ, true_and, mem_Ioo, mem_sdiff, mem_union, mem_singleton_iff,
      not_or]
    constructor
    · exact fun ⟨h₀, h₁⟩ ↦ ⟨h₀.ne', h₁.ne⟩
    · exact fun ⟨h₀, h₁⟩ ↦
        ⟨lt_of_le_of_ne (show (0 : I) ≤ t from t.property.1) (Ne.symm h₀),
          lt_of_le_of_ne (show t ≤ (1 : I) from t.property.2) h₁⟩
  have hS : ConnectedSpace (sphere (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.mp ((isJordanCurve_sphere (0 : ℂ) one_pos).isConnected)
  have hI : IsConnected (Ioo (0 : I) 1) := isConnected_Ioo (by norm_num)
  have hconn : IsConnected Ω := himg ▸ (isConnected_univ.prod hI).image g hg.continuousOn
  exact ⟨ho, isBounded_filledHull.mpr hC.isCompact.isBounded |>.subset
    (sdiff_subset.trans sdiff_subset), hconn, hcl, hfront⟩

/-- Given an open embedding `J` of `Circle × ℝ` fixing the zero-depth circle and preserving positive
depth, a positive level `a`, and a latitude `d` strictly below `(J (w, a)).2` for all `w`, the
exponential polar image of `w ↦ J (w, a)` is a Jordan curve containing the closed disk of radius
`exp d` in its bounded complementary component (Paper X, §2.2, lines 652–656, and §2.4,
lines 864–883). -/
theorem preferredTransition_planar_outerCurve {J : Circle × ℝ → Circle × ℝ}
    (hJ : IsOpenEmbedding J) (h0 : ∀ w, J (w, 0) = (w, 0))
    (hpos : ∀ q, 0 < (J q).2 ↔ 0 < q.2) {a d : ℝ} (ha : 0 < a)
    (hdout : ∀ w : Circle, d < (J (w, a)).2) :
    let C := range (fun w : Circle ↦ Real.exp (J (w, a)).2 • ((J (w, a)).1 : ℂ))
    IsJordanCurve C ∧ closedBall (0 : ℂ) (Real.exp d) ⊆ filledHull C \ C := by
  let C := capEdge J a
  have hC : IsJordanCurve C :=
    (isJordanCurve_sphere (0 : ℂ) one_pos).of_homeomorph
      (Circle.homeomorphSphere.symm.trans (capParam J hJ a))
  have hcap : filledHull C = positiveCap J a := cap_eq_filledHull J hJ h0 hpos ha
  have hz : (0 : ℂ) ∈ filledHull C := hcap.symm ▸ Or.inl (mem_closedBall_self zero_le_one)
  have hr : 0 < Real.exp d := Real.exp_pos _
  have hdis : Disjoint (closedBall (0 : ℂ) (Real.exp d)) C := by
    refine disjoint_left.mpr ?_
    rintro _ hw ⟨w, rfl⟩
    rw [mem_closedBall_zero_iff, norm_cylPolar, Real.exp_le_exp] at hw
    exact (hdout w).not_ge hw
  refine ⟨hC, fun z hz' ↦ ⟨?_, fun hc ↦ disjoint_left.mp hdis hz' hc⟩⟩
  exact (convex_closedBall (0 : ℂ) (Real.exp d)).isPreconnected.subset_filledHull hdis
    ⟨0, mem_closedBall_self hr.le, hz⟩ hz'

end ExoticS4.KnotBar.Satellite
