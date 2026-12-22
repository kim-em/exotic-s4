import ExoticS4.Paper.Manifold.SatellitePlanarSideAnnulusCollars
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# The region bounded by the actual planar side annulus

Adjoining the round disk at the selected latitude leaves only the planar
image of the outer level on the frontier. Consequently the compact
annulus is the region between the two prescribed curves
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Function Metric Set TauCeti Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite

private theorem roundBoundary_disk_subset_interior {A : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hdepth : A ⊆ (ball (0 : ℂ) r)ᶜ)
    {c : Circle × ℝ → ℂ} (hc : IsOpenEmbedding c)
    (hside : ∀ w t, c (w, t) ∈ A ↔ 0 ≤ t)
    (hphase : range (fun w : Circle ↦ c (w, 0)) = sphere (0 : ℂ) r) :
    closedBall (0 : ℂ) r ⊆ interior (A ∪ closedBall 0 r) := by
  let V := c '' (univ ×ˢ Iio (0 : ℝ))
  have hV : IsPreconnected V :=
    (isPreconnected_univ.prod isPreconnected_Iio).image c hc.continuous.continuousOn
  have hVsphere : Disjoint V (sphere (0 : ℂ) r) := by
    rw [← hphase]
    refine disjoint_left.mpr ?_
    rintro _ ⟨⟨w, t⟩, ht, rfl⟩ ⟨v, hv⟩
    exact ht.2.ne (congrArg Prod.snd (hc.injective hv.symm))
  have hVball : V ⊆ ball (0 : ℂ) r := by
    apply hV.subset_of_closure_inter_subset isOpen_ball
    · let z := c ((1 : Circle), 0)
      have hzs : z ∈ sphere (0 : ℂ) r :=
        hphase ▸ (mem_range_self (f := fun w : Circle ↦ c (w, 0)) (1 : Circle))
      have hzc : z ∈ closure (ball (0 : ℂ) r) :=
        (closure_ball (0 : ℂ) hr.ne').symm ▸ sphere_subset_closedBall hzs
      obtain ⟨x, hxrange, hxball⟩ := mem_closure_iff_nhds.mp hzc (range c)
        (hc.isOpen_range.mem_nhds (mem_range_self ((1 : Circle), (0 : ℝ))))
      obtain ⟨⟨w, t⟩, rfl⟩ := hxrange
      have ht : t < 0 := lt_of_not_ge (fun h ↦ hdepth ((hside w t).mpr h) hxball)
      exact ⟨_, ⟨(w, t), ⟨mem_univ _, ht⟩, rfl⟩, hxball⟩
    · rw [closure_ball (0 : ℂ) hr.ne']
      intro z hz
      rcases (mem_closedBall.mp hz.1).lt_or_eq with h | h
      · exact mem_ball.mpr h
      · exact (disjoint_left.mp hVsphere hz.2 (mem_sphere.mpr h)).elim
  have hcover : range c ⊆ A ∪ closedBall (0 : ℂ) r := by
    rintro _ ⟨⟨w, t⟩, rfl⟩
    rcases lt_or_ge t 0 with ht | ht
    · exact Or.inr (ball_subset_closedBall (hVball ⟨(w, t), ⟨mem_univ _, ht⟩, rfl⟩))
    · exact Or.inl ((hside w t).mpr ht)
  intro z hz
  rcases (mem_closedBall.mp hz).lt_or_eq with h | h
  · exact interior_maximal (ball_subset_closedBall.trans subset_union_right)
      isOpen_ball (mem_ball.mpr h)
  · have hs : z ∈ sphere (0 : ℂ) r := mem_sphere.mpr h
    obtain ⟨w, rfl⟩ := hphase.symm ▸ hs
    exact interior_maximal hcover hc.isOpen_range (mem_range_self (w, (0 : ℝ)))

private theorem disk_subset_interior_union_of_frontier {A C : Set ℂ} {r : ℝ}
    (hA : IsCompact A) (hreg : closure (interior A) = A)
    (hfront : frontier A = C ∪ sphere (0 : ℂ) r) (hC : IsJordanCurve C)
    (hr : 0 < r) (hdepth : A ⊆ (ball (0 : ℂ) r)ᶜ)
    (hdis : Disjoint C (closedBall (0 : ℂ) r)) :
    closedBall (0 : ℂ) r ⊆ interior (A ∪ closedBall 0 r) := by
  obtain ⟨z, hz, hmin⟩ := hC.isCompact.exists_isMinOn hC.nonempty
    (continuous_norm.continuousOn : ContinuousOn (fun z : ℂ ↦ ‖z‖) C)
  let R := ‖z‖
  have hrR : r < R :=
    lt_of_not_ge fun h ↦ disjoint_left.mp hdis hz (mem_closedBall_zero_iff.mpr h)
  let U := ball (0 : ℂ) R \ closedBall 0 r
  have hcover : U ⊆ interior A ∪ Aᶜ := by
    intro w hw
    by_cases hwA : w ∈ A
    · refine Or.inl (by_contra fun h ↦ ?_)
      have hf : w ∈ frontier A := hA.isClosed.frontier_eq.symm ▸ ⟨hwA, h⟩
      rw [hfront] at hf
      rcases hf with hwC | hws
      · exact (mem_ball_zero_iff.mp hw.1).not_ge (hmin hwC)
      · exact hw.2 (sphere_subset_closedBall hws)
    · exact Or.inr hwA
  have hint : interior A ⊆ (closedBall (0 : ℂ) r)ᶜ := by
    rw [← closure_ball _ hr.ne', ← interior_compl]
    exact interior_mono hdepth
  obtain ⟨w, hw⟩ := (isJordanCurve_sphere (0 : ℂ) hr).nonempty
  have hwA : w ∈ closure (interior A) :=
    hreg.symm ▸ hA.isClosed.frontier_subset (hfront.symm ▸ Or.inr hw)
  have hwR : w ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr
    ((mem_sphere_zero_iff_norm.mp hw).trans_lt hrR)
  obtain ⟨x, hxR, hxA⟩ := mem_closure_iff_nhds.mp hwA _ (isOpen_ball.mem_nhds hwR)
  have hU : U ⊆ interior A :=
    (TauCeti.Complex.isPreconnected_ball_diff_closedBall hr.le R).subset_left_of_subset_union
      isOpen_interior hA.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
      hcover ⟨x, ⟨hxR, hint hxA⟩, hxA⟩
  have hball : ball (0 : ℂ) R ⊆ A ∪ closedBall 0 r := by
    intro w hw
    by_cases hw' : w ∈ closedBall (0 : ℂ) r
    · exact Or.inr hw'
    · exact Or.inl (interior_subset (hU ⟨hw, hw'⟩))
  exact fun w hw ↦ interior_maximal hball isOpen_ball
    (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt hrR))

private theorem filledHull_eq_union_roundDisk {A C : Set ℂ} {r : ℝ}
    (hA : IsCompact A) (hAreg : closure (interior A) = A)
    (hfront : frontier A = C ∪ sphere (0 : ℂ) r) (hC : IsJordanCurve C)
    (hdis : Disjoint C (closedBall (0 : ℂ) r))
    (hball : closedBall (0 : ℂ) r ⊆ interior (A ∪ closedBall 0 r)) :
    filledHull C = A ∪ closedBall (0 : ℂ) r := by
  let B := A ∪ closedBall (0 : ℂ) r
  have hB : IsCompact B := hA.union (isCompact_closedBall _ _)
  have hfrontB : frontier B = C := by
    rw [hB.isClosed.frontier_eq]
    ext z
    constructor
    · rintro ⟨hz, hzi⟩
      rcases hz with hz | hz
      · have hz' : z ∈ frontier A :=
          hA.isClosed.frontier_eq.symm ▸ ⟨hz, fun hi ↦ hzi (interior_mono subset_union_left hi)⟩
        exact ((show z ∈ C ∪ sphere (0 : ℂ) r from hfront ▸ hz')).resolve_right
          (fun hs ↦ hzi (hball (sphere_subset_closedBall hs)))
      · exact (hzi (hball hz)).elim
    · intro hz
      have hAf : z ∈ frontier A := hfront.symm ▸ Or.inl hz
      have hzA : z ∈ A \ interior A := hA.isClosed.frontier_eq ▸ hAf
      refine ⟨Or.inl hzA.1, fun hzi ↦ hzA.2 (interior_maximal
        (t := interior B ∩ (closedBall (0 : ℂ) r)ᶜ) ?_ ?_ ?_)⟩
      · exact fun _ hx ↦ (interior_subset hx.1).resolve_right hx.2
      · exact isOpen_interior.inter isClosed_closedBall.isOpen_compl
      · exact ⟨hzi, disjoint_left.mp hdis hz⟩
  have hregB : closure (interior B) = B := by
    refine Subset.antisymm (closure_minimal interior_subset hB.isClosed) ?_
    rw [union_subset_iff]
    exact ⟨hAreg ▸ closure_mono (interior_mono subset_union_left),
      hball.trans subset_closure⟩
  have hf : frontier (interior B) = C := by
    rw [frontier, hregB, interior_interior, ← hB.isClosed.frontier_eq, hfrontB]
  have hJ : IsJordanCurve (frontier (interior B)) := hf.symm ▸ hC
  have he := hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded
    isOpen_interior (hB.isBounded.subset interior_subset)
  rw [hf] at he
  rw [← hC.closure_filledHull_sdiff, ← he, hregB]

/-- Given a homeomorphism `F` from `Circle × I` onto a cylindrical annulus `K`, a nonzero
polar scale `a`, and a signed latitude `d` with `F(w, 1) = (w, a⁻¹ * d)` for every `w`,
the signed polar image of that boundary is the circle of radius `exp d`
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem sideAnnulusPolar_latitude {K : Set (Circle × ℝ)} (F : (Circle × I) ≃ₜ K)
    {a d : ℝ} (ha : a ≠ 0) (hF₁ : ∀ w, (F (w, 1)).val = (w, a⁻¹ * d)) :
    range (fun w : Circle ↦ sideAnnulusPolar a (F (w, 1)).val) =
      sphere (0 : ℂ) (Real.exp d) := by
  have hpolar (w : Circle) : sideAnnulusPolar a (F (w, 1)).val = Real.exp d • (w : ℂ) := by
    rw [hF₁]
    change Real.exp (a * (a⁻¹ * d)) • (w : ℂ) = _
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  simpa only [hpolar] using range_exp_smul_circle d

private theorem planarSideAnnulus_region_of_disk {K : Set (Circle × ℝ)} (F : (Circle × I) ≃ₜ K)
    {a d : ℝ} (ha : a ≠ 0) (hdepth : ∀ q ∈ K, d ≤ a * q.2)
    (hF₁ : ∀ w, (F (w, 1)).val = (w, a⁻¹ * d))
    (hfill :
      let A := sideAnnulusPolar a '' K
      let C := range (fun w : Circle ↦ sideAnnulusPolar a (F (w, 0)).val)
      let r := Real.exp d
      IsCompact A → closure (interior A) = A → frontier A = C ∪ sphere (0 : ℂ) r →
        IsJordanCurve C → A ⊆ (ball (0 : ℂ) r)ᶜ → Disjoint C (closedBall (0 : ℂ) r) →
        closedBall (0 : ℂ) r ⊆ interior (A ∪ closedBall 0 r)) :
    let A := sideAnnulusPolar a '' K
    let C := range (fun w : Circle ↦ sideAnnulusPolar a ((F (w, 0)).val))
    let r := Real.exp d
    IsJordanCurve C ∧ closedBall (0 : ℂ) r ⊆ filledHull C \ C ∧
      A = filledHull C \ ball (0 : ℂ) r ∧
      interior A = (filledHull C \ C) \ closedBall (0 : ℂ) r ∧
      closure (interior A) = A ∧ frontier (interior A) = C ∪ sphere (0 : ℂ) r := by
  let p := sideAnnulusPolar a
  let A := p '' K
  let C := range (fun w : Circle ↦ p ((F (w, 0)).val))
  let r := Real.exp d
  have hp := sideAnnulusPolar_isOpenEmbedding ha
  have hK : IsCompact K := by
    rw [← Subtype.range_coe (s := K), ← F.surjective.range_comp]
    exact isCompact_range (continuous_subtypeVal.comp F.continuous)
  have hA : IsCompact A := hK.image hp.continuous
  let polar := signedSideAnnulusPolar a ha
  have hint : interior A = p '' interior K := interior_sideAnnulusPolar_image polar K
  obtain ⟨hclosure, hfrontier⟩ := sideAnnulusPolar_closure_frontier polar hK F
  have hAreg : closure (interior A) = A := by rw [hint]; exact hclosure
  have hpn (q : Circle × ℝ) : ‖p q‖ = Real.exp (a * q.2) := by
    change ‖Real.exp (a * q.2) • (q.1 : ℂ)‖ = _
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hAd : A ⊆ (ball (0 : ℂ) r)ᶜ := by
    rintro _ ⟨q, hq, rfl⟩ hb
    exact (Real.exp_le_exp.mpr (hdepth q hq)).not_gt ((hpn q) ▸ mem_ball_zero_iff.mp hb)
  have hS := sideAnnulusPolar_latitude F ha hF₁
  have hfrontA : frontier A = frontier (interior A) := by
    rw [hA.isClosed.frontier_eq, frontier, hAreg, interior_interior]
  have hfront : frontier A = C ∪ sphere (0 : ℂ) r := by
    change frontier (p '' interior K) = p '' frontier K at hfrontier
    rw [hfrontA, hint, hfrontier, frontier_sideAnnulus F, image_union, ← range_comp, ← range_comp]
    exact congrArg (C ∪ ·) hS
  have hC : IsJordanCurve C := by
    have he := (hp.isEmbedding.comp (IsEmbedding.subtypeVal.comp F.isEmbedding)).comp
      (isEmbedding_prodMkLeft (0 : I))
    exact (isJordanCurve_sphere (0 : ℂ) one_pos).of_homeomorph
      (Circle.homeomorphSphere.symm.trans he.toHomeomorph)
  have hd : Disjoint C (closedBall (0 : ℂ) r) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨w, rfl⟩ hw
    have hwA : p (F (w, 0)).val ∈ A := ⟨_, (F _).property, rfl⟩
    have hn : ‖p (F (w, 0)).val‖ = r := (mem_closedBall_zero_iff.mp hw).antisymm
      (not_lt.mp (fun h ↦ hAd hwA (mem_ball_zero_iff.mpr h)))
    obtain ⟨v, hv⟩ := hS.symm ▸ (mem_sphere_zero_iff_norm.mpr hn)
    exact zero_ne_one (congrArg Prod.snd (F.injective (Subtype.ext (hp.injective hv.symm))))
  have hball := hfill hA hAreg hfront hC hAd hd
  have hHull := filledHull_eq_union_roundDisk hA hAreg hfront hC hd hball
  have hAeq : A = filledHull C \ ball (0 : ℂ) r := by
    rw [hHull]
    refine Subset.antisymm (fun z hz ↦ ⟨Or.inl hz, hAd hz⟩) ?_
    rintro z ⟨hz | hz, hn⟩
    · exact hz
    · have hzs : z ∈ sphere (0 : ℂ) r := mem_sphere.mpr
        ((mem_closedBall.mp hz).antisymm (not_lt.mp (fun h ↦ hn (mem_ball.mpr h))))
      exact hA.isClosed.frontier_subset (hfront.symm ▸ Or.inr hzs)
  have hUeq : interior A = (filledHull C \ C) \ closedBall (0 : ℂ) r := by
    rw [← closure_sdiff_frontier, hA.isClosed.closure_eq, hfront, hAeq]
    ext z
    constructor
    · rintro ⟨⟨hz, hb⟩, hf⟩
      refine ⟨⟨hz, fun hc ↦ hf (Or.inl hc)⟩, fun hcb ↦ hf (Or.inr ?_)⟩
      exact mem_sphere.mpr
        ((mem_closedBall.mp hcb).antisymm (not_lt.mp (fun h ↦ hb (mem_ball.mpr h))))
    · rintro ⟨⟨hz, hf⟩, hb⟩
      exact ⟨⟨hz, fun h ↦ hb (ball_subset_closedBall h)⟩, fun h ↦
        h.elim hf (fun hs ↦ hb (sphere_subset_closedBall hs))⟩
  exact ⟨hC, fun _ hz ↦ ⟨hHull.symm ▸ Or.inr hz, disjoint_left.mp hd.symm hz⟩,
    hAeq, hUeq, hAreg, hfrontA.symm.trans hfront⟩

/-- Given a homeomorphism `F` from `Circle × I` onto a compact cylindrical annulus `K`, a
nonzero polar scale `a`, a latitude bound `d ≤ a * q.2` on `K` with `F(w, 1) = (w, a⁻¹ * d)`,
and an open-embedded inward collar `c` matching `F(·, 1)` at `0`, the polar image
`A = sideAnnulusPolar a '' K` equals `filledHull C \ ball 0 (exp d)`, its interior is
`(filledHull C \ C) \ closedBall 0 (exp d)`, and its frontier is `C ∪ sphere 0 (exp d)`
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem planarSideAnnulus_region {K : Set (Circle × ℝ)} (F : (Circle × I) ≃ₜ K)
    {a d : ℝ} (ha : a ≠ 0) (hdepth : ∀ q ∈ K, d ≤ a * q.2)
    (hF₁ : ∀ w, (F (w, 1)).val = (w, a⁻¹ * d))
    {c : Circle × ℝ → ℂ} (hc : IsOpenEmbedding c)
    (hside : ∀ w t, c (w, t) ∈ sideAnnulusPolar a '' K ↔ 0 ≤ t)
    (hc₁ : ∀ w, c (w, 0) = sideAnnulusPolar a ((F (w, 1)).val)) :
    let A := sideAnnulusPolar a '' K
    let C := range (fun w : Circle ↦ sideAnnulusPolar a ((F (w, 0)).val))
    let r := Real.exp d
    IsJordanCurve C ∧ closedBall (0 : ℂ) r ⊆ filledHull C \ C ∧
      A = filledHull C \ ball (0 : ℂ) r ∧
      interior A = (filledHull C \ C) \ closedBall (0 : ℂ) r ∧
      closure (interior A) = A ∧ frontier (interior A) = C ∪ sphere (0 : ℂ) r :=
  planarSideAnnulus_region_of_disk F ha hdepth hF₁ fun _ _ _ _ hAd _ ↦
    roundBoundary_disk_subset_interior (Real.exp_pos d) hAd hc hside
      ((congrArg range (funext hc₁)).trans (sideAnnulusPolar_latitude F ha hF₁))

/-- Given a homeomorphism `F` from `Circle × I` onto a cylindrical annulus `K`, a nonzero
polar scale `a`, and a signed latitude `d` with `d ≤ a * q.2` for every `q ∈ K` and
`F(w, 1) = (w, a⁻¹ * d)` for every `w`, the signed polar image of `K` is the closed Jordan
annulus between the image of the outer boundary and the circle of radius `exp d`. Its interior
is the open Jordan annulus, has closure equal to the closed annulus, and has the two prescribed
curves as its frontier
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem planarSideAnnulus_region_of_parametrization {K : Set (Circle × ℝ)}
    (F : (Circle × I) ≃ₜ K) {a d : ℝ} (ha : a ≠ 0)
    (hdepth : ∀ q ∈ K, d ≤ a * q.2) (hF₁ : ∀ w, (F (w, 1)).val = (w, a⁻¹ * d)) :
    let A := sideAnnulusPolar a '' K
    let C := range (fun w : Circle ↦ sideAnnulusPolar a (F (w, 0)).val)
    let r := Real.exp d
    IsJordanCurve C ∧ closedBall (0 : ℂ) r ⊆ filledHull C \ C ∧
      A = filledHull C \ ball (0 : ℂ) r ∧
      interior A = (filledHull C \ C) \ closedBall (0 : ℂ) r ∧
      closure (interior A) = A ∧ frontier (interior A) = C ∪ sphere (0 : ℂ) r :=
  planarSideAnnulus_region_of_disk F ha hdepth hF₁ fun hA hreg hfront hC hAd hdis ↦
    disk_subset_interior_union_of_frontier hA hreg hfront hC (Real.exp_pos d) hAd hdis

end ExoticS4.KnotBar.Satellite
