import ExoticS4.Paper.Manifold.SatelliteOldExteriorCollarTransversality
import ExoticS4.Paper.Manifold.SatelliteNearbyTransverseCollarGraphs

/-!
# Nearby level graphs of a central-fixing cylinder embedding

Injectivity excludes the central circle from the images of both open
sides. Connectedness gives a single depth sign on each side, and the
open image at the central circle forces those signs to be opposite.
In oriented depth the smooth central germ then gives a regular lift
and strictly ordered nearby graphs (X, lines 652–656 and 864–883).
-/

open TauCeti Function Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CylinderDiff := Cylinder ≃ₘ⟮CylinderModel, CylinderModel⟯ Cylinder
private abbrev CircleDiff := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle
private abbrev OpenBand (a b : ℝ) : Set Cylinder := Prod.snd ⁻¹' Ioo a b

open private isPreconnected_depthBand from
  ExoticS4.Paper.Manifold.SatelliteCylinderClosedBand
open private centralFixingCylinder_depth_deriv_ne_zero nonneg_deriv_of_right_nonneg from
  ExoticS4.Paper.Manifold.SatelliteOldExteriorCollarTransversality
open private derivative_along_collar from
  ExoticS4.Paper.Manifold.SatelliteSmoothAnnulusFromTransverseCollars
open private dx_center from ExoticS4.Paper.Manifold.SatelliteNontriangularLiftSmoothing

/-- Given an open cylinder embedding fixing its central circle pointwise, its
two open sides map into opposite depth half-cylinders.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem centralCylinder_sides_have_opposite_depths {C : Cylinder → Cylinder} {R : ℝ}
    (hR : 0 < R) (hC : IsOpenEmbedding (fun q : OpenBand (-R) R ↦ C q.val))
    (hcenter : ∀ w : Circle, C (w, 0) = (w, 0)) :
    ((∀ q ∈ OpenBand (-R) 0, (C q).2 < 0) ∧ (∀ q ∈ OpenBand 0 R, 0 < (C q).2)) ∨
    ((∀ q ∈ OpenBand (-R) 0, 0 < (C q).2) ∧ (∀ q ∈ OpenBand 0 R, (C q).2 < 0)) := by
  let V := OpenBand (-R) R
  let lower := OpenBand (-R) 0
  let upper := OpenBand 0 R
  have hnV : lower ⊆ V := fun _ hq ↦ ⟨hq.1, hq.2.trans hR⟩
  have hpV : upper ⊆ V := fun _ hq ↦ ⟨(neg_lt_zero.mpr hR).trans hq.1, hq.2⟩
  have h0 (w : Circle) : (w, (0 : ℝ)) ∈ V := ⟨neg_lt_zero.mpr hR, hR⟩
  have hzero (q : Cylinder) (hq : q ∈ V) (he : (C q).2 = 0) : q.2 = 0 := by
    have hm : C q = ((C q).1, 0) := Prod.ext rfl he
    have hc : C q = C ((C q).1, 0) := hm.trans (hcenter (C q).1).symm
    have hq' : (⟨q, hq⟩ : V) = ⟨((C q).1, 0), h0 _⟩ := hC.injective hc
    exact congrArg (fun z : V ↦ z.val.2) hq'
  let d (q : Cylinder) := (C q).2
  have hc : ContinuousOn d V := (continuousOn_iff_continuous_domRestrict.mpr hC.continuous).snd
  have hl := (isPreconnected_depthBand (isPreconnected_Ioo (a := -R) (b := 0))).mapsTo_Ioi_or_Iio
    (hc.mono hnV) (fun q hq h ↦ (ne_of_lt hq.2) (hzero q (hnV hq) h))
  have hu := (isPreconnected_depthBand (isPreconnected_Ioo (a := 0) (b := R))).mapsTo_Ioi_or_Iio
    (hc.mono hpV) (fun q hq h ↦ (ne_of_gt hq.1) (hzero q (hpV hq) h))
  let W := range (fun q : V ↦ C q.val)
  let J := (fun t : ℝ ↦ ((1 : Circle), t)) ⁻¹' W
  have hJ : IsOpen J := hC.isOpen_range.preimage (continuous_const.prodMk continuous_id)
  have hcJ : 0 ∈ J := ⟨⟨(1, 0), h0 1⟩, hcenter 1⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ 0 hcJ
  have hreach {t : ℝ} (ht : |t| < δ) (hne : t ≠ 0) :
      ∃ q ∈ lower ∪ upper, d q = t := by
    have hmem : (1, t) ∈ W := hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])
    obtain ⟨q, hq⟩ := hmem
    have hqt : d q.val = t := congrArg Prod.snd hq
    have hq0 : q.val.2 ≠ 0 := by
      intro hz
      have he : q.val = (q.val.1, 0) := Prod.ext rfl hz
      rw [show d q.val = (C q.val).2 from rfl, he, hcenter] at hqt
      exact hne hqt.symm
    refine ⟨q.val, ?_, hqt⟩
    rcases lt_or_gt_of_ne hq0 with hn | hp
    · exact Or.inl ⟨q.property.1, hn⟩
    · exact Or.inr ⟨hp, q.property.2⟩
  have hp : ∃ q ∈ lower ∪ upper, 0 < d q := by
    obtain ⟨q, hq, he⟩ := hreach (t := δ / 2)
      (by rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ) (ne_of_gt (half_pos hδ))
    exact ⟨q, hq, he.symm ▸ half_pos hδ⟩
  have hn : ∃ q ∈ lower ∪ upper, d q < 0 := by
    obtain ⟨q, hq, he⟩ := hreach (t := -(δ / 2))
      (by rw [abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
      (ne_of_lt (neg_lt_zero.mpr (half_pos hδ)))
    exact ⟨q, hq, he.symm ▸ neg_lt_zero.mpr (half_pos hδ)⟩
  rcases hl with hL | hL <;> rcases hu with hU | hU
  · obtain ⟨q, hq | hq, hneg⟩ := hn
    · exact ((hL hq).not_gt hneg).elim
    · exact ((hU hq).not_gt hneg).elim
  · exact Or.inr ⟨fun _ hq ↦ hL hq, fun _ hq ↦ hU hq⟩
  · exact Or.inl ⟨fun _ hq ↦ hL hq, fun _ hq ↦ hU hq⟩
  · obtain ⟨q, hq | hq, hpos⟩ := hp
    · exact ((hL hq).not_gt hpos).elim
    · exact ((hU hq).not_gt hpos).elim

private def depthOrientationDiffeomorph (σ : ℝ) (hσ : σ * σ = 1) : CylinderDiff where
  toEquiv := {
    toFun := fun q ↦ (q.1, σ * q.2)
    invFun := fun q ↦ (q.1, σ * q.2)
    left_inv := fun q ↦ Prod.ext rfl (by
      change σ * (σ * q.2) = q.2
      rw [← mul_assoc, hσ, one_mul])
    right_inv := fun q ↦ Prod.ext rfl (by
      change σ * (σ * q.2) = q.2
      rw [← mul_assoc, hσ, one_mul]) }
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_const.mul contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_const.mul contMDiff_snd)

/-- Given an open cylinder embedding fixing its central circle pointwise and
having smooth local inverses there, one target depth orientation makes the
central depth derivative strictly positive at every angle.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem centralCylinder_exists_positive_depth_orientation {C : Cylinder → Cylinder} {R : ℝ}
    (hR : 0 < R) (hC : IsOpenEmbedding (fun q : OpenBand (-R) R ↦ C q.val))
    (hcenter : ∀ w : Circle, C (w, 0) = (w, 0))
    (hsmooth : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C (w, 0)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ w : Circle, 0 < deriv (fun t : ℝ ↦ σ * (C (w, t)).2) 0 := by
  have horient : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ q ∈ OpenBand 0 R, 0 < σ * (C q).2 := by
    rcases centralCylinder_sides_have_opposite_depths hR hC hcenter with h | h
    · exact ⟨1, Or.inl rfl, fun q hq ↦ by simpa only [one_mul] using h.2 q hq⟩
    · exact ⟨-1, Or.inr rfl, fun q hq ↦ by simpa only [neg_one_mul] using neg_pos.mpr (h.2 q hq)⟩
  obtain ⟨σ, hσ, hsign⟩ := horient
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let N := depthOrientationDiffeomorph σ hσ2
  let K := N ∘ C
  have hKcenter (w : Circle) : K (w, 0) = (w, 0) := by
    change N (C (w, 0)) = (w, 0)
    rw [hcenter]
    exact Prod.ext rfl (mul_zero σ)
  have hKsmooth (w : Circle) : IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ K (w, 0) :=
    (hsmooth w).comp (hg := N.isLocalDiffeomorph (C (w, 0)))
  refine ⟨σ, hσ, fun w ↦ ?_⟩
  change 0 < deriv (fun t : ℝ ↦ (K (w, t)).2) 0
  have hd := derivative_along_collar w (hKsmooth w) contMDiff_snd
  have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (K (w, t)).2 := by
    filter_upwards [Ioo_mem_nhdsGT hR] with t ht
    exact (hsign (w, t) ht).le
  have hnonneg : 0 ≤ deriv (fun t : ℝ ↦ (K (w, t)).2) 0 :=
    nonneg_deriv_of_right_nonneg hd (congrArg Prod.snd (hKcenter w)) hn
  exact lt_of_le_of_ne hnonneg (centralFixingCylinder_depth_deriv_ne_zero hKsmooth hKcenter w).symm

/-- Given an open cylinder embedding fixing its central circle pointwise and
having smooth local inverses there, choose a target depth sign and construct
exact jointly smooth nearby depth graphs. Their angular parametrizations are
degree-one diffeomorphisms, and the oriented graphs are strictly ordered at
fixed output angle.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_centralCylinder_innerLevel_graphs {C : Cylinder → Cylinder} {R : ℝ}
    (hR : 0 < R) (hC : IsOpenEmbedding (fun q : OpenBand (-R) R ↦ C q.val))
    (hcenter : ∀ w : Circle, C (w, 0) = (w, 0))
    (hsmooth : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C (w, 0)) :
    ∃ (σ r : ℝ) (A : Cylinder → ℝ), (σ = 1 ∨ σ = -1) ∧ r ∈ Ioo (0 : ℝ) R ∧
      ContMDiffOn CylinderModel 𝓘(ℝ) ∞ A (OpenBand (-r) r) ∧ (∀ w, A (w, 0) = 0) ∧
      (∀ t ∈ Ioo (-r) r, ∃ e : CircleDiff, e.toHomeomorph.toContinuousMap.circleDegree = 1 ∧
        ∀ w, C (w, t) = (e w, σ * A (e w, t))) ∧
      ∀ w : Circle, StrictMonoOn (fun t ↦ A (w, t)) (Ioo (-r) r) := by
  obtain ⟨σ, hσ, hnormal⟩ := centralCylinder_exists_positive_depth_orientation hR hC hcenter hsmooth
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let N := depthOrientationDiffeomorph σ hσ2
  let K := N ∘ C
  have hKcenter (w : Circle) : K (w, 0) = (w, 0) := by
    change N (C (w, 0)) = (w, 0)
    rw [hcenter]
    exact Prod.ext rfl (mul_zero σ)
  have hKsmooth (w : Circle) : IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ K (w, 0) :=
    (hsmooth w).comp (hg := N.isLocalDiffeomorph (C (w, 0)))
  obtain ⟨s, hs, hsR, hL, heq⟩ :=
    exists_regularLift_of_centralCylinderCollar hKsmooth hKcenter hnormal hR
  let L := centralCylinderCollarLift K
  have hz : (0 : ℝ) ∈ Ioo (-s) s := ⟨neg_lt_zero.mpr hs, hs⟩
  have hX (x : ℝ) : 0 < angularPartial L (x, 0) := by
    unfold angularPartial
    rw [dx_center hL isOpen_Ioo hz x]
    exact zero_lt_one
  have hN (x : ℝ) : 0 < deriv (fun t : ℝ ↦ (L (x, t)).2 - (0 : ℝ)) 0 := by
    have hp : (x, (0 : ℝ)) ∈ (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Ioo (-s) s := hz
    have hd := (hL.smooth.contDiffAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hp)).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ ↦ (x, t)) ((0, 1) : ℝ × ℝ) 0 :=
      (hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id 0)
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt 0 hline
    have hdepth : HasDerivAt (fun t : ℝ ↦ (L (x, t)).2)
        ((fderiv ℝ L (x, 0)) (0, 1)).2 0 := hcomp.snd
    simpa only [sub_zero, hdepth.deriv] using hL.normal_pos x
  obtain ⟨u, hu, hsub, A, hA, hgraph, hmono⟩ :=
    exists_nearby_transverseCollarLevel_graphs isOpen_Ioo hz hL.smooth hL.deck
      (G := fun _ ↦ 0) (differentiable_const (0 : ℝ))
      (fun x ↦ congrArg Prod.snd (hL.center x)) hX hN
  let r := min s u
  have hr : r ∈ Ioo (0 : ℝ) R := ⟨lt_min hs hu, (min_le_left _ _).trans_lt hsR⟩
  have hru : Ioo (-r) r ⊆ Ioo (-u) u := fun _ ht ↦
    ⟨(neg_le_neg (min_le_right s u)).trans_lt ht.1, ht.2.trans_le (min_le_right s u)⟩
  have hzero : (0 : ℝ) ∈ Ioo (-u) u := ⟨neg_lt_zero.mpr hu, hu⟩
  refine ⟨σ, r, A, hσ, hr, hA.mono (preimage_mono hru), ?_, ?_, fun w ↦ (hmono w).mono hru⟩
  · intro w
    obtain ⟨e, _, he⟩ := hgraph 0 hzero
    obtain ⟨v, rfl⟩ := e.surjective w
    exact congrArg Prod.snd ((he v).symm.trans ((heq hz).trans (hKcenter v)))
  · intro t ht
    obtain ⟨e, hdeg, he⟩ := hgraph t (hru ht)
    refine ⟨e, hdeg, fun w ↦ ?_⟩
    have hEq : N (C (w, t)) = (e w, A (e w, t)) :=
      (heq (hsub (hru ht))).symm.trans (he w)
    have h := (congrArg N.symm hEq)
    rw [N.symm_apply_apply] at h
    exact h

end ExoticS4.KnotBar.SignedDepth
