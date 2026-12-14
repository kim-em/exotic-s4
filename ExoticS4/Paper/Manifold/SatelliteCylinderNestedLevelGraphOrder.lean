import ExoticS4.Paper.Manifold.SatelliteCentralCylinderInnerLevelGraphs

/-!
# Nesting of the depth graphs of cylinder sections

The signs of the two source sides determine one orientation of target depth.
The closed bands joining the outer sections to the central circle fill their
respective graph annuli. The two inner sections therefore lie strictly
between their outer graph and the central circle (X, lines 652–656 and 864–883).
-/

open TauCeti Function Set Topology

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Cylinder := Circle × ℝ
private abbrev OpenBand (a b : ℝ) : Set Cylinder := Prod.snd ⁻¹' Ioo a b

open private depthOrientationDiffeomorph from
  ExoticS4.Paper.Manifold.SatelliteCentralCylinderInnerLevelGraphs
open private image_cylinderBandInterior isOpen_image_openBand isOpenEmbedding_restrict_openBand
  from ExoticS4.Paper.Manifold.SatelliteExpandedGraphAnnulusExactExterior

private theorem interiorImage_eq_openGraphAnnulus {C : Cylinder → Cylinder} {R a b : ℝ}
    (hC : IsOpenEmbedding (fun q : OpenBand (-R) R ↦ C q.val))
    (ha : -R < a) (hab : a ≤ b) (hb : b < R) {A B : Circle → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hAB : ∀ w, A w < B w)
    (h₀ : range (fun w : Circle ↦ C (w, a)) = range (fun w : Circle ↦ (w, A w)))
    (h₁ : range (fun w : Circle ↦ C (w, b)) = range (fun w : Circle ↦ (w, B w))) :
    C '' OpenBand a b = openGraphAnnulus A B := by
  have hsub : ClosedCylinderBand a b ⊆ OpenBand (-R) R :=
    fun _ hq ↦ ⟨ha.trans_le hq.1, hq.2.trans_lt hb⟩
  have he : IsEmbedding (fun q : ClosedCylinderBand a b ↦ C q.val) :=
    hC.isEmbedding.comp (IsEmbedding.inclusion hsub)
  have hopen : IsOpen (C '' OpenBand a b) :=
    isOpen_image_openBand (isOpenEmbedding_restrict_openBand
      (fun _ hq ↦ hsub (Ioo_subset_Icc_self hq)) hC)
  rw [← image_cylinderBandInterior C]
  exact (cylinderBand_image_eq_graphAnnulus hab _ he
    ((image_cylinderBandInterior C).symm ▸ hopen) hA hB hAB h₀ h₁).2.1

/-- Given a central-circle-fixing open cylinder embedding with four nested
section graphs, continuous outer graphs, and a target depth sign positive at
one point of the positive inner graph, all four oriented depth graphs are
strictly ordered at every output angle.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem cylinder_nestedLevelGraphs_order {C : Cylinder → Cylinder} {R a i j b σ : ℝ}
    (hC : IsOpenEmbedding (fun q : OpenBand (-R) R ↦ C q.val))
    (hcenter : ∀ w : Circle, C (w, 0) = (w, 0))
    (ha : -R < a) (hai : a < i) (hi : i < 0) (hj : 0 < j) (hjb : j < b) (hb : b < R)
    {A I J B : Circle → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hgraphA : range (fun w : Circle ↦ C (w, a)) = range (fun w : Circle ↦ (w, A w)))
    (hgraphI : range (fun w : Circle ↦ C (w, i)) = range (fun w : Circle ↦ (w, I w)))
    (hgraphJ : range (fun w : Circle ↦ C (w, j)) = range (fun w : Circle ↦ (w, J w)))
    (hgraphB : range (fun w : Circle ↦ C (w, b)) = range (fun w : Circle ↦ (w, B w)))
    (hσ : σ = 1 ∨ σ = -1) (hpos : ∃ w, 0 < σ * J w) :
    ∀ w, σ * A w < σ * I w ∧ σ * I w < 0 ∧
      0 < σ * J w ∧ σ * J w < σ * B w := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let N := depthOrientationDiffeomorph σ hσ2
  let K := N ∘ C
  have hK : IsOpenEmbedding (fun q : OpenBand (-R) R ↦ K q.val) :=
    N.toHomeomorph.isOpenEmbedding.comp hC
  have hKcenter (w : Circle) : K (w, 0) = (w, 0) := by
    change N (C (w, 0)) = (w, 0)
    rw [hcenter]
    exact Prod.ext rfl (mul_zero σ)
  have hgraph {t : ℝ} {D : Circle → ℝ}
      (h : range (fun w : Circle ↦ C (w, t)) = range (fun w : Circle ↦ (w, D w))) :
      range (fun w : Circle ↦ K (w, t)) = range (fun w : Circle ↦ (w, σ * D w)) := by
    rw [show (fun w : Circle ↦ K (w, t)) = N ∘ (fun w : Circle ↦ C (w, t)) from rfl,
      range_comp, h, ← range_comp]
    rfl
  have h0b := hj.trans hjb
  have ha0 := hai.trans hi
  have hR := h0b.trans hb
  obtain ⟨w, hw⟩ := hpos
  have hwmem : (w, σ * J w) ∈ range (fun v : Circle ↦ K (v, j)) :=
    (hgraph hgraphJ).symm ▸ mem_range_self w
  obtain ⟨v, hv⟩ := hwmem
  obtain ⟨hneg, hpos⟩ := (centralCylinder_sides_have_opposite_depths hR hK hKcenter).resolve_right
    (fun h ↦ (h.2 (v, j) ⟨hj, hjb.trans hb⟩).not_gt (by simpa only [hv] using hw))
  have hAneg (w : Circle) : σ * A w < 0 := by
    have hm : (w, σ * A w) ∈ range (fun v : Circle ↦ K (v, a)) :=
      (hgraph hgraphA).symm ▸ mem_range_self w
    obtain ⟨v, hv⟩ := hm
    simpa only [hv] using hneg (v, a) ⟨ha, ha0⟩
  have hBpos (w : Circle) : 0 < σ * B w := by
    have hm : (w, σ * B w) ∈ range (fun v : Circle ↦ K (v, b)) :=
      (hgraph hgraphB).symm ▸ mem_range_self w
    obtain ⟨v, hv⟩ := hm
    simpa only [hv] using hpos (v, b) ⟨h0b, hb⟩
  have hzero : range (fun w : Circle ↦ K (w, 0)) = range (fun w : Circle ↦ (w, (0 : ℝ))) := by
    simp only [hKcenter]
  have hLower := interiorImage_eq_openGraphAnnulus hK ha ha0.le hR
    (continuous_const.mul hA) continuous_const hAneg (hgraph hgraphA) hzero
  have hUpper := interiorImage_eq_openGraphAnnulus hK (neg_lt_zero.mpr hR) h0b.le hb
    continuous_const (continuous_const.mul hB) hBpos hzero (hgraph hgraphB)
  intro w
  have hiMem : (w, σ * I w) ∈ range (fun v : Circle ↦ K (v, i)) :=
    (hgraph hgraphI).symm ▸ mem_range_self w
  obtain ⟨v, hv⟩ := hiMem
  have hI : (w, σ * I w) ∈ openGraphAnnulus (fun w ↦ σ * A w) (fun _ ↦ 0) :=
    hLower ▸ ⟨(v, i), ⟨hai, hi⟩, hv⟩
  have hjMem : (w, σ * J w) ∈ range (fun v : Circle ↦ K (v, j)) :=
    (hgraph hgraphJ).symm ▸ mem_range_self w
  obtain ⟨u, hu⟩ := hjMem
  have hJ : (w, σ * J w) ∈ openGraphAnnulus (fun _ ↦ 0) (fun w ↦ σ * B w) :=
    hUpper ▸ ⟨(u, j), ⟨hj, hjb⟩, hu⟩
  exact ⟨hI.1, hI.2, hJ.1, hJ.2⟩

/-- Given a central-circle-fixing open cylinder embedding with four nested
section graphs and continuous outer graphs, one target depth orientation
strictly orders all four graphs at every output angle.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_cylinder_nestedLevelGraphs_order {C : Cylinder → Cylinder} {R a i j b : ℝ}
    (hC : IsOpenEmbedding (fun q : OpenBand (-R) R ↦ C q.val))
    (hcenter : ∀ w : Circle, C (w, 0) = (w, 0))
    (ha : -R < a) (hai : a < i) (hi : i < 0) (hj : 0 < j) (hjb : j < b) (hb : b < R)
    {A I J B : Circle → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hgraphA : range (fun w : Circle ↦ C (w, a)) = range (fun w : Circle ↦ (w, A w)))
    (hgraphI : range (fun w : Circle ↦ C (w, i)) = range (fun w : Circle ↦ (w, I w)))
    (hgraphJ : range (fun w : Circle ↦ C (w, j)) = range (fun w : Circle ↦ (w, J w)))
    (hgraphB : range (fun w : Circle ↦ C (w, b)) = range (fun w : Circle ↦ (w, B w))) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ w, σ * A w < σ * I w ∧ σ * I w < 0 ∧
      0 < σ * J w ∧ σ * J w < σ * B w := by
  have hmem : ((1 : Circle), J 1) ∈ range (fun w : Circle ↦ C (w, j)) :=
    hgraphJ.symm ▸ mem_range_self 1
  obtain ⟨v, hv⟩ := hmem
  have hjR := hjb.trans hb
  have hzero : J 1 ≠ 0 := by
    rcases centralCylinder_sides_have_opposite_depths (hj.trans hjR) hC hcenter with h | h
    · exact ne_of_gt (by simpa only [hv] using h.2 (v, j) ⟨hj, hjR⟩)
    · exact ne_of_lt (by simpa only [hv] using h.2 (v, j) ⟨hj, hjR⟩)
  have hsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * J 1 := by
    rcases lt_or_gt_of_ne hzero with h | h
    · exact ⟨-1, Or.inr rfl, by simpa only [neg_one_mul] using neg_pos.mpr h⟩
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using h⟩
  obtain ⟨σ, hσ, hp⟩ := hsign
  exact ⟨σ, hσ, cylinder_nestedLevelGraphs_order hC hcenter ha hai hi hj hjb hb
    hA hB hgraphA hgraphI hgraphJ hgraphB hσ ⟨1, hp⟩⟩

end ExoticS4.KnotBar.SignedDepth
