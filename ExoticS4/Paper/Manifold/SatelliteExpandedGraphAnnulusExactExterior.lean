import ExoticS4.Paper.Manifold.SatellitePhysicalCylinderGraphAnnulus
import ExoticS4.Paper.Manifold.SatelliteSmoothGraphAnnulusMarkedReplacement

/-!
# Exact exterior gluing of an expanded graph annulus

A relative filling and the old comparison have the same closed image
when their common boundary sections are ordered graphs. Placing the two
boundary sections in the unchanged subbands makes the old comparison and filling
agree on neighborhoods of the seams (X, lines 652–656 and 864–883).
-/

open TauCeti Function Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CylinderDiff := Cylinder ≃ₘ⟮CylinderModel, CylinderModel⟯ Cylinder
private abbrev OpenBand (a b : ℝ) : Set Cylinder := Prod.snd ⁻¹' Ioo a b

private theorem isOpen_image_openBand {a b : ℝ} {F : Cylinder → Cylinder}
    (hF : IsOpenEmbedding (fun q : OpenBand a b ↦ F q.val)) :
    IsOpen (F '' OpenBand a b) := by
  rw [← range_domRestrict]
  exact hF.isOpen_range

private theorem image_cylinderBandInterior {a b : ℝ} (F : Cylinder → Cylinder) :
    (fun q : ClosedCylinderBand a b ↦ F q.val) '' CylinderBandInterior a b =
      F '' OpenBand a b := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.val, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, Ioo_subset_Icc_self hq⟩, hq, rfl⟩

private theorem cylinder_image_eq_closedGraphAnnulus {a b : ℝ} (hab : a ≤ b)
    {F : Cylinder → Cylinder} (hF : IsEmbedding fun q : ClosedCylinderBand a b ↦ F q.val)
    (hopen : IsOpen (F '' OpenBand a b)) {A B : Circle → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hAB : ∀ w, A w < B w)
    (h₀ : range (fun w : Circle ↦ F (w, a)) = range (fun w : Circle ↦ (w, A w)))
    (h₁ : range (fun w : Circle ↦ F (w, b)) = range (fun w : Circle ↦ (w, B w))) :
    F '' ClosedCylinderBand a b = closedGraphAnnulus A B := by
  have hh : IsOpen ((fun q : ClosedCylinderBand a b ↦ F q.val) '' CylinderBandInterior a b) :=
    (image_cylinderBandInterior F).symm ▸ hopen
  rw [← range_domRestrict]
  exact (cylinderBand_image_eq_graphAnnulus hab _ hF hh hA hB hAB h₀ h₁).1

private theorem isOpenEmbedding_restrict_openBand {a b l u : ℝ} {F : Cylinder → Cylinder}
    (hsub : OpenBand a b ⊆ OpenBand l u)
    (hF : IsOpenEmbedding (fun q : OpenBand l u ↦ F q.val)) :
    IsOpenEmbedding (fun q : OpenBand a b ↦ F q.val) := by
  have he : IsOpenEmbedding (inclusion hsub) :=
    IsOpenEmbedding.inclusion hsub ((isOpen_Ioo.preimage continuous_snd).preimage
      continuous_subtypeVal)
  exact hF.comp he

private theorem marked_replacement_germ {X M : Type*} [TopologicalSpace X]
    [TopologicalSpace M] {H K : X ≃ₜ M} {i : Cylinder → X} {g : Cylinder → M}
    {a b : ℝ} (hi : Injective i)
    (hband : EqOn ((K : X → M) ∘ i) g (ClosedCylinderBand a b))
    (hout : EqOn K H (i '' OpenBand a b)ᶜ) {q : Cylinder}
    (hexterior : ∀ᶠ z in 𝓝 q, z ∉ ClosedCylinderBand a b → H (i z) = g z) :
    ((K : X → M) ∘ i) =ᶠ[𝓝 q] g := by
  filter_upwards [hexterior] with z hz
  change K (i z) = g z
  by_cases hb : z ∈ ClosedCylinderBand a b
  · exact hband hb
  · have ho : i z ∉ i '' OpenBand a b := by
      rintro ⟨w, hw, he⟩
      exact hb (hi he ▸ Ioo_subset_Icc_self hw)
    exact (hout ho).trans (hz hb)

/-- Given a marked comparison represented in cylinder coordinates by an open
embedding, regular normalized exterior lifts, smooth target coordinates, and
ordered shifted graph sections, replace an expanded closed band. Its boundary
circles lie strictly in the unchanged exterior subbands. The replacement
preserves the common closed image, both central sections and the protected
set, and has the filling germ and smooth local inverses throughout the
closed band, including its boundary circles.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_marked_expanded_graph_annulus_replacement {X M E Hm : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Hm]
    {J : ModelWithCorners ℝ E Hm} [ChartedSpace Hm M]
    (H : X ≃ₜ M) {i : Cylinder → X} (hi : IsOpenEmbedding i)
    (N : CylinderDiff) {O : Cylinder → Cylinder} {j : Cylinder → M}
    {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hO : IsOpenEmbedding (fun q : OpenBand (-R₀) (1 + R₁) ↦ O q.val))
    (heq : EqOn ((H : X → M) ∘ i) (j ∘ O) (OpenBand (-R₀) (1 + R₁)))
    (hj : ∀ y ∈ O '' OpenBand (-R₀) (1 + R₁), IsLocalDiffeomorphAt CylinderModel J ∞ j y)
    {S₀ S₁ : Set ℝ} (hS₀ : IsOpen S₀) (hS₁ : IsOpen S₁)
    (hz₀ : (0 : ℝ) ∈ S₀) (hz₁ : (0 : ℝ) ∈ S₁)
    {L U : ℝ × ℝ → ℝ × ℝ} (hL : RegularLift S₀ L) (hU : RegularLift S₁ U)
    (hOld₀ : EqOn O (N ∘ cylinderDescent L) (OpenBand (-R₀) 0))
    (hOld₁ : EqOn O (N ∘ upperBoundaryDescent U) (OpenBand 1 (1 + R₁)))
    (hgraphs : ∀ r₀ ∈ Ioo (0 : ℝ) R₀, ∀ r₁ ∈ Ioo (0 : ℝ) R₁,
      ∃ (A B : Circle → ℝ), Continuous A ∧ Continuous B ∧ (∀ w, A w < B w) ∧
        range (fun w : Circle ↦ N (cylinderDescent L (w, -r₀))) =
          range (fun w : Circle ↦ (w, A w)) ∧
        range (fun w : Circle ↦ N (upperBoundaryDescent U (w, 1 + r₁))) =
          range (fun w : Circle ↦ (w, B w)))
    {fixed : Set X} (hfixed : Disjoint fixed (i '' OpenBand (-R₀) (1 + R₁))) :
    ∃ (K : X ≃ₜ M) (F : Cylinder → Cylinder) (r₀ r₁ : ℝ) (A B : Circle → ℝ),
      r₀ ∈ Ioo (0 : ℝ) R₀ ∧ r₁ ∈ Ioo (0 : ℝ) R₁ ∧
      (∀ w : Circle, F (w, 0) = N (w, 0) ∧ F (w, 1) = N (w, 1)) ∧
      F '' ClosedCylinderBand (-r₀) (1 + r₁) = closedGraphAnnulus A B ∧
      O '' ClosedCylinderBand (-r₀) (1 + r₁) = closedGraphAnnulus A B ∧
      EqOn ((K : X → M) ∘ i) (j ∘ F) (ClosedCylinderBand (-r₀) (1 + r₁)) ∧
      EqOn K H (i '' OpenBand (-r₀) (1 + r₁))ᶜ ∧ EqOn K H fixed ∧
      (∀ w : Circle, ((H : X → M) ∘ i) =ᶠ[𝓝 (w, -r₀)] j ∘ F) ∧
      (∀ w : Circle, ((H : X → M) ∘ i) =ᶠ[𝓝 (w, 1 + r₁)] j ∘ F) ∧
      ∀ q ∈ ClosedCylinderBand (-r₀) (1 + r₁),
        ((K : X → M) ∘ i) =ᶠ[𝓝 q] j ∘ F ∧
          IsLocalDiffeomorphAt CylinderModel J ∞ ((K : X → M) ∘ i) q := by
  obtain ⟨D, a₀, a₁, d₀, d₁, ha₀, ha₁, _, _, hdR₀, hdR₁, _, _, hD, hlow, hupp, _, hcenter,
    r₀, r₁, har₀, hr₀d, har₁, hr₁d, hDclosed, hDopen⟩ :=
    exists_two_boundary_cylinder_splice_embedded hS₀ hS₁ hz₀ hz₁ hL hU hR₀ hR₁
  let F : Cylinder → Cylinder := N ∘ D
  let R := ClosedCylinderBand (-r₀) (1 + r₁)
  let W := OpenBand (-r₀) (1 + r₁)
  let V := OpenBand (-R₀) (1 + R₁)
  have hr₀ : r₀ ∈ Ioo (0 : ℝ) R₀ :=
    ⟨by linarith, (hr₀d.trans hdR₀).trans_le (min_le_left _ _)⟩
  have hr₁ : r₁ ∈ Ioo (0 : ℝ) R₁ :=
    ⟨by linarith, (hr₁d.trans hdR₁).trans_le (min_le_left _ _)⟩
  have hab : -r₀ < 1 + r₁ := by linarith [hr₀.1, hr₁.1]
  have hRV : R ⊆ V := fun q hq ↦
    ⟨(neg_lt_neg hr₀.2).trans_le hq.1, hq.2.trans_lt (add_lt_add_right hr₁.2 1)⟩
  have hWV : W ⊆ V := fun _ hq ↦ hRV (Ioo_subset_Icc_self hq)
  have hOclosed : IsEmbedding (fun q : R ↦ O q.val) :=
    hO.isEmbedding.comp (IsEmbedding.inclusion hRV)
  have hOopen : IsOpen (O '' W) := isOpen_image_openBand
    (isOpenEmbedding_restrict_openBand hWV hO)
  have hFclosed : IsEmbedding (fun q : R ↦ F q.val) :=
    N.toHomeomorph.isEmbedding.comp hDclosed.isEmbedding
  have hFopen : IsOpen (F '' W) := isOpen_image_openBand
    (N.toHomeomorph.isOpenEmbedding.comp hDopen)
  obtain ⟨A, B, hA, hB, hAB, hAimage, hBimage⟩ := hgraphs r₀ hr₀ r₁ hr₁
  have hO₀ (w : Circle) : O (w, -r₀) = N (cylinderDescent L (w, -r₀)) :=
    hOld₀ ⟨neg_lt_neg hr₀.2, neg_lt_zero.mpr hr₀.1⟩
  have hO₁ (w : Circle) : O (w, 1 + r₁) = N (upperBoundaryDescent U (w, 1 + r₁)) :=
    hOld₁ ⟨by linarith [hr₁.1], by linarith [hr₁.2]⟩
  have hF₀ (w : Circle) : F (w, -r₀) = N (cylinderDescent L (w, -r₀)) :=
    congrArg N (hlow (w, -r₀) (neg_lt_neg hr₀d) (neg_le_neg har₀.le))
  have hF₁ (w : Circle) : F (w, 1 + r₁) = N (upperBoundaryDescent U (w, 1 + r₁)) :=
    congrArg N (hupp (w, 1 + r₁) (by linarith) (by linarith))
  have hOimage : O '' R = closedGraphAnnulus A B :=
    cylinder_image_eq_closedGraphAnnulus hab.le hOclosed hOopen hA hB hAB
      (by simpa only [hO₀] using hAimage) (by simpa only [hO₁] using hBimage)
  have hFimage : F '' R = closedGraphAnnulus A B :=
    cylinder_image_eq_closedGraphAnnulus hab.le hFclosed hFopen hA hB hAB
      (by simpa only [hF₀] using hAimage) (by simpa only [hF₁] using hBimage)
  have hsame : F '' R = O '' R := hFimage.trans hOimage.symm
  have hFmaps : F '' R ⊆ O '' V := hsame ▸ image_mono hRV
  have hji : InjOn j (O '' V) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    have he : H (i x) = H (i y) := (heq hx).trans (h.trans (heq hy).symm)
    exact congrArg O (hi.injective (H.injective he))
  have hNew (q : Cylinder) (hq : q ∈ R) :
      IsLocalDiffeomorphAt CylinderModel J ∞ (j ∘ F) q :=
    ((hD q ⟨(neg_lt_neg hr₀d).trans_le hq.1, hq.2.trans_lt (add_lt_add_right hr₁d 1)⟩).comp
      (hg := N.isLocalDiffeomorph (D q))).comp (hg := hj (F q) (hFmaps (mem_image_of_mem _ hq)))
  have hNewInj : InjOn (j ∘ F) R := by
    intro x hx y hy he
    have hf := hji (hFmaps (mem_image_of_mem _ hx)) (hFmaps (mem_image_of_mem _ hy)) he
    have hxy : (⟨x, hx⟩ : R) = ⟨y, hy⟩ := hFclosed.injective hf
    exact congrArg Subtype.val hxy
  have hNewImage : (j ∘ F) '' R = ((H : X → M) ∘ i) '' R := by
    calc
      (j ∘ F) '' R = j '' (F '' R) := (image_image j F R).symm
      _ = j '' (O '' R) := congrArg (j '' ·) hsame
      _ = (j ∘ O) '' R := image_image j O R
      _ = ((H : X → M) ∘ i) '' R := (heq.mono hRV).image_eq.symm
  have hLeft (w : Circle) : (j ∘ F) (w, -r₀) = H (i (w, -r₀)) := by
    have hq : (w, -r₀) ∈ R := ⟨le_rfl, hab.le⟩
    exact (congrArg j ((hF₀ w).trans (hO₀ w).symm)).trans (heq (hRV hq)).symm
  have hRight (w : Circle) : (j ∘ F) (w, 1 + r₁) = H (i (w, 1 + r₁)) := by
    have hq : (w, 1 + r₁) ∈ R := ⟨hab.le, le_rfl⟩
    exact (congrArg j ((hF₁ w).trans (hO₁ w).symm)).trans (heq (hRV hq)).symm
  obtain ⟨K, hband, hout⟩ := exists_marked_annulus_replacement H hi
    (fun q hq ↦ (hNew q hq).contMDiffAt.continuousAt.continuousWithinAt)
    hNewInj hNewImage hLeft hRight
  have hmatch₀ (w : Circle) : ((H : X → M) ∘ i) =ᶠ[𝓝 (w, -r₀)] j ∘ F := by
    have hn : ∀ᶠ q : Cylinder in 𝓝 (w, -r₀), q ∈ OpenBand (-d₀) (-(2 * a₀)) :=
      (isOpen_Ioo.preimage continuous_snd).mem_nhds
        ⟨neg_lt_neg hr₀d, neg_lt_neg har₀⟩
    filter_upwards [hn] with q hq
    have hl : -R₀ < q.2 := (neg_lt_neg (hdR₀.trans_le (min_le_left _ _))).trans hq.1
    have hu : q.2 < 0 := by linarith [hq.2]
    have hv : q ∈ V := ⟨hl, by linarith [hR₁]⟩
    have hf : F q = N (cylinderDescent L q) := congrArg N (hlow q hq.1 hq.2.le)
    exact (heq hv).trans (congrArg j ((hOld₀ ⟨hl, hu⟩).trans hf.symm))
  have hmatch₁ (w : Circle) : ((H : X → M) ∘ i) =ᶠ[𝓝 (w, 1 + r₁)] j ∘ F := by
    have hn : ∀ᶠ q : Cylinder in 𝓝 (w, 1 + r₁), q ∈ OpenBand (1 + 2 * a₁) (1 + d₁) :=
      (isOpen_Ioo.preimage continuous_snd).mem_nhds
        ⟨add_lt_add_right har₁ 1, add_lt_add_right hr₁d 1⟩
    filter_upwards [hn] with q hq
    have hl : 1 < q.2 := by linarith [hq.1]
    have hu : q.2 < 1 + R₁ :=
      hq.2.trans (add_lt_add_right (hdR₁.trans_le (min_le_left _ _)) 1)
    have hv : q ∈ V := ⟨by linarith [hR₀], hu⟩
    have hf : F q = N (upperBoundaryDescent U q) := congrArg N (hupp q hq.1.le hq.2)
    exact (heq hv).trans (congrArg j ((hOld₁ ⟨hl, hu⟩).trans hf.symm))
  refine ⟨K, F, r₀, r₁, A, B, hr₀, hr₁, ?_, hFimage, hOimage, hband, hout, ?_,
    hmatch₀, hmatch₁, ?_⟩
  · intro w
    exact ⟨congrArg N (hcenter w).1, congrArg N (hcenter w).2⟩
  · intro x hx
    exact hout (fun hs ↦ disjoint_left.mp hfixed hx (image_mono hWV hs))
  · intro q hq
    have hmatch : ∀ᶠ z in 𝓝 q, z ∉ R → H (i z) = j (F z) := by
      rcases q with ⟨w, t⟩
      change t ∈ Icc (-r₀) (1 + r₁) at hq
      rcases lt_or_eq_of_le hq.1 with hlow' | hlow'
      · rcases lt_or_eq_of_le hq.2 with hupp' | hupp'
        · have hn : ∀ᶠ z in 𝓝 (w, t), z ∈ W :=
            (isOpen_Ioo.preimage continuous_snd).mem_nhds ⟨hlow', hupp'⟩
          exact hn.mono fun _ hz hnot ↦ (hnot (Ioo_subset_Icc_self hz)).elim
        · subst t
          exact (hmatch₁ w).mono fun _ hz _ ↦ hz
      · subst t
        exact (hmatch₀ w).mono fun _ hz _ ↦ hz
    have hgerm := marked_replacement_germ hi.injective hband hout hmatch
    exact ⟨hgerm, (hNew q hq).congr_of_eventuallyEq hgerm⟩

end ExoticS4.KnotBar.SignedDepth
