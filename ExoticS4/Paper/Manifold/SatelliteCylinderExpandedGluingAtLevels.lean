import ExoticS4.Paper.Manifold.SatelliteOldExteriorCollarTransversality

/-!
# Expanded marked annulus replacement at arbitrary cylinder levels

An increasing affine change of source depth sends the two selected sections
to depths zero and one. The normalized replacement uses the old comparison
itself for both exterior germs. Transporting back retains the original
source and target maps, including the comparison germs at the two expanded
edges (X, lines 652–656 and 864–883).
-/

open TauCeti Function Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CircleDiff := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle
private abbrev CylinderDiff := Cylinder ≃ₘ⟮CylinderModel, CylinderModel⟯ Cylinder
private abbrev OpenBand (a b : ℝ) : Set Cylinder := Prod.snd ⁻¹' Ioo a b

private def affineCylinderDepth (a k : ℝ) (hk : k ≠ 0) : CylinderDiff where
  toEquiv := {
    toFun := fun q ↦ (q.1, a + k * q.2)
    invFun := fun q ↦ (q.1, (q.2 - a) / k)
    left_inv := fun q ↦ Prod.ext rfl (by field_simp; ring)
    right_inv := fun q ↦ Prod.ext rfl (by field_simp; ring) }
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_const.add (contMDiff_const.mul contMDiff_snd))
  contMDiff_invFun := contMDiff_fst.prodMk
    ((contMDiff_snd.sub contMDiff_const).mul contMDiff_const)

private theorem affineDepth_mem_openBand {a k : ℝ} (hk : 0 < k) {s t : ℝ} (q : Cylinder) :
    affineCylinderDepth a k hk.ne' q ∈ OpenBand (a + k * s) (a + k * t) ↔
      q ∈ OpenBand s t := by
  change (a + k * s < a + k * q.2 ∧ a + k * q.2 < a + k * t) ↔ (s < q.2 ∧ q.2 < t)
  simp only [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hk]

private theorem affineDepth_mem_closedBand {a k : ℝ} (hk : 0 < k) {s t : ℝ} (q : Cylinder) :
    affineCylinderDepth a k hk.ne' q ∈ ClosedCylinderBand (a + k * s) (a + k * t) ↔
      q ∈ ClosedCylinderBand s t := by
  change (a + k * s ≤ a + k * q.2 ∧ a + k * q.2 ≤ a + k * t) ↔ (s ≤ q.2 ∧ q.2 ≤ t)
  simp only [add_le_add_iff_left, mul_le_mul_iff_right₀ hk]

private theorem affineDepth_image {a k : ℝ} (hk : 0 < k) {S T : Set Cylinder}
    (h : ∀ q, affineCylinderDepth a k hk.ne' q ∈ T ↔ q ∈ S) :
    affineCylinderDepth a k hk.ne' '' S = T := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (h p).mpr hp
  · intro hq
    obtain ⟨p, rfl⟩ := (affineCylinderDepth a k hk.ne').surjective q
    exact mem_image_of_mem _ ((h p).mp hq)

/-- Given a marked homeomorphism represented in cylinder coordinates by an open
embedding, smooth exterior target coordinates, and two interior levels with
smooth local inverses and ordered degree-one angular graph parametrizations,
construct an expanded annulus replacement. It agrees with the original map
on both selected circles, off the enlarged open band, and on the protected
set. The closed-band image is unchanged, and the replacement has smooth local
inverses through both enlarged boundary circles. The collar embedding and
angular regularity at the selected levels remain hypotheses.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_marked_expanded_annulus_at_levels {X M E Hm : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Hm]
    {J : ModelWithCorners ℝ E Hm} [ChartedSpace Hm M]
    (H : X ≃ₜ M) {i : Cylinder → X} (hi : IsOpenEmbedding i)
    {O : Cylinder → Cylinder} {j : Cylinder → M}
    {l a b u : ℝ} (hla : l < a) (hab : a < b) (hbu : b < u)
    (hO : IsOpenEmbedding (fun q : OpenBand l u ↦ O q.val))
    (heq : EqOn ((H : X → M) ∘ i) (j ∘ O) (OpenBand l u))
    (hj : ∀ y ∈ O '' OpenBand l u, IsLocalDiffeomorphAt CylinderModel J ∞ j y)
    (e₀ e₁ : CircleDiff)
    (hO₀ : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ O (w, a))
    (hO₁ : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ O (w, b))
    (he₀ : ∀ w : Circle, (O (w, a)).1 = e₀ w)
    (he₁ : ∀ w : Circle, (O (w, b)).1 = e₁ w)
    (hdeg₀ : e₀.toHomeomorph.toContinuousMap.circleDegree = 1)
    (hdeg₁ : e₁.toHomeomorph.toContinuousMap.circleDegree = 1)
    (horder : ∃ w : Circle, (O (e₀.symm w, a)).2 < (O (e₁.symm w, b)).2)
    {fixed : Set X} (hfixed : Disjoint fixed (i '' OpenBand l u)) :
    ∃ (K : X ≃ₜ M) (F : Cylinder → Cylinder) (a' b' : ℝ),
      l < a' ∧ a' < a ∧ b < b' ∧ b' < u ∧
      (∀ w : Circle, F (w, a) = O (w, a) ∧ F (w, b) = O (w, b)) ∧
      F '' ClosedCylinderBand a' b' = O '' ClosedCylinderBand a' b' ∧
      EqOn ((K : X → M) ∘ i) (j ∘ F) (ClosedCylinderBand a' b') ∧
      EqOn K H (i '' OpenBand a' b')ᶜ ∧ EqOn K H fixed ∧
      (∀ w : Circle, ((H : X → M) ∘ i) =ᶠ[𝓝 (w, a')] j ∘ F) ∧
      (∀ w : Circle, ((H : X → M) ∘ i) =ᶠ[𝓝 (w, b')] j ∘ F) ∧
      ∀ q ∈ ClosedCylinderBand a' b',
        ((K : X → M) ∘ i) =ᶠ[𝓝 q] j ∘ F ∧
          IsLocalDiffeomorphAt CylinderModel J ∞ ((K : X → M) ∘ i) q := by
  let k := b - a
  have hk : 0 < k := sub_pos.mpr hab
  have hunit : a + k = b := by dsimp [k]; ring
  let D := affineCylinderDepth a k hk.ne'
  let D₁ := affineCylinderDepth b k hk.ne'
  let R₀ := (a - l) / k
  let R₁ := (u - b) / k
  have hR₀ : 0 < R₀ := div_pos (sub_pos.mpr hla) hk
  have hR₁ : 0 < R₁ := div_pos (sub_pos.mpr hbu) hk
  have hl : a + k * (-R₀) = l := by dsimp [R₀]; field_simp; ring
  have hu : a + k * (1 + R₁) = u := by
    rw [mul_add, mul_one, ← add_assoc, hunit]
    dsimp [R₁]
    field_simp
    ring
  have hV (q : Cylinder) : D q ∈ OpenBand l u ↔ q ∈ OpenBand (-R₀) (1 + R₁) := by
    simpa only [hl, hu] using affineDepth_mem_openBand (a := a) hk (s := -R₀) (t := 1 + R₁) q
  let S := D.toHomeomorph.subtype (fun q ↦ (hV q).symm)
  let i' := i ∘ D
  let O' := O ∘ D
  let C₁ := O ∘ D₁
  have hVimage : D '' OpenBand (-R₀) (1 + R₁) = OpenBand l u := affineDepth_image hk hV
  have hi' : IsOpenEmbedding i' := hi.comp D.toHomeomorph.isOpenEmbedding
  have hO' : IsOpenEmbedding (fun q : OpenBand (-R₀) (1 + R₁) ↦ O' q.val) :=
    hO.comp S.isOpenEmbedding
  have heq' : EqOn ((H : X → M) ∘ i') (j ∘ O') (OpenBand (-R₀) (1 + R₁)) :=
    fun q hq ↦ heq ((hV q).mpr hq)
  have hj' : ∀ y ∈ O' '' OpenBand (-R₀) (1 + R₁), IsLocalDiffeomorphAt CylinderModel J ∞ j y := by
    rw [show O' '' OpenBand (-R₀) (1 + R₁) = O '' OpenBand l u by rw [← hVimage, image_image]; rfl]
    exact hj
  have hfixed' : Disjoint fixed (i' '' OpenBand (-R₀) (1 + R₁)) := by
    rw [show i' '' OpenBand (-R₀) (1 + R₁) = i '' OpenBand l u by rw [← hVimage, image_image]; rfl]
    exact hfixed
  have hD₀ (w : Circle) : D (w, 0) = (w, a) := Prod.ext rfl (by change a + k * 0 = a; simp)
  have hD₁ (w : Circle) : D (w, 1) = (w, b) := by
    refine Prod.ext rfl ?_
    change a + k * 1 = b
    simpa only [mul_one] using hunit
  have hD₁₀ (w : Circle) : D₁ (w, 0) = (w, b) := Prod.ext rfl (by change b + k * 0 = b; simp)
  have hC₀ (w : Circle) : IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ O' (w, 0) :=
    (D.isLocalDiffeomorph _).comp (hg := by rw [hD₀]; exact hO₀ w)
  have hC₁ (w : Circle) : IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C₁ (w, 0) :=
    (D₁.isLocalDiffeomorph _).comp (hg := by rw [hD₁₀]; exact hO₁ w)
  have hOld₁ : EqOn O' (fun q ↦ C₁ (q.1, q.2 - 1)) (OpenBand 1 (1 + R₁)) := by
    intro q _
    apply congrArg O
    refine Prod.ext rfl ?_
    change a + k * q.2 = b + k * (q.2 - 1)
    linear_combination hunit
  have hdis : Disjoint (range (fun w : Circle ↦ O' (w, 0)))
      (range (fun w : Circle ↦ C₁ (w, 0))) := by
    rw [Set.disjoint_left]
    rintro y ⟨v, hv⟩ ⟨w, hw⟩
    have hh : O (v, a) = O (w, b) := by
      simpa only [O', C₁, comp_apply, hD₀, hD₁₀] using hv.trans hw.symm
    have he : (⟨(v, a), ⟨hla, hab.trans hbu⟩⟩ : OpenBand l u) =
        ⟨(w, b), ⟨hla.trans hab, hbu⟩⟩ := hO.injective hh
    exact hab.ne (congrArg (fun q : OpenBand l u ↦ q.val.2) he)
  obtain ⟨K, G, r₀, r₁, N, A, B, hr₀, hr₁, hsections, hGimage, hOimage, hKG, houtside, hfix,
      hleft, hright, hlocal⟩ :=
    exists_marked_expanded_annulus_from_old_exterior_collars H hi' hR₀ hR₁ hO' heq' hj'
      e₀ e₁ hC₀ hC₁
      (fun w ↦ by simpa only [O', comp_apply, hD₀] using he₀ w)
      (fun w ↦ by simpa only [C₁, comp_apply, hD₁₀] using he₁ w)
      hdeg₀ hdeg₁ hdis
      (by simpa only [transverseCenterDepth, O', C₁, comp_apply, hD₀, hD₁₀] using horder)
      (fun _ _ ↦ rfl) hOld₁ hfixed'
  let a' := a + k * (-r₀)
  let b' := a + k * (1 + r₁)
  let F := G ∘ D.symm
  have hF (q : Cylinder) : F (D q) = G q := by
    simp only [F, comp_apply, Diffeomorph.symm_apply_apply]
  have hDC (q : Cylinder) : D q ∈ ClosedCylinderBand a' b' ↔
      q ∈ ClosedCylinderBand (-r₀) (1 + r₁) := affineDepth_mem_closedBand hk q
  have hCimage : D '' ClosedCylinderBand (-r₀) (1 + r₁) = ClosedCylinderBand a' b' :=
    affineDepth_image hk hDC
  have hWimage : D '' OpenBand (-r₀) (1 + r₁) = OpenBand a' b' :=
    affineDepth_image hk (affineDepth_mem_openBand hk)
  have hleft' : l < a' := by
    rw [← hl]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (neg_lt_neg hr₀.2) hk) a
  have hright' : b' < u := by
    rw [← hu]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (add_lt_add_right hr₁.2 1) hk) a
  have ha' : a' < a := by
    exact add_lt_of_neg_right a (mul_neg_of_pos_of_neg hk (neg_lt_zero.mpr hr₀.1))
  have hb' : b < b' := by
    rw [← hunit]
    simpa only [mul_one] using
      add_lt_add_right (mul_lt_mul_of_pos_left (lt_add_of_pos_right 1 hr₁.1) hk) a
  have hleftPoint (w : Circle) : D (w, -r₀) = (w, a') := rfl
  have hrightPoint (w : Circle) : D (w, 1 + r₁) = (w, b') := rfl
  have transfer {P : Cylinder → M} {q : Cylinder} (he : P ∘ D =ᶠ[𝓝 q] j ∘ G) :
      P =ᶠ[𝓝 (D q)] j ∘ F := by
    have hd : Tendsto D.symm (𝓝 (D q)) (𝓝 q) := by
      simpa only [Diffeomorph.symm_apply_apply] using D.symm.continuous.tendsto (D q)
    have ht := he.comp_tendsto hd
    have he' : (P ∘ D) ∘ D.symm = P := by
      funext x
      simp only [comp_apply, Diffeomorph.apply_symm_apply]
    rw [he'] at ht
    simpa only [comp_assoc, F] using ht
  refine ⟨K, F, a', b', hleft', ha', hb', hright', ?_, ?_, ?_, ?_, hfix, ?_, ?_, ?_⟩
  · intro w
    have hw := hsections w
    constructor
    · simpa only [hD₀, O', comp_apply] using (hF (w, 0)).trans hw.1
    · simpa only [hD₁, C₁, comp_apply, hD₁₀] using (hF (w, 1)).trans hw.2
  · rw [← hCimage, image_image, image_image]
    simp only [hF]
    exact hGimage.trans hOimage.symm
  · intro q hq
    obtain ⟨p, rfl⟩ := D.surjective q
    change K (i (D p)) = j (F (D p))
    rw [hF]
    exact hKG ((hDC p).mp hq)
  · rwa [← hWimage, image_image]
  · intro w
    simpa only [hleftPoint] using transfer (P := (H : X → M) ∘ i) (hleft w)
  · intro w
    simpa only [hrightPoint] using transfer (P := (H : X → M) ∘ i) (hright w)
  · intro q hq
    obtain ⟨p, rfl⟩ := D.surjective q
    obtain ⟨hp, hs⟩ := hlocal p ((hDC p).mp hq)
    refine ⟨transfer (P := (K : X → M) ∘ i) hp, ?_⟩
    have hg : IsLocalDiffeomorphAt CylinderModel J ∞ ((K : X → M) ∘ i') (D.symm (D p)) := by
      simpa only [Diffeomorph.symm_apply_apply] using hs
    have hs' := (D.symm.isLocalDiffeomorph (D p)).comp (hg := hg)
    have he : (((K : X → M) ∘ i') ∘ D.symm) = ((K : X → M) ∘ i) := by
      funext x
      simp only [i', comp_apply, Diffeomorph.apply_symm_apply]
    rwa [he] at hs'

end ExoticS4.KnotBar.SignedDepth
