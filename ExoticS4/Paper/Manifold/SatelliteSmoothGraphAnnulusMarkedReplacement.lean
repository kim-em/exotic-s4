import ExoticS4.Paper.Manifold.SatelliteRelativeExteriorBicollarExtension
import ExoticS4.Paper.Manifold.SatelliteSmoothAnnulusFromTransverseCollars

/-!
# Relative replacement on a marked graph annulus

A new parametrization of the same closed graph annulus replaces the old
parametrization in a marked comparison when it has the same two boundary
values. The comparison is fixed off the open source band. Smoothness
extends through the two ends whenever the retained exterior germs agree
with the smooth filling there (X, lines 652–656 and 864–883).
-/

open TauCeti Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CircleDiff := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle
private abbrev ClosedBand (a b : ℝ) : Set Cylinder := Prod.snd ⁻¹' Icc a b
private abbrev OpenBand (a b : ℝ) : Set Cylinder := Prod.snd ⁻¹' Ioo a b
private abbrev GraphAnnulus (C₀ C₁ : Cylinder → Cylinder) (e₀ e₁ : CircleDiff) : Set Cylinder :=
  {q | q.2 ∈ Icc (transverseCenterDepth C₀ e₀ q.1) (transverseCenterDepth C₁ e₁ q.1)}

open private extendClosed extendClosedFun extendClosedFun_inside extendClosedFun_outside
  from ExoticS4.Paper.Manifold.SatelliteRelativeExteriorBicollarExtension

private theorem closedBand_compact (a b : ℝ) : IsCompact (ClosedBand a b) := by
  have he : ClosedBand a b = (univ : Set Circle) ×ˢ Icc a b := by ext q; simp
  rw [he]
  exact isCompact_univ.prod isCompact_Icc

/-- Given a marked homeomorphism, an open cylinder parametrization and a
continuous injective replacement of the same compact-band image with the
same endpoint values, construct a new marked comparison fixed off the open band.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_marked_annulus_replacement {X M : Type*} [TopologicalSpace X]
    [TopologicalSpace M] [T2Space M] (H : X ≃ₜ M) {i : Cylinder → X} (hi : IsOpenEmbedding i)
    {a b : ℝ} {g : Cylinder → M}
    (hg : ContinuousOn g (ClosedBand a b)) (hgi : InjOn g (ClosedBand a b))
    (himage : g '' ClosedBand a b = ((H : X → M) ∘ i) '' ClosedBand a b)
    (hleft : ∀ w : Circle, g (w, a) = H (i (w, a)))
    (hright : ∀ w : Circle, g (w, b) = H (i (w, b))) :
    ∃ K : X ≃ₜ M, EqOn ((K : X → M) ∘ i) g (ClosedBand a b) ∧
      EqOn K H (i '' OpenBand a b)ᶜ := by
  let R := ClosedBand a b
  let U := OpenBand a b
  let f : Cylinder → M := (H : X → M) ∘ i
  have hf := H.isOpenEmbedding.comp hi
  let fR (q : R) : M := f q.val
  let gR (q : R) : M := g q.val
  have hfR : IsEmbedding fR := hf.isEmbedding.comp IsEmbedding.subtypeVal
  have hgc : Continuous gR := continuousOn_iff_continuous_domRestrict.mp hg
  have : CompactSpace R := isCompact_iff_compactSpace.mp (closedBand_compact a b)
  have hgR : IsEmbedding gR := (hgc.isClosedEmbedding
    (fun p q h ↦ Subtype.ext (hgi p.property q.property h))).isEmbedding
  have hr : range gR = range fR := by
    change range (R.domRestrict g) = range (R.domRestrict f)
    simpa only [range_domRestrict] using himage
  let A := range fR
  let J := hfR.toHomeomorph
  let G := hgR.toHomeomorph.trans (Homeomorph.setCongr hr)
  let E := J.symm.trans G
  have hE (q : R) : E (J q) = G q := by
    change G (J.symm (J q)) = G q
    rw [J.symm_apply_apply]
  have hAU : f '' U ⊆ interior A := by
    apply interior_maximal _ (hf.isOpenMap _ (isOpen_Ioo.preimage continuous_snd))
    rintro y ⟨q, hq, rfl⟩
    exact ⟨⟨q, Ioo_subset_Icc_self hq⟩, rfl⟩
  have hbound (q : R) (hq : q.val ∉ U) : gR q = fR q := by
    rcases q with ⟨⟨w, t⟩, ht⟩
    change t ∈ Icc a b at ht
    change t ∉ Ioo a b at hq
    have h : t = a ∨ t = b := by
      by_contra! h
      exact hq ⟨lt_of_le_of_ne ht.1 h.1.symm, lt_of_le_of_ne ht.2 h.2⟩
    rcases h with rfl | rfl
    · exact hleft w
    · exact hright w
  have hc : IsClosed A := (isCompact_range hfR.continuous).isClosed
  have hfront (y : A) (hy : y.val ∉ interior A) : E y = y := by
    obtain ⟨q, rfl⟩ := J.surjective y
    rw [hE]
    exact Subtype.ext (hbound q fun hq ↦ hy (hAU ⟨q.val, hq, rfl⟩))
  let D := extendClosed hc E hfront
  have hD (q : R) : D (fR q) = gR q := by
    change extendClosedFun E (J q).val = (G q).val
    rw [extendClosedFun_inside, hE]
  have hDout {y : M} (hy : y ∉ f '' U) : D y = y := by
    by_cases h : y ∈ A
    · obtain ⟨q, rfl⟩ := h
      exact (hD q).trans (hbound q fun hq ↦ hy ⟨q.val, hq, rfl⟩)
    · exact extendClosedFun_outside E h
  refine ⟨H.trans D, fun q hq ↦ hD ⟨q, hq⟩, ?_⟩
  intro x hx
  apply hDout
  rintro ⟨q, hq, hEq⟩
  have hqx : i q = x := H.injective hEq
  exact hx ⟨q, hq, hqx⟩

/-- Given a relative annulus replacement, a smooth locally invertible filling
and one-sided exterior agreement near the chosen point, the replacement
inherits a smooth local inverse there.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem marked_annulus_replacement_local {X M E Hm : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Hm] {J : ModelWithCorners ℝ E Hm} [ChartedSpace Hm M]
    {H K : X ≃ₜ M} {i : Cylinder → X} {g : Cylinder → M} {a b : ℝ}
    (hband : EqOn ((K : X → M) ∘ i) g (ClosedBand a b))
    (hout : EqOn K H (i '' OpenBand a b)ᶜ) (hi : Function.Injective i)
    {q : Cylinder} (hg : IsLocalDiffeomorphAt CylinderModel J ∞ g q)
    (hmatch : ∀ᶠ z in 𝓝 q, z ∉ ClosedBand a b → H (i z) = g z) :
    IsLocalDiffeomorphAt CylinderModel J ∞ ((K : X → M) ∘ i) q := by
  apply hg.congr_of_eventuallyEq
  filter_upwards [hmatch] with z hz
  change K (i z) = g z
  by_cases hb : z ∈ ClosedBand a b
  · exact hband hb
  · have ho : i z ∉ i '' OpenBand a b := by
      rintro ⟨w, hw, he⟩
      exact hb (hi he ▸ Ioo_subset_Icc_self hw)
    exact (hout ho).trans (hz hb)

/-- Given a marked comparison and transverse graph collars with degree-one
central angular parametrizations and positive transverse derivatives, a
common smooth physical cylinder parametrization, the same closed image and
matching boundary values, replace the closed band by a smooth graph-annulus
filling. It preserves both endpoints and the protected set. Local smooth
inverses through the endpoints additionally require exterior germ agreement.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_marked_smooth_graph_annulus_replacement {X M E Hm : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Hm]
    {J : ModelWithCorners ℝ E Hm} [ChartedSpace Hm M]
    (H : X ≃ₜ M) {i : Cylinder → X} (hi : IsOpenEmbedding i)
    {C₀ C₁ : Cylinder → Cylinder} (e₀ e₁ : CircleDiff)
    {j : Cylinder → M}
    (hj : ∀ q ∈ GraphAnnulus C₀ C₁ e₀ e₁, IsLocalDiffeomorphAt CylinderModel J ∞ j q)
    (hji : InjOn j (GraphAnnulus C₀ C₁ e₀ e₁))
    (hC₀ : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C₀ (w, 0))
    (hC₁ : ∀ w : Circle, IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ C₁ (w, 0))
    (he₀ : ∀ w : Circle, (C₀ (w, 0)).1 = e₀ w)
    (he₁ : ∀ w : Circle, (C₁ (w, 0)).1 = e₁ w)
    (hdeg₀ : e₀.toHomeomorph.toContinuousMap.circleDegree = 1)
    (hdeg₁ : e₁.toHomeomorph.toContinuousMap.circleDegree = 1)
    (hdis : Disjoint (range (fun w : Circle ↦ C₀ (w, 0))) (range (fun w : Circle ↦ C₁ (w, 0))))
    (horder : ∃ w, transverseCenterDepth C₀ e₀ w < transverseCenterDepth C₁ e₁ w)
    (hpos₀ : ∀ w, 0 < deriv (collarRelativeDepth (transverseCenterDepth C₀ e₀) C₀ w) 0)
    (hpos₁ : ∀ w, 0 < deriv (collarRelativeDepth (transverseCenterDepth C₁ e₁) C₁ w) 0)
    (himage : ((H : X → M) ∘ i) '' ClosedBand 0 1 =
      j '' GraphAnnulus C₀ C₁ e₀ e₁)
    (hend : ∀ w : Circle, H (i (w, 0)) = j (C₀ (w, 0)) ∧ H (i (w, 1)) = j (C₁ (w, 0)))
    {fixed : Set X} (hfixed : Disjoint fixed (i '' OpenBand 0 1))
    {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) :
    ∃ (K : X ≃ₜ M) (F : Cylinder → Cylinder) (a₀ a₁ d₀ d₁ : ℝ),
      0 < a₀ ∧ 0 < a₁ ∧ 2 * a₀ < d₀ ∧ 2 * a₁ < d₁ ∧
      d₀ < min R₀ (1 / 4) ∧ d₁ < min R₁ (1 / 4) ∧
      (∀ q : Cylinder, q.2 ∈ Ioo (-d₀) (1 + d₁) →
        IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ F q) ∧
      (∀ q : Cylinder, -d₀ < q.2 → q.2 ≤ -(2 * a₀) → F q = C₀ q) ∧
      (∀ q : Cylinder, 1 + 2 * a₁ ≤ q.2 → q.2 < 1 + d₁ → F q = C₁ (q.1, q.2 - 1)) ∧
      (∀ w : Circle, F (w, 0) = C₀ (w, 0) ∧ F (w, 1) = C₁ (w, 0)) ∧
      BijOn F (ClosedBand 0 1) (GraphAnnulus C₀ C₁ e₀ e₁) ∧
      EqOn ((K : X → M) ∘ i) (j ∘ F) (ClosedBand 0 1) ∧
      EqOn K H (i '' OpenBand 0 1)ᶜ ∧ EqOn K H fixed ∧
      (∀ q ∈ OpenBand 0 1, IsLocalDiffeomorphAt CylinderModel J ∞ ((K : X → M) ∘ i) q) ∧
      ∀ q ∈ ClosedBand 0 1, (∀ᶠ z in 𝓝 q, z ∉ ClosedBand 0 1 → H (i z) = j (F z)) →
        IsLocalDiffeomorphAt CylinderModel J ∞ ((K : X → M) ∘ i) q := by
  obtain ⟨F, _, a₀, a₁, d₀, d₁, ha₀, ha₁, hd₀, hd₁, hRd₀, hRd₁, hF, hbelow, habove, _, hz, hbij⟩ :=
    exists_smooth_annulus_from_transverse_collars e₀ e₁ hC₀ hC₁ he₀ he₁ hdeg₀ hdeg₁
      hdis horder hpos₀ hpos₁ hR₀ hR₁
  have hFR (q : Cylinder) (hq : q ∈ ClosedBand 0 1) :
      IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ F q := by
    have h₀ : 0 < d₀ := lt_trans (by positivity) hd₀
    have h₁ : 0 < d₁ := lt_trans (by positivity) hd₁
    exact hF q ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hnew : ∀ q ∈ ClosedBand 0 1, IsLocalDiffeomorphAt CylinderModel J ∞ (j ∘ F) q :=
    fun q hq ↦ (hFR q hq).comp (hg := hj (F q) (hbij.mapsTo hq))
  have hfImage : (j ∘ F) '' ClosedBand 0 1 = ((H : X → M) ∘ i) '' ClosedBand 0 1 := by
    change (fun q ↦ j (F q)) '' ClosedBand 0 1 = _
    rw [← image_image j F (ClosedBand 0 1), hbij.image_eq, himage]
  obtain ⟨K, hband, hout⟩ := exists_marked_annulus_replacement H hi
    (fun q hq ↦ (hnew q hq).contMDiffAt.continuousAt.continuousWithinAt)
    (fun _ hp _ hq he ↦ hbij.injOn hp hq (hji (hbij.mapsTo hp) (hbij.mapsTo hq) he)) hfImage
    (fun w ↦ (congrArg j (hz w).1).trans (hend w).1.symm)
    (fun w ↦ (congrArg j (hz w).2).trans (hend w).2.symm)
  have hloc (q : Cylinder) (hq : q ∈ ClosedBand 0 1)
      (hm : ∀ᶠ z in 𝓝 q, z ∉ ClosedBand 0 1 → H (i z) = j (F z)) :
      IsLocalDiffeomorphAt CylinderModel J ∞ ((K : X → M) ∘ i) q :=
    marked_annulus_replacement_local hband hout hi.injective (hnew q hq) hm
  refine ⟨K, F, a₀, a₁, d₀, d₁, ha₀, ha₁, hd₀, hd₁, hRd₀, hRd₁, hF, hbelow, habove,
    hz, hbij, hband, hout, ?_, ?_, hloc⟩
  · intro x hx
    exact hout (disjoint_left.mp hfixed hx)
  · intro q hq
    apply hloc q (Ioo_subset_Icc_self hq)
    have hn : ∀ᶠ z in 𝓝 q, z ∈ OpenBand 0 1 :=
      (isOpen_Ioo.preimage continuous_snd).mem_nhds hq
    exact hn.mono fun _ hz hnot ↦ (hnot (Ioo_subset_Icc_self hz)).elim

end ExoticS4.KnotBar.SignedDepth
