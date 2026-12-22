import TauCeti.Geometry.Manifold.Instances.Sphere.Basic

/-!
# A product parametrization with prescribed boundary collars

Reparametrizing the normal coordinate moves each boundary circle to a
parallel circle. The original annulus parametrization then parametrizes the
region between the parallel circles with the same boundary phases. The
prescribed collars extend this parametrization back to the original boundary
circles (X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Function Set Topology
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private def shiftDepth (t : ℝ) : ℝ := max t (min (2 * t + 1) (t / 2 + 1))

private theorem shiftDepth_eq_self {t : ℝ} (ht : t ∉ Icc (-1 : ℝ) 2) :
    shiftDepth t = t := by
  apply max_eq_left
  by_cases h : t < -1
  · exact (min_le_left _ _).trans (by linarith)
  · have ht' : 2 < t := lt_of_not_ge (fun h' ↦ ht ⟨le_of_not_gt h, h'⟩)
    exact (min_le_right _ _).trans (by linarith)

private def shiftDepthOrderIso : ℝ ≃o ℝ := by
  refine StrictMono.orderIsoOfSurjective shiftDepth ?_ ?_
  · intro a b hab
    change max a (min (2 * a + 1) (a / 2 + 1)) < max b (min (2 * b + 1) (b / 2 + 1))
    apply max_lt
    · exact hab.trans_le (le_max_left _ _)
    · apply lt_of_lt_of_le _ (le_max_right _ _)
      exact lt_min ((min_le_left _ _).trans_lt (by linarith))
        ((min_le_right _ _).trans_lt (by linarith))
  · intro y
    let a := min y (-2)
    let b := max y 3
    have ha : shiftDepth a = a :=
      shiftDepth_eq_self fun ha ↦ by linarith [ha.1, min_le_right y (-2)]
    have hb : shiftDepth b = b :=
      shiftDepth_eq_self fun hb ↦ by linarith [hb.2, le_max_right y 3]
    have hc : Continuous shiftDepth := continuous_id.max
      (((continuous_const.mul continuous_id).add continuous_const).min
        ((continuous_id.div_const 2).add continuous_const))
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc
      ((min_le_left y (-2)).trans (le_max_left y 3)) hc.continuousOn
      (show y ∈ Icc (shiftDepth a) (shiftDepth b) by rw [ha, hb]; exact
        ⟨min_le_left _ _, le_max_left _ _⟩)
    exact ⟨x, hx⟩

private theorem shiftDepthOrderIso_zero : shiftDepthOrderIso 0 = 1 := by
  change shiftDepth 0 = 1
  norm_num [shiftDepth]

private theorem shiftDepthOrderIso_fixed {t : ℝ} (ht : t ∉ Icc (-1 : ℝ) 2) :
    shiftDepthOrderIso t = t := shiftDepth_eq_self ht

variable {X : Type*} [TopologicalSpace X]

private noncomputable def reparametrizeCollarFun {b : Circle × ℝ → X}
    (hb : IsOpenEmbedding b) (h : ℝ ≃o ℝ) (x : X) : X := by
  classical
  exact if hx : x ∈ range b then
    let p := hb.isEmbedding.toHomeomorph.symm ⟨x, hx⟩
    b (p.1, h p.2)
  else x

private theorem reparametrizeCollarFun_apply {b : Circle × ℝ → X}
    (hb : IsOpenEmbedding b) (h : ℝ ≃o ℝ) (w : Circle) (t : ℝ) :
    reparametrizeCollarFun hb h (b (w, t)) = b (w, h t) := by
  classical
  rw [reparametrizeCollarFun, dite_eq_left (mem_range_self (w, t))]
  change b (((hb.isEmbedding.toHomeomorph.symm
    (hb.isEmbedding.toHomeomorph (w, t))).1),
      h (hb.isEmbedding.toHomeomorph.symm (hb.isEmbedding.toHomeomorph (w, t))).2) = _
  rw [Homeomorph.symm_apply_apply]

private theorem reparametrizeCollarFun_of_notMem {b : Circle × ℝ → X}
    (hb : IsOpenEmbedding b) (h : ℝ ≃o ℝ) {x : X} (hx : x ∉ range b) :
    reparametrizeCollarFun hb h x = x := by
  classical
  rw [reparametrizeCollarFun, dite_eq_right hx]

variable [T2Space X]

private theorem continuous_reparametrizeCollarFun {b : Circle × ℝ → X}
    (hb : IsOpenEmbedding b) (h : ℝ ≃o ℝ)
    (hfix : ∀ t ∉ Icc (-1 : ℝ) 2, h t = t) :
    Continuous (reparametrizeCollarFun hb h) := by
  classical
  let S := b '' (univ ×ˢ Icc (-1 : ℝ) 2)
  have hS : IsClosed S := ((isCompact_univ.prod isCompact_Icc).image hb.continuous).isClosed
  have hsub : S ⊆ range b := image_subset_range _ _
  have h₁ : ContinuousOn (reparametrizeCollarFun hb h) (range b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he := hb.isEmbedding.toHomeomorph.symm.continuous
    apply (hb.continuous.comp ((continuous_fst.comp he).prodMk
      (h.continuous.comp (continuous_snd.comp he)))).congr
    intro x
    rw [Set.domRestrict_apply, reparametrizeCollarFun, dite_eq_left x.property]
    rfl
  have h₂ : ContinuousOn (reparametrizeCollarFun hb h) Sᶜ := by
    apply continuous_id.continuousOn.congr
    rintro x hx
    by_cases hr : x ∈ range b
    · obtain ⟨⟨w, t⟩, rfl⟩ := hr
      have ht : t ∉ Icc (-1 : ℝ) 2 := fun ht ↦ hx ⟨(w, t), ⟨mem_univ _, ht⟩, rfl⟩
      rw [reparametrizeCollarFun_apply, hfix t ht, id]
    · exact reparametrizeCollarFun_of_notMem hb h hr
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ range b
  · exact h₁.continuousAt (hb.isOpen_range.mem_nhds hx)
  · exact h₂.continuousAt (hS.isOpen_compl.mem_nhds (fun hx' ↦ hx (hsub hx')))

private def shiftCollar {b : Circle × ℝ → X} (hb : IsOpenEmbedding b) : X ≃ₜ X where
  toFun := reparametrizeCollarFun hb shiftDepthOrderIso
  invFun := reparametrizeCollarFun hb shiftDepthOrderIso.symm
  left_inv x := by
    by_cases hx : x ∈ range b
    · obtain ⟨⟨w, t⟩, rfl⟩ := hx
      rw [reparametrizeCollarFun_apply, reparametrizeCollarFun_apply, OrderIso.symm_apply_apply]
    · rw [reparametrizeCollarFun_of_notMem hb _ hx, reparametrizeCollarFun_of_notMem hb _ hx]
  right_inv x := by
    by_cases hx : x ∈ range b
    · obtain ⟨⟨w, t⟩, rfl⟩ := hx
      rw [reparametrizeCollarFun_apply, reparametrizeCollarFun_apply, OrderIso.apply_symm_apply]
    · rw [reparametrizeCollarFun_of_notMem hb _ hx, reparametrizeCollarFun_of_notMem hb _ hx]
  continuous_toFun := continuous_reparametrizeCollarFun hb _ fun _ ↦ shiftDepthOrderIso_fixed
  continuous_invFun := continuous_reparametrizeCollarFun hb _ fun t ht ↦
    shiftDepthOrderIso.symm_apply_eq.mpr (shiftDepthOrderIso_fixed ht).symm

private theorem shiftCollar_apply {b : Circle × ℝ → X} (hb : IsOpenEmbedding b)
    (w : Circle) (t : ℝ) : shiftCollar hb (b (w, t)) = b (w, shiftDepthOrderIso t) :=
  reparametrizeCollarFun_apply hb _ w t

private theorem shiftCollar_symm_apply {b : Circle × ℝ → X} (hb : IsOpenEmbedding b)
    (w : Circle) (t : ℝ) : (shiftCollar hb).symm (b (w, t)) = b (w, shiftDepthOrderIso.symm t) :=
  reparametrizeCollarFun_apply hb _ w t

private theorem shiftCollar_fixed {b : Circle × ℝ → X} (hb : IsOpenEmbedding b)
    {x : X} (hx : x ∉ range b) : shiftCollar hb x = x :=
  reparametrizeCollarFun_of_notMem hb _ hx

private def upperParameter (t : I) : I :=
  ⟨max 0 (2 * t.val - 1), le_max_left _ _, max_le zero_le_one (by linarith [t.property.2])⟩

private theorem continuous_upperParameter : Continuous upperParameter :=
  (continuous_const.max (((continuous_const.mul continuous_subtypeVal).sub continuous_const)
    : Continuous fun t : I ↦ 2 * t.val - 1)).subtype_mk _

private theorem upperParameter_val {t : I} (ht : 1 / 2 ≤ t.val) :
    (upperParameter t).val = 2 * t.val - 1 :=
  max_eq_right (by linarith)

private theorem exists_prepend_annulus_collar {K : Set X} (F : (Circle × I) ≃ₜ K)
    {b : Circle × ℝ → X} (hb : IsOpenEmbedding b)
    (hside : ∀ w t, b (w, t) ∈ K ↔ 0 ≤ t)
    (hzero : ∀ w, (F (w, 0)).val = b (w, 0)) :
    ∃ G : (Circle × I) ≃ₜ K,
      (∀ w (t : I), t.val ≤ 1 / 2 → (G (w, t)).val = b (w, 2 * t.val)) ∧
      ∀ w (t : I), 1 / 2 ≤ t.val → (F (w, upperParameter t)).val ∉ range b →
        (G (w, t)).val = (F (w, upperParameter t)).val := by
  let H := shiftCollar hb
  let f (p : Circle × I) := (F p).val
  have hf : Continuous f := continuous_subtypeVal.comp F.continuous
  have hfi : Injective f := Subtype.val_injective.comp F.injective
  have hfs : range f = K := by
    rw [show f = (Subtype.val : K → X) ∘ F from rfl, F.surjective.range_comp, Subtype.range_coe]
  have hHmem {x : X} (hx : x ∈ K) : H x ∈ K := by
    by_cases hr : x ∈ range b
    · obtain ⟨⟨w, t⟩, rfl⟩ := hr
      rw [shiftCollar_apply]
      have ht := (hside w t).mp hx
      exact (hside _ _).mpr (zero_le_one.trans (shiftDepthOrderIso_zero ▸
        shiftDepthOrderIso.monotone ht))
    · exact (shiftCollar_fixed hb hr).symm ▸ hx
  have hHpre (w : Circle) (t : ℝ) :
      H.symm (b (w, t)) ∈ K ↔ 1 ≤ t := by
    rw [shiftCollar_symm_apply, hside, ← shiftDepthOrderIso_zero, OrderIso.le_symm_apply]
  have hH0 (w : Circle) : H (f (w, 0)) = b (w, 1) := by
    change shiftCollar hb ((F (w, 0)).val) = _
    rw [hzero, shiftCollar_apply, shiftDepthOrderIso_zero]
  let g (p : Circle × I) :=
    if p.2.val ≤ 1 / 2 then b (p.1, 2 * p.2.val) else H (f (p.1, upperParameter p.2))
  have hg₀ (w : Circle) (t : I) (ht : t.val ≤ 1 / 2) : g (w, t) = b (w, 2 * t.val) :=
    ite_eq_left ht
  have hg₁ (w : Circle) (t : I) (ht : 1 / 2 ≤ t.val) :
      g (w, t) = H (f (w, upperParameter t)) := by
    rcases ht.lt_or_eq with ht | ht
    · exact ite_eq_right ht.not_ge
    · have h₁ : 2 * t.val = 1 := by linarith
      have h₀ : upperParameter t = 0 := Subtype.ext (by rw [upperParameter_val ht.le, h₁]; norm_num)
      rw [hg₀ _ _ ht.ge, h₁, h₀, hH0]
  have hg : Continuous g := by
    apply Continuous.if _ (hb.continuous.comp (continuous_fst.prodMk
      (continuous_const.mul (continuous_subtypeVal.comp continuous_snd))))
      (H.continuous.comp (hf.comp (continuous_fst.prodMk (continuous_upperParameter.comp
        continuous_snd))))
    rintro ⟨w, t⟩ ht
    have ht' : t.val = 1 / 2 := frontier_le_subset_eq
      (continuous_subtypeVal.comp continuous_snd : Continuous fun p : Circle × I ↦ p.2.val)
      continuous_const ht
    exact (hg₀ w t ht'.le).symm.trans (hg₁ w t ht'.ge)
  have hcross (w v : Circle) (s t : I) (hs : s.val ≤ 1 / 2) (ht : 1 / 2 < t.val) :
      g (w, s) ≠ g (v, t) := by
    rw [hg₀ _ _ hs, hg₁ _ _ ht.le]
    intro he
    have hx : H.symm (b (w, 2 * s.val)) = f (v, upperParameter t) := by rw [he, H.symm_apply_apply]
    have hmem : f (v, upperParameter t) ∈ K := (F (v, upperParameter t)).property
    have hs' := (hHpre w _).mp (hx.symm ▸ hmem)
    have hh : 2 * s.val = 1 := by linarith
    rw [hh, ← hH0, H.symm_apply_apply] at hx
    have htu : upperParameter t = 0 := (congrArg Prod.snd (hfi hx)).symm
    have htv : (upperParameter t).val = 0 := congrArg Subtype.val htu
    rw [upperParameter_val ht.le] at htv
    linarith
  have hgi : Injective g := by
    rintro ⟨w, s⟩ ⟨v, t⟩ he
    by_cases hs : s.val ≤ 1 / 2 <;> by_cases ht : t.val ≤ 1 / 2
    · rw [hg₀ _ _ hs, hg₀ _ _ ht] at he
      have he' := hb.injective he
      exact Prod.ext (congrArg (Prod.fst : Circle × ℝ → Circle) he') (Subtype.ext (by
        have h := congrArg Prod.snd he'
        linarith))
    · exact (hcross w v s t hs (lt_of_not_ge ht) he).elim
    · exact (hcross v w t s ht (lt_of_not_ge hs) he.symm).elim
    · have hs' := (lt_of_not_ge hs).le
      have ht' := (lt_of_not_ge ht).le
      rw [hg₁ _ _ hs', hg₁ _ _ ht'] at he
      have he' := hfi (H.injective he)
      have hw : w = v := congrArg Prod.fst he'
      refine Prod.ext hw (Subtype.ext ?_)
      have h := congrArg (fun p : Circle × I ↦ p.2.val) he'
      change (upperParameter s).val = (upperParameter t).val at h
      rw [upperParameter_val hs', upperParameter_val ht'] at h
      linarith
  have hgK (p : Circle × I) : g p ∈ K := by
    rcases p with ⟨w, t⟩
    by_cases ht : t.val ≤ 1 / 2
    · rw [hg₀ _ _ ht]
      exact (hside _ _).mpr (by linarith [t.property.1])
    · rw [hg₁ _ _ (le_of_not_ge ht)]
      exact hHmem (F _).property
  have hgs (x : K) : ∃ p, g p = x.val := by
    by_cases hx : H.symm x.val ∈ K
    · have hxr : H.symm x.val ∈ range f := hfs.symm ▸ hx
      obtain ⟨⟨w, t⟩, ht⟩ := hxr
      let v : I := ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
      have hv : 1 / 2 ≤ v.val := by change 1 / 2 ≤ (t.val + 1) / 2; linarith [t.property.1]
      have hvt : upperParameter v = t := Subtype.ext (by
        rw [upperParameter_val hv]
        change 2 * ((t.val + 1) / 2) - 1 = t.val
        ring)
      exact ⟨(w, v), by rw [hg₁ _ _ hv, hvt, ht, H.apply_symm_apply]⟩
    · have hxr : x.val ∈ range b := by
        by_contra hn
        have he : H.symm x.val = x.val := H.symm_apply_eq.mpr (shiftCollar_fixed hb hn).symm
        exact hx (he.symm ▸ x.property)
      obtain ⟨⟨w, t⟩, hw⟩ := hxr
      have h₀ : 0 ≤ t := (hside _ _).mp (hw.symm ▸ x.property)
      have h₁ : t ≤ 1 := le_of_lt (lt_of_not_ge (fun h ↦ hx
        (hw ▸ (hHpre _ _).mpr h)))
      let v : I := ⟨t / 2, by constructor <;> linarith⟩
      have hv : v.val ≤ 1 / 2 := by change t / 2 ≤ 1 / 2; linarith
      exact ⟨(w, v), by
        rw [hg₀ _ _ hv, show 2 * v.val = t by change 2 * (t / 2) = t; ring]
        exact hw⟩
  let G := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun p ↦ (⟨g p, hgK p⟩ : K))
      ⟨fun _ _ h ↦ hgi (congrArg Subtype.val h), fun x ↦
        (hgs x).imp (fun _ h ↦ Subtype.ext h)⟩) (hg.subtype_mk _)
  exact ⟨G, hg₀, fun w t ht h ↦ (hg₁ w t ht).trans (shiftCollar_fixed hb h)⟩

private def reverseAnnulus : (Circle × I) ≃ₜ (Circle × I) :=
  (Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph

private theorem reverseAnnulus_apply (w : Circle) (t : I) :
    reverseAnnulus (w, t) = (w, unitInterval.symm t) := rfl

/-- Given a homeomorphism `F` from `Circle × I` onto `K` and two disjoint open-embedded inward
collars `b₀`, `b₁` matching `F` on its two boundary circles, there is a product
homeomorphism `G : (Circle × I) ≃ₜ K` agreeing with `b₀` on `[0, 1/4]` and `b₁` on `[1/2, 1]`
while preserving both boundary parametrizations
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_sideAnnulus_collarProduct {K : Set X} (F : (Circle × I) ≃ₜ K)
    {b₀ b₁ : Circle × ℝ → X} (hb₀ : IsOpenEmbedding b₀) (hb₁ : IsOpenEmbedding b₁)
    (hdis : Disjoint (range b₀) (range b₁))
    (hs₀ : ∀ w t, b₀ (w, t) ∈ K ↔ 0 ≤ t) (hs₁ : ∀ w t, b₁ (w, t) ∈ K ↔ 0 ≤ t)
    (h₀ : ∀ w, (F (w, 0)).val = b₀ (w, 0)) (h₁ : ∀ w, (F (w, 1)).val = b₁ (w, 0)) :
    ∃ G : (Circle × I) ≃ₜ K,
      (∀ w (t : I), t.val ≤ 1 / 4 → (G (w, t)).val = b₀ (w, 4 * t.val)) ∧
      ∀ w (t : I), 1 / 2 ≤ t.val → (G (w, t)).val = b₁ (w, 2 * (1 - t.val)) := by
  obtain ⟨A, hA₀, hA₁⟩ := exists_prepend_annulus_collar F hb₀ hs₀ h₀
  have hAone (w : Circle) : (A (w, 1)).val = b₁ (w, 0) := by
    have hp : upperParameter 1 = 1 := Subtype.ext (by
      rw [upperParameter_val (by norm_num)]
      norm_num)
    rw [hA₁ _ _ (by norm_num), hp, h₁]
    rw [hp, h₁]
    exact fun h ↦ disjoint_left.mp hdis h (mem_range_self _)
  let B := reverseAnnulus.trans A
  have hB (w : Circle) : (B (w, 0)).val = b₁ (w, 0) := by
    simpa [B, reverseAnnulus_apply] using hAone w
  obtain ⟨C, hC₀, hC₁⟩ := exists_prepend_annulus_collar B hb₁ hs₁ hB
  refine ⟨reverseAnnulus.trans C, ?_, ?_⟩
  · intro w t ht
    change (C (w, unitInterval.symm t)).val = _
    have hv : 1 / 2 ≤ (unitInterval.symm t).val := by
      change 1 / 2 ≤ 1 - t.val
      linarith
    have hval : (unitInterval.symm (upperParameter (unitInterval.symm t))).val =
        2 * t.val := by
      change 1 - (upperParameter (unitInterval.symm t)).val = _
      rw [upperParameter_val hv]
      change 1 - (2 * (1 - t.val) - 1) = _
      ring
    have he : (B (w, upperParameter (unitInterval.symm t))).val = b₀ (w, 4 * t.val) := by
      change (A (w, unitInterval.symm (upperParameter (unitInterval.symm t)))).val = _
      rw [hA₀ _ _ (by rw [hval]; linarith), hval]
      ring_nf
    rw [hC₁ _ _ hv, he]
    rw [he]
    exact fun h ↦ disjoint_left.mp hdis (mem_range_self _) h
  · intro w t ht
    change (C (w, unitInterval.symm t)).val = _
    apply hC₀
    change 1 - t.val ≤ 1 / 2
    linarith

/-- Chords of a product parametrization between distinct transverse levels are
nonzero (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem sideAnnulus_collarProduct_chord_ne_zero {K : Set ℂ} (G : (Circle × I) ≃ₜ K)
    (w : Circle) {s t : I} (hst : s ≠ t) : (G (w, t)).val - (G (w, s)).val ≠ 0 := by
  intro h
  exact hst (congrArg Prod.snd (G.injective (Subtype.ext (sub_eq_zero.mp h).symm)))

end ExoticS4.KnotBar.Satellite
