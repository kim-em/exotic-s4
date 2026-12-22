import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Gluing regular depths on the two annular collars

The annulus is a compact depth band in an open portion of the cylinder after
interpolating the interior depth with the inward coordinates on the two
bicollars (X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev Bicollar := PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞

private def collarDepth (i : Bool) (v : ℝ) : ℝ := if i then 1 - v else v

private theorem mfderiv_ne_zero_of_hasDerivAt_curve
    {f : Cylinder → ℝ} {c : ℝ → Cylinder} {t d : ℝ}
    (hf : MDifferentiableAt CylinderModel 𝓘(ℝ) f (c t))
    (hc : MDifferentiableAt 𝓘(ℝ) CylinderModel c t)
    (hd : HasDerivAt (f ∘ c) d t) (hd₀ : d ≠ 0) :
    mfderiv CylinderModel 𝓘(ℝ) f (c t) ≠ 0 := by
  intro hzero
  apply hd₀
  rw [← hd.deriv, deriv, fderiv_comp_apply_eq_mfderiv hf hc, hzero, zero_apply]
  rfl

private theorem contMDiffAt_and_mfderiv_ne_zero_of_eqOn
    {f p : Cylinder → ℝ} {S : Set Cylinder} {x : Cylinder}
    (hS : IsOpen S) (hx : x ∈ S) (heq : EqOn f p S)
    (hp : ContMDiffAt CylinderModel 𝓘(ℝ) ∞ p x)
    (hreg : mfderiv CylinderModel 𝓘(ℝ) p x ≠ 0) :
    ContMDiffAt CylinderModel 𝓘(ℝ) ∞ f x ∧ mfderiv CylinderModel 𝓘(ℝ) f x ≠ 0 := by
  have hn : ∀ᶠ y in 𝓝 x, y ∈ S := hS.mem_nhds hx
  have h : f =ᶠ[𝓝 x] p := hn.mono heq
  have he : mfderiv CylinderModel 𝓘(ℝ) f x = mfderiv CylinderModel 𝓘(ℝ) p x :=
    ContinuousLinearMap.ext fun z ↦ DFunLike.congr_fun
      (h.mfderiv_eq (I := CylinderModel) (I' := 𝓘(ℝ))) z
  exact ⟨hp.congr_of_eventuallyEq h, he.symm ▸ hreg⟩

private theorem collarDepth_mem_Icc (i : Bool) {v : ℝ} (hv : v < 1) :
    collarDepth i v ∈ Icc 0 1 ↔ 0 ≤ v := by
  cases i
  · exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hv.le⟩⟩
  · change 1 - v ∈ Icc 0 1 ↔ 0 ≤ v
    exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨by linarith, by linarith⟩⟩

private theorem collarDepth_eq_endpoint (i j : Bool) {v : ℝ} (hv : v < 1) :
    collarDepth j v = (if i then 1 else 0) ↔ j = i ∧ v = 0 := by
  cases j <;> cases i
  · simp [collarDepth]
  · simp [collarDepth, hv.ne]
  · change 1 - v = 0 ↔ true = false ∧ v = 0
    exact iff_of_false (by linarith) (by simp)
  · change 1 - v = 1 ↔ true = true ∧ v = 0
    exact ⟨fun h ↦ ⟨rfl, by linarith⟩, fun h ↦ by linarith [h.2]⟩

private theorem image_preimage_eq_of_subtype_iff
    {α : Type*} {U K : Set α} (hKU : K ⊆ U) {P : Set U}
    (hP : ∀ x : U, x ∈ P ↔ x.val ∈ K) : Subtype.val '' P = K := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (hP q).mp hq
  · intro hx
    exact ⟨⟨x, hKU hx⟩, (hP ⟨x, hKU hx⟩).mpr hx, rfl⟩

/-- Given regular inward depths on two disjoint bicollars that agree with the
interior depth where the collars meet the rest of the annulus, glue them on
an open neighborhood of the compact annulus. The glued depth has nonzero
differential everywhere and the closed band and its two end levels are
exactly the specified subsets (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_sideAnnulus_gluedRegularDepth
    {K : Set Cylinder} (hK : IsClosed K)
    (b : Bool → Bicollar) (hs : ∀ i, (b i).source = univ)
    (hdis : Disjoint (b false).target (b true).target)
    (hfront : frontier K ⊆ range (fun w : Circle ↦ b false (w, 0)) ∪
      range (fun w : Circle ↦ b true (w, 0)))
    (hside : ∀ i x, x ∈ (b i).target → (x ∈ K ↔ 0 ≤ ((b i).symm x).2))
    (u : Cylinder → ℝ) (hu : ContMDiffOn CylinderModel 𝓘(ℝ) ∞ u (interior K))
    (huvalues : MapsTo u (interior K) (Ioo 0 1))
    (huregular : ∀ x ∈ interior K, mfderiv CylinderModel 𝓘(ℝ) u x ≠ 0)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (v : Bool → Cylinder → ℝ)
    (hv : ∀ i, ContMDiffOn CylinderModel 𝓘(ℝ) ∞ (v i)
      ((univ : Set Circle) ×ˢ Ioo (-R) R))
    (hvderiv : ∀ i (w : Circle) t, t ∈ Ioo (-R) R →
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s ↦ v i (w, s)) d t)
    (hvvalues : ∀ i (w : Circle) t, t ∈ Ioo (-R) R →
      (0 ≤ v i (w, t) ↔ 0 ≤ t) ∧ (v i (w, t) = 0 ↔ t = 0) ∧ v i (w, t) < 1)
    (hagree : ∀ i (w : Circle) t, t ∈ Ioo r R →
      u (b i (w, t)) = if i then 1 - v i (w, t) else v i (w, t)) :
    ∃ (O : TopologicalSpace.Opens Cylinder) (d : C^∞⟮CylinderModel, O; 𝓘(ℝ), ℝ⟯),
      K ⊆ (O : Set Cylinder) ∧
      Subtype.val '' (d ⁻¹' Icc 0 1) = K ∧
      (∀ i : Bool, Subtype.val '' (d ⁻¹' {if i then 1 else 0}) =
        range (fun w : Circle ↦ b i (w, 0))) ∧
      (∀ x : O, mfderiv CylinderModel 𝓘(ℝ) d x ≠ 0) ∧
      (∀ i (w : Circle) t, t ∈ Ioo (-R) R → ∃ hx : b i (w, t) ∈ O,
        d ⟨b i (w, t), hx⟩ = if i then 1 - v i (w, t) else v i (w, t)) ∧
      ∀ x : O, x.val ∈ interior K →
        (∀ i : Bool, x.val ∉ b i '' ((univ : Set Circle) ×ˢ Icc 0 r)) → d x = u x := by
  classical
  let P : Set Cylinder := (univ : Set Circle) ×ˢ Ioo (-R) R
  let V (i : Bool) := b i '' P
  let B (i : Bool) := b i '' ((univ : Set Circle) ×ˢ Icc 0 r)
  let W := interior K \ (B false ∪ B true)
  have hR : 0 < R := hr.trans hrR
  have hb (i : Bool) : IsOpenEmbedding (b i) :=
    (b i).toOpenPartialHomeomorph.isOpenEmbedding (hs i)
  have hbsource (i : Bool) (q : Cylinder) : q ∈ (b i).source := hs i ▸ mem_univ q
  have hbinv (i : Bool) (q : Cylinder) : (b i).symm (b i q) = q :=
    (b i).left_inv (hbsource i q)
  have hbtarget (i : Bool) (q : Cylinder) : b i q ∈ (b i).target :=
    (b i).map_source (hbsource i q)
  have hbsmooth (i : Bool) : ContMDiff CylinderModel CylinderModel ∞ (b i) := by
    have hh := (b i).contMDiffOn
    rw [hs i, contMDiffOn_univ] at hh
    exact hh
  have hV (i : Bool) : IsOpen (V i) := (hb i).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hBinV (i : Bool) : B i ⊆ V i := image_mono fun _ hq ↦
    ⟨hq.1, (neg_lt_zero.mpr hR).trans_le hq.2.1, hq.2.2.trans_lt hrR⟩
  have hcloseB (i : Bool) : IsClosed (B i) :=
    (((isCompact_univ (X := Circle)).prod isCompact_Icc).image (hb i).continuous).isClosed
  have hW : IsOpen W := isOpen_interior.sdiff ((hcloseB false).union (hcloseB true))
  have hVtarget (i : Bool) : V i ⊆ (b i).target := by
    rintro _ ⟨q, _, rfl⟩
    exact hbtarget i q
  have hzero (i : Bool) (w : Circle) : b i (w, 0) ∈ V i :=
    ⟨(w, 0), ⟨mem_univ _, neg_lt_zero.mpr hR, hR⟩, rfl⟩
  let O : TopologicalSpace.Opens Cylinder :=
    ⟨V false ∪ V true ∪ W, ((hV false).union (hV true)).union hW⟩
  have hVinO (i : Bool) : V i ⊆ (O : Set Cylinder) := by
    cases i
    · exact fun _ hx ↦ Or.inl (Or.inl hx)
    · exact fun _ hx ↦ Or.inl (Or.inr hx)
  have hKinO : K ⊆ (O : Set Cylinder) := by
    intro x hx
    by_cases hi : x ∈ interior K
    · by_cases hB : x ∈ B false ∪ B true
      · rcases hB with hB | hB
        · exact hVinO false (hBinV false hB)
        · exact hVinO true (hBinV true hB)
      · exact Or.inr ⟨hi, hB⟩
    · have hfrontx : x ∈ frontier K := hK.frontier_eq.symm ▸ ⟨hx, hi⟩
      rcases hfront hfrontx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact hVinO false (hzero false w)
      · exact hVinO true (hzero true w)
  let g (i : Bool) (x : Cylinder) := collarDepth i (v i ((b i).symm x))
  have hg (i : Bool) : ContMDiffOn CylinderModel 𝓘(ℝ) ∞ (g i) (V i) := by
    have hv' : ContMDiffOn CylinderModel 𝓘(ℝ) ∞ (v i ∘ (b i).symm) (V i) :=
      (hv i).comp ((b i).contMDiffOn_invFun.mono (hVtarget i)) (by
        rintro _ ⟨q, hq, rfl⟩
        change (b i).symm (b i q) ∈ P
        rwa [hbinv])
    cases i
    · exact hv'
    · exact contMDiffOn_const.sub hv'
  have hgb (i : Bool) (q : Cylinder) : g i (b i q) = collarDepth i (v i q) := by
    simp only [g, hbinv]
  have hgregular (i : Bool) (x : Cylinder) (hx : x ∈ V i) :
      mfderiv CylinderModel 𝓘(ℝ) (g i) x ≠ 0 := by
    obtain ⟨⟨w, t⟩, hq, rfl⟩ := hx
    have hx : b i (w, t) ∈ V i := ⟨(w, t), hq, rfl⟩
    let c (s : ℝ) := b i (w, s)
    have hc : ContMDiff 𝓘(ℝ) CylinderModel ∞ c :=
      (hbsmooth i).comp (contMDiff_const.prodMk contMDiff_id)
    have hgc : g i ∘ c = fun s ↦ collarDepth i (v i (w, s)) :=
      funext fun s ↦ hgb i (w, s)
    obtain ⟨d, hd₀, hd⟩ := hvderiv i w t hq.2
    have hmd := ((hg i).contMDiffAt ((hV i).mem_nhds hx)).mdifferentiableAt (by simp)
    have hcm := hc.mdifferentiableAt (by simp) (x := t)
    cases i
    · have hf : HasDerivAt (g false ∘ c) d t := hgc.symm ▸ hd
      exact mfderiv_ne_zero_of_hasDerivAt_curve hmd hcm hf hd₀.ne'
    · have hf : HasDerivAt (g true ∘ c) (0 - d) t := hgc.symm ▸
        (hasDerivAt_const t (1 : ℝ)).sub hd
      exact mfderiv_ne_zero_of_hasDerivAt_curve hmd hcm hf (by simpa using hd₀.ne')
  have hgagree (i : Bool) (x : Cylinder) (hx : x ∈ V i) (hw : x ∈ W) :
      g i x = u x := by
    obtain ⟨⟨w, t⟩, hq, rfl⟩ := hx
    have hnonneg : 0 ≤ t := by
      have hh := (hside i _ (hbtarget i (w, t))).mp (interior_subset hw.1)
      simpa only [hbinv] using hh
    have ht : r < t := by
      by_contra! hle
      have hB : b i (w, t) ∈ B i := ⟨(w, t), ⟨mem_univ _, hnonneg, hle⟩, rfl⟩
      apply hw.2
      cases i
      · exact Or.inl hB
      · exact Or.inr hB
    exact (hgb i (w, t)).trans (hagree i w t ⟨ht, hq.2.2⟩).symm
  let f (x : Cylinder) := if x ∈ V false then g false x else if x ∈ V true then g true x else u x
  have hfV (i : Bool) : EqOn f (g i) (V i) := by
    intro x hx
    cases i
    · simp [f, hx]
    · have hn := disjoint_right.mp (hdis.mono (hVtarget false) (hVtarget true)) hx
      simp [f, hn, hx]
  have hfW : EqOn f u W := by
    intro x hx
    by_cases hf₀ : x ∈ V false
    · exact (hfV false hf₀).trans (hgagree false x hf₀ hx)
    by_cases hf₁ : x ∈ V true
    · exact (hfV true hf₁).trans (hgagree true x hf₁ hx)
    simp [f, hf₀, hf₁]
  have hf (x : O) : ContMDiffAt CylinderModel 𝓘(ℝ) ∞ f x.val ∧
      mfderiv CylinderModel 𝓘(ℝ) f x.val ≠ 0 := by
    rcases x.property with (hx | hx) | hx
    · exact contMDiffAt_and_mfderiv_ne_zero_of_eqOn (hV false) hx (hfV false)
        ((hg false).contMDiffAt ((hV false).mem_nhds hx)) (hgregular false _ hx)
    · exact contMDiffAt_and_mfderiv_ne_zero_of_eqOn (hV true) hx (hfV true)
        ((hg true).contMDiffAt ((hV true).mem_nhds hx)) (hgregular true _ hx)
    · exact contMDiffAt_and_mfderiv_ne_zero_of_eqOn hW hx hfW
        (hu.contMDiffAt (isOpen_interior.mem_nhds hx.1)) (huregular _ hx.1)
  let d : C^∞⟮CylinderModel, O; 𝓘(ℝ), ℝ⟯ :=
    ⟨f ∘ Subtype.val, fun x ↦ contMDiffAt_subtype_iff.mpr (hf x).1⟩
  have hfb (i : Bool) (q : Cylinder) (hq : q ∈ P) :
      f (b i q) = collarDepth i (v i q) :=
    (hfV i ⟨q, hq, rfl⟩).trans (hgb i q)
  have hband (x : O) : d x ∈ Icc 0 1 ↔ x.val ∈ K := by
    have hVband (i : Bool) (x : Cylinder) (hx : x ∈ V i) : f x ∈ Icc 0 1 ↔ x ∈ K := by
      obtain ⟨⟨w, t⟩, hq, rfl⟩ := hx
      obtain ⟨hn, -, hlt⟩ := hvvalues i w t hq.2
      rw [hfb i _ hq, hside i _ (hbtarget i (w, t)), hbinv]
      exact (collarDepth_mem_Icc i hlt).trans hn
    change f x.val ∈ Icc 0 1 ↔ x.val ∈ K
    rcases x.property with (hx | hx) | hx
    · exact hVband false _ hx
    · exact hVband true _ hx
    · rw [hfW hx]
      exact ⟨fun _ ↦ interior_subset hx.1, fun _ ↦ Ioo_subset_Icc_self (huvalues hx.1)⟩
  have hendpoint (i : Bool) (x : O) : d x = (if i then 1 else 0) ↔
      x.val ∈ range (fun w : Circle ↦ b i (w, 0)) := by
    constructor
    · intro he
      change f x.val = _ at he
      have hVlevel (j : Bool) (y : Cylinder) (hy : y ∈ V j)
          (heq : f y = (if i then 1 else 0)) : y ∈ range (fun w : Circle ↦ b i (w, 0)) := by
        obtain ⟨⟨w, t⟩, hq, rfl⟩ := hy
        obtain ⟨-, hz, hlt⟩ := hvvalues j w t hq.2
        rw [hfb j _ hq] at heq
        obtain ⟨rfl, hvz⟩ := (collarDepth_eq_endpoint i j hlt).mp heq
        have ht : t = 0 := hz.mp hvz
        exact ⟨w, by rw [ht]⟩
      rcases x.property with (hx | hx) | hx
      · exact hVlevel false _ hx he
      · exact hVlevel true _ hx he
      · rw [hfW hx] at he
        have hbnd := huvalues hx.1
        cases i
        · have hz : u x.val = 0 := he
          exact (hbnd.1.ne' hz).elim
        · have ho : u x.val = 1 := he
          exact (hbnd.2.ne ho).elim
    · rintro ⟨w, hw⟩
      change f x.val = _
      have hq : (w, (0 : ℝ)) ∈ P := ⟨mem_univ _, neg_lt_zero.mpr hR, hR⟩
      rw [← hw, hfb i _ hq, (hvvalues i w 0 hq.2).2.1.mpr rfl]
      cases i <;> simp [collarDepth]
  refine ⟨O, d, hKinO, ?_, ?_, ?_, ?_, ?_⟩
  · exact image_preimage_eq_of_subtype_iff hKinO hband
  · intro i
    exact image_preimage_eq_of_subtype_iff (by rintro _ ⟨w, rfl⟩; exact hVinO i (hzero i w))
      (hendpoint i)
  · exact fun x hz ↦ (hf x).2 (TauCeti.Manifold.mfderiv_comp_subtype_val_eq_zero_iff.mp hz)
  · intro i w t ht
    have hq : (w, t) ∈ P := ⟨mem_univ _, ht⟩
    exact ⟨hVinO i ⟨(w, t), hq, rfl⟩, hfb i (w, t) hq⟩
  · intro x hx hb
    exact hfW ⟨hx, fun h ↦ h.elim (hb false) (hb true)⟩

end ExoticS4.KnotBar.Satellite
