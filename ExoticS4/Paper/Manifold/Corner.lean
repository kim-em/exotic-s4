/-
The corner filling of paper X, Section 2.1, and the open four-manifold `O°`.
-/
module

public import ExoticS4.Paper.Manifold.Bundle

/-!
# The corner filling and the manifold `O°` (paper X, Section 2.1)

Paper X (l.513-518): "Attach `(S¹ × D²) × I` to the thickened corner torus between seams `0` and
`7` at `q`, along `(S¹ × ∂D²) × I`, with meridian `x₇ + 2x₀`. [...] Denote the resulting
four-manifold by `O` and its boundary by `Y`."

In the block coordinates `(f, w)` of `BundleSpace` the region near the hole `q = 1` over the end
`C` (`w` near `1`) is a product of two punctured discs with coordinates `ζ = f - 1`, `ω = w - 1`:
both twists are the identity there (`pw_eq_self`). The class `x₀` is the loop of `ζ` (the
meridian of the hole `q`) and `x₇` is the loop of `ω` at fixed `f` (the regular fiber of the
rotating part over `C`, which in block coordinates is the product fiber; see `STATUS.md`).
The solid torus times interval is the block

`fillBlock = {(α, β) : |α| < 1/4, 1/2 < |β| < 2}`

(`α` in the disc `D²`, `arg β` the circle, `|β|` the interval), attached by the monomial chart

`ζ = α² β`, `ω = α`, that is `α = w - 1`, `β = (f - 1)/(w - 1)²`.

The loop of `α` at fixed `β`, which bounds a disc in the block, winds twice in `ζ` and once in
`ω`: it is `x₇ + 2x₀`.

The attaching region lies across both blocks of the bundle, so the attaching map `fillGlue` is
assembled from one map per block with `OpenGlue.partialHomeomorph`, and the Hausdorff property is
checked block by block.

## Main declarations

* `ExoticS4.KnotBar.fillBlock`: the open solid torus times interval.
* `ExoticS4.KnotBar.fillMap`, `fillInv`: the monomial chart and its inverse.
* `ExoticS4.KnotBar.fillGlue`: the attaching map, from `BundleSpace` to `fillBlock`.
* `ExoticS4.KnotBar.OSpace`: **the interior of `O`**, with `ChartedSpace (ℂ × ℂ)`,
  `IsManifold 𝓘(ℝ, ℂ × ℂ) ∞` and `T2Space` instances.
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

/-- The block `S¹ × D² × I` of the corner filling, in coordinates `(α, β)`. -/
def fillSet : Set (ℂ × ℂ) := {q | ‖q.1‖ < 1 / 4 ∧ 1 / 2 < ‖q.2‖ ∧ ‖q.2‖ < 2}

theorem isOpen_fillSet : IsOpen fillSet :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))

/-- The block of the corner filling, an open subset of `ℂ²`. -/
def fillBlock : TopologicalSpace.Opens (ℂ × ℂ) := ⟨fillSet, isOpen_fillSet⟩

instance : Nonempty fillBlock := ⟨⟨(0, 1), by simp [fillBlock, fillSet]; norm_num⟩⟩

/-- The chart `(f, w) ↦ (α, β) = (w - 1, (f - 1)/(w - 1)²)`. -/
noncomputable def fillMap (p : ℂ × ℂ) : ℂ × ℂ := (p.2 - 1, (p.1 - 1) * ((p.2 - 1) ^ 2)⁻¹)

/-- The inverse chart `(α, β) ↦ (f, w) = (1 + α² β, 1 + α)`. -/
def fillInv (q : ℂ × ℂ) : ℂ × ℂ := (1 + q.1 ^ 2 * q.2, 1 + q.1)

theorem fillInv_fillMap {p : ℂ × ℂ} (h : p.2 ≠ 1) : fillInv (fillMap p) = p := by
  have h' : p.2 - 1 ≠ 0 := sub_ne_zero.2 h
  ext
  · simp only [fillInv, fillMap]
    field_simp
    ring
  · simp [fillInv, fillMap]

theorem fillMap_fillInv {q : ℂ × ℂ} (h : q.1 ≠ 0) : fillMap (fillInv q) = q := by
  ext
  · simp [fillInv, fillMap]
  · simp only [fillInv, fillMap, add_sub_cancel_left]
    field_simp

theorem contDiffOn_fillMap : ContDiffOn ℝ ∞ fillMap {p | p.2 ≠ 1} := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ p.2 - 1) {p | p.2 ≠ 1} :=
    (contDiff_snd.sub contDiff_const).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ ↦ p.1 - 1) {p | p.2 ≠ 1} :=
    (contDiff_fst.sub contDiff_const).contDiffOn
  exact h1.prodMk (h2.mul ((h1.pow 2).inv fun p hp ↦ pow_ne_zero 2 (sub_ne_zero.2 hp)))

theorem contDiff_fillInv : ContDiff ℝ ∞ fillInv :=
  (contDiff_const.add ((contDiff_fst.pow 2).mul contDiff_snd)).prodMk
    (contDiff_const.add contDiff_fst)

/-- A point of the attaching region is close to the hole `q = 1` and away from it. -/
theorem norm_sub_one_of_fillMap_mem {p : ℂ × ℂ} (h1 : p.2 ≠ 1) (h : fillMap p ∈ fillSet) :
    ‖p.1 - 1‖ < 1 / 8 ∧ p.1 ≠ 1 ∧ ‖p.2 - 1‖ < 1 / 4 := by
  obtain ⟨hα, hβ, hβ'⟩ := h
  have h' : p.2 - 1 ≠ 0 := sub_ne_zero.2 h1
  have e : p.1 - 1 = (fillMap p).2 * (fillMap p).1 ^ 2 := by
    simp only [fillMap]
    field_simp
  have hα0 : 0 ≤ ‖(fillMap p).1‖ := norm_nonneg _
  refine ⟨?_, ?_, hα⟩
  · rw [e, norm_mul, norm_pow]
    nlinarith [norm_nonneg (fillMap p).2]
  · intro h0
    have : (fillMap p).2 = 0 := by simp [fillMap, h0]
    rw [this, norm_zero] at hβ
    linarith

/-- Near the hole `q` over the end `C` the transition maps of the bundle are trivial. -/
theorem pw_eq_self {s : ℝ} (hs : s = 1 ∨ s = -1) {w f : ℂ} (hw : ‖w - 1‖ < 1 / 4)
    (hf : ‖f - 1‖ < 1 / 8) : pw s w f = f := by
  have hre : 1 / 2 < w.re := by
    have := Complex.abs_re_le_norm (w - 1)
    rw [Complex.sub_re, Complex.one_re, abs_le] at this
    linarith
  unfold pw
  split_ifs with h1 h2
  · rfl
  · linarith
  · have hn : ‖f - 2‖ ≤ 9 / 8 := by
      have : f - 2 = (f - 1) - 1 := by ring
      rw [this]
      calc ‖f - 1 - 1‖ ≤ ‖f - 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 9 / 8 := by rw [norm_one]; linarith
    have hsq : Complex.normSq (f - 2) ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (f - 2)]
    have hs' : -s = 1 ∨ -s = -1 := by
      rcases hs with rfl | rfl
      · exact .inr rfl
      · exact .inl (by norm_num)
    rw [fullTwist, twistProfile, twist_of_le 2 _ twistProfile_lt hsq, exp_sign_two_pi hs']
    ring

theorem one_notMem_baseA : (1 : ℂ) ∉ baseA := by simp [baseA]

theorem one_notMem_baseB : (1 : ℂ) ∉ baseB := by simp [baseB]

/-- The attaching chart over a base chart `D`, as an open partial homeomorphism of `ℂ²`. -/
noncomputable def fillAmbient (D : Set ℂ) (hD : IsOpen D) :
    OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := fillMap
  invFun := fillInv
  source := Prod.snd ⁻¹' D ∩ ({p | p.2 ≠ 1} ∩ fillMap ⁻¹' fillSet)
  target := fillSet ∩ ({q | q.1 ≠ 0} ∩ (fun q : ℂ × ℂ ↦ 1 + q.1) ⁻¹' D)
  map_source' p hp := by
    refine ⟨hp.2.2, sub_ne_zero.2 hp.2.1, ?_⟩
    simpa [fillMap] using hp.1
  map_target' q hq := by
    refine ⟨hq.2.2, by simpa [fillInv] using hq.2.1, ?_⟩
    rw [mem_preimage, fillMap_fillInv hq.2.1]
    exact hq.1
  left_inv' p hp := fillInv_fillMap hp.2.1
  right_inv' q hq := fillMap_fillInv hq.2.1
  open_source := (hD.preimage continuous_snd).inter
    (contDiffOn_fillMap.continuousOn.isOpen_inter_preimage
      (isOpen_ne_fun continuous_snd continuous_const) isOpen_fillSet)
  open_target := isOpen_fillSet.inter
    ((isOpen_ne_fun continuous_fst continuous_const).inter
      (hD.preimage (continuous_const.add continuous_fst)))
  continuousOn_toFun := contDiffOn_fillMap.continuousOn.mono fun _ hp ↦ hp.2.1
  continuousOn_invFun := contDiff_fillInv.continuous.continuousOn

theorem fillAmbient_source_subset_blockA :
    (fillAmbient baseA isOpen_baseA).source ⊆ blockA := by
  rintro p ⟨hD, h1, h⟩
  obtain ⟨hlt, hne, -⟩ := norm_sub_one_of_fillMap_mem h1 h
  refine ⟨?_, hD⟩
  simp only [punctures, mem_insert_iff, mem_singleton_iff]
  rintro (h | h | h)
  · rw [h] at hlt; norm_num at hlt
  · exact hne h
  · rw [h] at hlt; norm_num at hlt

theorem fillAmbient_source_subset_blockB :
    (fillAmbient baseB isOpen_baseB).source ⊆ blockB := by
  rintro p ⟨hD, h1, h⟩
  obtain ⟨hlt, hne, -⟩ := norm_sub_one_of_fillMap_mem h1 h
  refine ⟨?_, hD⟩
  simp only [punctures, mem_insert_iff, mem_singleton_iff]
  rintro (h | h | h)
  · rw [h] at hlt; norm_num at hlt
  · exact hne h
  · rw [h] at hlt; norm_num at hlt

theorem fillAmbient_target_subset (D : Set ℂ) (hD : IsOpen D) :
    (fillAmbient D hD).target ⊆ fillBlock := fun _ hq ↦ hq.1

/-- The attaching map of the corner block on the first block of the bundle. -/
noncomputable def fillA : OpenPartialHomeomorph blockA fillBlock :=
  Opens.restr (fillAmbient baseA isOpen_baseA) blockA fillBlock fillAmbient_source_subset_blockA
    (fillAmbient_target_subset _ _)

/-- The attaching map of the corner block on the second block of the bundle. -/
noncomputable def fillB : OpenPartialHomeomorph blockB fillBlock :=
  Opens.restr (fillAmbient baseB isOpen_baseB) blockB fillBlock fillAmbient_source_subset_blockB
    (fillAmbient_target_subset _ _)

theorem fillA_apply {x : blockA} (hx : x ∈ fillA.source) :
    (fillA x : ℂ × ℂ) = fillMap x := Opens.restr_apply hx

theorem fillB_apply {y : blockB} (hy : y ∈ fillB.source) :
    (fillB y : ℂ × ℂ) = fillMap y := Opens.restr_apply hy

theorem bundleGlue_apply {x : blockA} (hx : x ∈ bundleGlue.source) :
    (bundleGlue x : ℂ × ℂ) = (pw (-1) (x : ℂ × ℂ).2 (x : ℂ × ℂ).1, (x : ℂ × ℂ).2) :=
  Opens.restr_apply hx

/-- On the attaching region the gluing map of the bundle is the identity in coordinates. -/
theorem bundleGlue_eq_of_fill {x : blockA} (hx : x ∈ bundleGlue.source)
    (h : fillMap x ∈ fillSet) : (bundleGlue x : ℂ × ℂ) = x := by
  have h1 : (x : ℂ × ℂ).2 ≠ 1 := fun h ↦ one_notMem_baseA (h ▸ x.property.2)
  obtain ⟨hf, -, hw⟩ := norm_sub_one_of_fillMap_mem h1 h
  rw [bundleGlue_apply hx, pw_eq_self (.inr rfl) hw hf]

theorem fill_hsrc (x : blockA) (hx : x ∈ bundleGlue.source) :
    x ∈ fillA.source ↔ bundleGlue x ∈ fillB.source := by
  have h1 : (x : ℂ × ℂ).2 ≠ 1 := fun h ↦ one_notMem_baseA (h ▸ x.property.2)
  constructor
  · rintro ⟨-, -, h⟩
    have e := bundleGlue_eq_of_fill hx h
    change (bundleGlue x : ℂ × ℂ) ∈ (fillAmbient baseB isOpen_baseB).source
    refine ⟨(bundleGlue x).property.2, ?_, ?_⟩
    · rw [e]; exact h1
    · rw [mem_preimage, e]; exact h
  · rintro ⟨-, h1', h⟩
    have e := bundleGlue_apply hx
    rw [e] at h h1'
    obtain ⟨hf, -, hw⟩ := norm_sub_one_of_fillMap_mem h1' h
    have e2 : pw 1 (x : ℂ × ℂ).2 (pw (-1) (x : ℂ × ℂ).2 (x : ℂ × ℂ).1) = (x : ℂ × ℂ).1 := by
      simpa using pw_neg_pw (-1) (x : ℂ × ℂ).2 (x : ℂ × ℂ).1
    rw [pw_eq_self (.inl rfl) hw hf] at e2
    have e3 : (pw (-1) (x : ℂ × ℂ).2 (x : ℂ × ℂ).1, (x : ℂ × ℂ).2) = (x : ℂ × ℂ) :=
      Prod.ext e2 rfl
    rw [e3] at h
    exact ⟨x.property.2, h1, h⟩

theorem fill_hagree (x : blockA) (hx : x ∈ bundleGlue.source) (h1 : x ∈ fillA.source)
    (h2 : bundleGlue x ∈ fillB.source) : fillA x = fillB (bundleGlue x) := by
  apply Subtype.ext
  rw [fillA_apply h1, fillB_apply h2, bundleGlue_eq_of_fill hx h1.2.2]

theorem fill_hinj (x : blockA) (hx : x ∈ fillA.source) (y : blockB) (hy : y ∈ fillB.source)
    (h : fillA x = fillB y) : x ∈ bundleGlue.source ∧ bundleGlue x = y := by
  have e : (x : ℂ × ℂ) = y := by
    have := congrArg (fun z : fillBlock ↦ fillInv (z : ℂ × ℂ)) h
    simpa [fillA_apply hx, fillB_apply hy, fillInv_fillMap hx.2.1, fillInv_fillMap hy.2.1]
      using this
  have hs : x ∈ bundleGlue.source :=
    ⟨x.property.1, mem_baseA_and_baseB.1 ⟨x.property.2, e ▸ y.property.2⟩⟩
  exact ⟨hs, Subtype.ext ((bundleGlue_eq_of_fill hs hx.2.2).trans e)⟩

/-- **The attaching map of the corner filling** (X l.513-516), from the bundle to the block
`S¹ × D² × I`. -/
noncomputable def fillGlue : OpenPartialHomeomorph BundleSpace fillBlock :=
  OpenGlue.partialHomeomorph (e := bundleGlue) fillA fillB fill_hagree fill_hinj

theorem isClosed_graph_fillA : IsClosed (OpenGlue.graph fillA) :=
  OpenGlue.isClosed_graph_of_proj (π₁ := fun x : blockA ↦ fillMap x)
    (π₂ := fun y : fillBlock ↦ (y : ℂ × ℂ))
    (contDiffOn_fillMap.continuousOn.comp_continuous continuous_subtypeVal fun x h ↦
      one_notMem_baseA (h ▸ x.property.2))
    continuous_subtypeVal (fun _ hx ↦ fillA_apply hx) fun x y hxy ↦
    ⟨x.property.2, fun h ↦ one_notMem_baseA (h ▸ x.property.2), by
      rw [mem_preimage, hxy]; exact y.property⟩

theorem isClosed_graph_fillB : IsClosed (OpenGlue.graph fillB) :=
  OpenGlue.isClosed_graph_of_proj (π₁ := fun x : blockB ↦ fillMap x)
    (π₂ := fun y : fillBlock ↦ (y : ℂ × ℂ))
    (contDiffOn_fillMap.continuousOn.comp_continuous continuous_subtypeVal fun x h ↦
      one_notMem_baseB (h ▸ x.property.2))
    continuous_subtypeVal (fun _ hx ↦ fillB_apply hx) fun x y hxy ↦
    ⟨x.property.2, fun h ↦ one_notMem_baseB (h ▸ x.property.2), by
      rw [mem_preimage, hxy]; exact y.property⟩

/-- **The interior of the four-manifold `O`** (X l.513-518): the bundle with its corner
filled. -/
def OSpace : Type := OpenGlue fillGlue

namespace OSpace

noncomputable instance : TopologicalSpace OSpace :=
  inferInstanceAs (TopologicalSpace (OpenGlue fillGlue))

noncomputable instance : ChartedSpace (ℂ × ℂ) OSpace := OpenGlue.chartedSpace fillGlue

theorem contMDiffOn_fillGlue :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ fillGlue fillGlue.source :=
  OpenGlue.contMDiffOn_partialHomeomorph BundleSpace.contMDiffOn_bundleGlue
    BundleSpace.contMDiffOn_bundleGlue_symm fillA fillB fill_hagree fill_hinj
    (Opens.contMDiffOn_restr (contDiffOn_fillMap.mono fun _ hp ↦ hp.2.1))
    (Opens.contMDiffOn_restr (contDiffOn_fillMap.mono fun _ hp ↦ hp.2.1))

theorem contMDiffOn_fillGlue_symm :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ fillGlue.symm fillGlue.target :=
  OpenGlue.contMDiffOn_partialHomeomorph_symm BundleSpace.contMDiffOn_bundleGlue
    BundleSpace.contMDiffOn_bundleGlue_symm fillA fillB fill_hagree fill_hinj
    (Opens.contMDiffOn_restr_symm contDiff_fillInv.contDiffOn)
    (Opens.contMDiffOn_restr_symm contDiff_fillInv.contDiffOn)

instance : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ OSpace :=
  OpenGlue.isManifold contMDiffOn_fillGlue contMDiffOn_fillGlue_symm

/-- `O°` is Hausdorff. -/
instance : T2Space OSpace :=
  OpenGlue.t2Space <|
    OpenGlue.isClosed_graph_partialHomeomorph fillA fillB fill_hagree fill_hinj fill_hsrc
      isClosed_graph_fillA isClosed_graph_fillB

end OSpace

end ExoticS4.KnotBar
