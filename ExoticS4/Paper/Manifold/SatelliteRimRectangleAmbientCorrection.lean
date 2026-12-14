import ExoticS4.Paper.Manifold.SatelliteRelativeExteriorBicollarExtension

/-!
# Supported vertical changes on a compact rectangle

Given two continuous height maps strictly increasing in depth and agreeing at their depth
endpoints, interpolate with an angular cutoff valued in [0, 1]. The two maps have the same
image, and their comparison gives a homeomorphism of the rectangle that extends by the
identity. These results support the collar constructions in Paper X, §2.2, lines 652–656 and
§2.4, lines 864–883. -/

open Function Set Topology
open scoped ContDiff

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

/-- A closed rectangle in the angular and signed depth coordinates (Paper X, §2.2, lines
652–656 and §2.4, lines 864–883). -/
abbrev ClosedRimRectangle (a b l u : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ Icc l u

/-- An open rectangle in the angular and signed depth coordinates (Paper X, §2.2, lines
652–656 and §2.4, lines 864–883). -/
abbrev OpenRimRectangle (a b l u : ℝ) : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo l u

/-- Interpolate the two height functions with a cutoff depending only on the angle (Paper X,
§2.2, lines 652–656 and §2.4, lines 864–883). -/
def rimHeightInterpolation (χ : ℝ → ℝ) (old new : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 - χ q.1) * old q + χ q.1 * new q

/-- Given a zero value of the angular cutoff, the interpolation equals the original height
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem rimHeightInterpolation_eq_old {χ : ℝ → ℝ} {old new : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (h : χ q.1 = 0) : rimHeightInterpolation χ old new q = old q := by
  simp [rimHeightInterpolation, h]

/-- Given a value one of the angular cutoff, the interpolation equals the new height (Paper
X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem rimHeightInterpolation_eq_new {χ : ℝ → ℝ} {old new : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (h : χ q.1 = 1) : rimHeightInterpolation χ old new q = new q := by
  simp [rimHeightInterpolation, h]

private theorem rimHeightInterpolation_of_eq {χ : ℝ → ℝ} {old new : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (h : old q = new q) : rimHeightInterpolation χ old new q = old q := by
  unfold rimHeightInterpolation
  rw [← h]
  ring

private theorem rimHeightInterpolation_strictMono {χ : ℝ → ℝ} {old new : ℝ × ℝ → ℝ} {x l u : ℝ}
    (hχ : χ x ∈ Icc 0 1) (hOld : StrictMonoOn (fun t ↦ old (x, t)) (Icc l u))
    (hNew : StrictMonoOn (fun t ↦ new (x, t)) (Icc l u)) :
    StrictMonoOn (fun t ↦ rimHeightInterpolation χ old new (x, t)) (Icc l u) := by
  intro t ht v hv htv
  have ho := hOld ht hv htv
  have hn := hNew ht hv htv
  change (1 - χ x) * old (x, t) + χ x * new (x, t) <
    (1 - χ x) * old (x, v) + χ x * new (x, v)
  rcases hχ.1.eq_or_lt with he | hp
  · simpa only [← he, sub_zero, one_mul, zero_mul, add_zero] using ho
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ho.le (sub_nonneg.mpr hχ.2))
      (mul_lt_mul_of_pos_left hn hp)

private def heightGraph (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, f q)

private theorem heightGraph_inj {a b l u : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, StrictMonoOn (fun t ↦ f (x, t)) (Icc l u)) :
    Injective (fun q : ClosedRimRectangle a b l u ↦ heightGraph f q.val) := by
  rintro ⟨⟨x, t⟩, hx, ht⟩ ⟨⟨y, v⟩, hy, hv⟩ h
  have he : x = y := congrArg Prod.fst h
  subst y
  exact Subtype.ext (Prod.ext rfl ((hf x hx).injOn ht hv (congrArg Prod.snd h)))

private theorem heightGraph_range {a b l u : ℝ} (hlu : l ≤ u) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (ClosedRimRectangle a b l u))
    (hmono : ∀ x ∈ Icc a b, StrictMonoOn (fun t ↦ f (x, t)) (Icc l u)) :
    range (fun q : ClosedRimRectangle a b l u ↦ heightGraph f q.val) =
      {y | y.1 ∈ Icc a b ∧ y.2 ∈ Icc (f (y.1, l)) (f (y.1, u))} := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨⟨y, v⟩, hy, hv⟩, h⟩
    have he : (y, f (y, v)) = (x, t) := h
    rw [← he]
    exact ⟨hy, (hmono y hy).monotoneOn ⟨le_rfl, hlu⟩ hv hv.1,
      (hmono y hy).monotoneOn hv ⟨hlu, le_rfl⟩ hv.2⟩
  · rintro ⟨hx, ht⟩
    have hc : ContinuousOn (fun v ↦ f (x, v)) (Icc l u) :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv ↦ ⟨hx, hv⟩)
    obtain ⟨v, hv, he⟩ := intermediate_value_Icc hlu hc ht
    exact ⟨⟨(x, v), hx, hv⟩, Prod.ext rfl he⟩

private def heightGraphHomeomorph {a b l u : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (ClosedRimRectangle a b l u))
    (hmono : ∀ x ∈ Icc a b, StrictMonoOn (fun t ↦ f (x, t)) (Icc l u)) :
    ClosedRimRectangle a b l u ≃ₜ
      range (fun q : ClosedRimRectangle a b l u ↦ heightGraph f q.val) := by
  letI : CompactSpace (ClosedRimRectangle a b l u) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hc : Continuous (fun q : ClosedRimRectangle a b l u ↦ heightGraph f q.val) :=
    (continuous_fst.comp continuous_subtypeVal).prodMk
      (continuousOn_iff_continuous_domRestrict.mp hf)
  exact (hc.isClosedEmbedding (heightGraph_inj hmono)).isEmbedding.toHomeomorph

/-- Given continuous height functions strictly increasing in depth and agreeing at the depth
endpoints, and a continuous angular cutoff valued in [0, 1], following the interpolated map
by the original inverse gives a rectangle homeomorphism. It preserves angle and fixes both
depth edges and every slice on which the cutoff is zero (Paper X, §2.2, lines 652–656 and
§2.4, lines 864–883). -/
theorem exists_rimRectangle_interpolation_homeomorph {a b l u : ℝ} (hlu : l ≤ u)
    {χ : ℝ → ℝ} {old new : ℝ × ℝ → ℝ} (hχ : ContinuousOn χ (Icc a b))
    (hχrange : MapsTo χ (Icc a b) (Icc 0 1))
    (ho : ContinuousOn old (ClosedRimRectangle a b l u))
    (hn : ContinuousOn new (ClosedRimRectangle a b l u))
    (hOld : ∀ x ∈ Icc a b, StrictMonoOn (fun t ↦ old (x, t)) (Icc l u))
    (hNew : ∀ x ∈ Icc a b, StrictMonoOn (fun t ↦ new (x, t)) (Icc l u))
    (hEnds : ∀ x ∈ Icc a b, old (x, l) = new (x, l) ∧ old (x, u) = new (x, u)) :
    ∃ H : ClosedRimRectangle a b l u ≃ₜ ClosedRimRectangle a b l u,
      (∀ q, (H q).val.1 = q.val.1 ∧ old (H q).val = rimHeightInterpolation χ old new q.val) ∧
      ∀ q, χ q.val.1 = 0 ∨ q.val.2 = l ∨ q.val.2 = u → H q = q := by
  let R := ClosedRimRectangle a b l u
  let g := rimHeightInterpolation χ old new
  have hχR : ContinuousOn (fun q : ℝ × ℝ ↦ χ q.1) R :=
    hχ.comp continuous_fst.continuousOn (fun _ h ↦ h.1)
  have hg : ContinuousOn g R :=
    ((continuousOn_const.sub hχR).mul ho).add (hχR.mul hn)
  have hgMono (x : ℝ) (hx : x ∈ Icc a b) : StrictMonoOn (fun t ↦ g (x, t)) (Icc l u) :=
    rimHeightInterpolation_strictMono (hχrange hx) (hOld x hx) (hNew x hx)
  have hr : range (fun q : R ↦ heightGraph g q.val) =
      range (fun q : R ↦ heightGraph old q.val) := by
    rw [heightGraph_range hlu hg hgMono, heightGraph_range hlu ho hOld]
    ext ⟨x, t⟩
    constructor <;> rintro ⟨hx, ht⟩ <;> refine ⟨hx, ?_⟩
    · simpa only [g, rimHeightInterpolation_of_eq (hEnds x hx).1,
        rimHeightInterpolation_of_eq (hEnds x hx).2]
        using ht
    · simpa only [g, rimHeightInterpolation_of_eq (hEnds x hx).1,
        rimHeightInterpolation_of_eq (hEnds x hx).2]
        using ht
  let H := ((heightGraphHomeomorph hg hgMono).trans (Homeomorph.setCongr hr)).trans
    (heightGraphHomeomorph ho hOld).symm
  have he (q : R) : heightGraph old (H q).val = heightGraph g q.val := by
    have h := (heightGraphHomeomorph ho hOld).apply_symm_apply
      (Homeomorph.setCongr hr (heightGraphHomeomorph hg hgMono q))
    exact congrArg Subtype.val h
  refine ⟨H, ?_, ?_⟩
  · intro q
    have hfirst := congrArg (fun v : ℝ × ℝ ↦ v.1) (he q)
    have hsecond := congrArg (fun v : ℝ × ℝ ↦ v.2) (he q)
    exact ⟨hfirst, hsecond⟩
  intro q hq
  apply heightGraph_inj hOld
  change heightGraph old (H q).val = heightGraph old q.val
  rw [he]
  refine Prod.ext rfl ?_
  change g q.val = old q.val
  rcases hq with hz | hl | hu
  · exact rimHeightInterpolation_eq_old hz
  · apply rimHeightInterpolation_of_eq
    exact (show q.val = (q.val.1, l) from Prod.ext rfl hl).symm ▸ (hEnds q.val.1 q.property.1).1
  · apply rimHeightInterpolation_of_eq
    exact (show q.val = (q.val.1, u) from Prod.ext rfl hu).symm ▸ (hEnds q.val.1 q.property.1).2

open private extendClosed extendClosedFun extendClosedFun_inside extendClosedFun_outside
  from ExoticS4.Paper.Manifold.SatelliteRelativeExteriorBicollarExtension

/-- Given an embedding of a compact rectangle with open interior image into a Hausdorff
space and a rectangle homeomorphism fixing the boundary, extend it to an ambient
homeomorphism fixing the complement of the open interior image (Paper X, §2.2, lines 652–656
and §2.4, lines 864–883). -/
theorem exists_ambient_rimRectangle_extension {M : Type*} [TopologicalSpace M] [T2Space M]
    {a b l u : ℝ} (e : ClosedRimRectangle a b l u → M) (he : IsEmbedding e)
    (hopen : IsOpen (e '' {q | q.val ∈ OpenRimRectangle a b l u}))
    (H : ClosedRimRectangle a b l u ≃ₜ ClosedRimRectangle a b l u)
    (hfix : ∀ q, q.val ∉ OpenRimRectangle a b l u → H q = q) :
    ∃ K : M ≃ₜ M, (∀ q, K (e q) = e (H q)) ∧
      ∀ y ∉ e '' {q | q.val ∈ OpenRimRectangle a b l u}, K y = y := by
  let R := ClosedRimRectangle a b l u
  let A := range e
  let B := e '' {q : R | q.val ∈ OpenRimRectangle a b l u}
  let : CompactSpace R := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hc : IsClosed A := (isCompact_range he.continuous).isClosed
  have hB : B ⊆ interior A :=
    interior_maximal (by rintro _ ⟨q, _, rfl⟩; exact ⟨q, rfl⟩) hopen
  let J := he.toHomeomorph
  let V := J.symm.trans (H.trans J)
  have hV (q : R) : V (J q) = J (H q) := by
    change J (H (J.symm (J q))) = _
    rw [J.symm_apply_apply]
  have hfront (y : A) (hy : y.val ∉ interior A) : V y = y := by
    obtain ⟨q, rfl⟩ := J.surjective y
    rw [hV, hfix q (fun h ↦ hy (hB ⟨q, h, rfl⟩))]
  let K := extendClosed hc V hfront
  have hK (q : R) : K (e q) = e (H q) := by
    change extendClosedFun V (J q).val = (J (H q)).val
    rw [extendClosedFun_inside, hV]
  refine ⟨K, hK, ?_⟩
  intro y hy
  by_cases h : y ∈ A
  · obtain ⟨q, rfl⟩ := h
    rw [hK, hfix q (fun hh ↦ hy ⟨q, hh, rfl⟩)]
  · exact extendClosedFun_outside V h

/-- Given a rectangle embedding with open interior image into a Hausdorff space, continuous
strictly depth-increasing height maps agreeing at the depth endpoints, and a continuous [0,
1]-valued cutoff vanishing at both angular endpoints, the interpolated height comparison
extends by the identity to the ambient space (Paper X, §2.2, lines 652–656 and §2.4, lines
864–883). -/
theorem exists_ambient_rimRectangle_interpolation {M : Type*} [TopologicalSpace M] [T2Space M]
    {a b l u : ℝ} (hlu : l ≤ u)
    (e : ClosedRimRectangle a b l u → M) (he : IsEmbedding e)
    (hopen : IsOpen (e '' {q | q.val ∈ OpenRimRectangle a b l u}))
    {χ : ℝ → ℝ} {old new : ℝ × ℝ → ℝ} (hχ : ContinuousOn χ (Icc a b))
    (hχrange : MapsTo χ (Icc a b) (Icc 0 1)) (hχa : χ a = 0) (hχb : χ b = 0)
    (ho : ContinuousOn old (ClosedRimRectangle a b l u))
    (hn : ContinuousOn new (ClosedRimRectangle a b l u))
    (hOld : ∀ x ∈ Icc a b, StrictMonoOn (fun t ↦ old (x, t)) (Icc l u))
    (hNew : ∀ x ∈ Icc a b, StrictMonoOn (fun t ↦ new (x, t)) (Icc l u))
    (hEnds : ∀ x ∈ Icc a b, old (x, l) = new (x, l) ∧ old (x, u) = new (x, u)) :
    ∃ (H : ClosedRimRectangle a b l u ≃ₜ ClosedRimRectangle a b l u) (K : M ≃ₜ M),
      (∀ q, (H q).val.1 = q.val.1 ∧ old (H q).val = rimHeightInterpolation χ old new q.val) ∧
      (∀ q, K (e q) = e (H q)) ∧
      ∀ y ∉ e '' {q | q.val ∈ OpenRimRectangle a b l u}, K y = y := by
  obtain ⟨H, hH, hfix⟩ :=
    exists_rimRectangle_interpolation_homeomorph hlu hχ hχrange ho hn hOld hNew hEnds
  have hf (q : ClosedRimRectangle a b l u) (hq : q.val ∉ OpenRimRectangle a b l u) : H q = q := by
    apply hfix
    obtain ⟨⟨x, t⟩, ⟨hxa, hxb⟩, htl, htu⟩ := q
    rcases hxa.eq_or_lt with he | hxa
    · exact Or.inl (he ▸ hχa)
    rcases hxb.eq_or_lt with he | hxb
    · exact Or.inl (he.symm ▸ hχb)
    rcases htl.eq_or_lt with he | htl
    · exact Or.inr (Or.inl he.symm)
    rcases htu.eq_or_lt with he | htu
    · exact Or.inr (Or.inr he)
    exact (hq ⟨⟨hxa, hxb⟩, htl, htu⟩).elim
  obtain ⟨K, hK, hout⟩ := exists_ambient_rimRectangle_extension e he hopen H hf
  exact ⟨H, K, hH, hK, hout⟩

/-- Given an embedded rectangle with open interior image in a Hausdorff space and continuous
strictly depth-increasing height maps agreeing at the depth endpoints, a smooth angular
cutoff selects the new height on a closed interior angular subinterval. The ambient
homeomorphism fixes the complement of the interior image and any prescribed set disjoint
from that image (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_ambient_rimRectangle_interpolation_with_cutoff
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {a b c d l u : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b) (hlu : l ≤ u)
    (e : ClosedRimRectangle a b l u → M) (he : IsEmbedding e)
    (hopen : IsOpen (e '' {q | q.val ∈ OpenRimRectangle a b l u}))
    {fixed : Set M} (hfixed : Disjoint fixed (e '' {q | q.val ∈ OpenRimRectangle a b l u}))
    {old new : ℝ × ℝ → ℝ}
    (ho : ContinuousOn old (ClosedRimRectangle a b l u))
    (hn : ContinuousOn new (ClosedRimRectangle a b l u))
    (hOld : ∀ x ∈ Icc a b, StrictMonoOn (fun t ↦ old (x, t)) (Icc l u))
    (hNew : ∀ x ∈ Icc a b, StrictMonoOn (fun t ↦ new (x, t)) (Icc l u))
    (hEnds : ∀ x ∈ Icc a b, old (x, l) = new (x, l) ∧ old (x, u) = new (x, u)) :
    ∃ (χ : ℝ → ℝ) (H : ClosedRimRectangle a b l u ≃ₜ ClosedRimRectangle a b l u)
      (K : M ≃ₜ M),
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Ioo a b ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ EqOn χ (fun _ ↦ 1) (Icc c d) ∧
      (∀ q, (H q).val.1 = q.val.1 ∧ old (H q).val = rimHeightInterpolation χ old new q.val) ∧
      (∀ q, q.val.1 ∈ Icc c d → old (H q).val = new q.val) ∧
      (∀ q, K (e q) = e (H q)) ∧ EqOn K id fixed ∧
      ∀ y ∉ e '' {q | q.val ∈ OpenRimRectangle a b l u}, K y = y := by
  obtain ⟨χ, hχ, _, hsupp, hl, hu, _⟩ :=
    Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo hac hcd hdb
  have hχrange (x : ℝ) : χ x ∈ Icc 0 1 := by
    exact ⟨(indicator_nonneg (fun _ _ ↦ zero_le_one) x).trans (hl x),
      (hu x).trans (indicator_le_self' (fun _ _ ↦ zero_le_one) x)⟩
  have hzero (x : ℝ) (hx : x ∉ Ioo a b) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsupp h))
  have hone (x : ℝ) (hx : x ∈ Icc c d) : χ x = 1 :=
    le_antisymm (hχrange x).2 (by simpa only [indicator_of_mem hx, Pi.one_apply] using hl x)
  obtain ⟨H, K, hH, hK, hf⟩ := exists_ambient_rimRectangle_interpolation hlu e he hopen
    hχ.continuous.continuousOn (fun x _ ↦ hχrange x) (hzero a fun h ↦ lt_irrefl a h.1)
    (hzero b fun h ↦ lt_irrefl b h.2) ho hn hOld hNew hEnds
  refine ⟨χ, H, K, hχ, hsupp, hχrange, fun x hx ↦ hone x hx, hH, ?_, hK, ?_, hf⟩
  · intro q hq
    exact (hH q).2.trans (rimHeightInterpolation_eq_new (hone _ hq))
  · intro y hy
    exact hf y (fun hm ↦ disjoint_left.mp hfixed hy hm)

/-- Given an embedded rectangle with open interior image in a Hausdorff space and continuous
strictly depth-increasing height maps agreeing at the depth endpoints, the ambient extension
realizes the new height on a closed interior angular subinterval and fixes any prescribed
set disjoint from the interior image (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).
-/
theorem exists_ambient_rimRectangle_interpolation_on_core
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {a b c d l u : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b) (hlu : l ≤ u)
    (e : ClosedRimRectangle a b l u → M) (he : IsEmbedding e)
    (hopen : IsOpen (e '' {q | q.val ∈ OpenRimRectangle a b l u}))
    {fixed : Set M} (hfixed : Disjoint fixed (e '' {q | q.val ∈ OpenRimRectangle a b l u}))
    {old new : ℝ × ℝ → ℝ}
    (ho : ContinuousOn old (ClosedRimRectangle a b l u))
    (hn : ContinuousOn new (ClosedRimRectangle a b l u))
    (hOld : ∀ x ∈ Icc a b, StrictMonoOn (fun t ↦ old (x, t)) (Icc l u))
    (hNew : ∀ x ∈ Icc a b, StrictMonoOn (fun t ↦ new (x, t)) (Icc l u))
    (hEnds : ∀ x ∈ Icc a b, old (x, l) = new (x, l) ∧ old (x, u) = new (x, u)) :
    ∃ (χ : ℝ → ℝ) (H : ClosedRimRectangle a b l u ≃ₜ ClosedRimRectangle a b l u)
      (K : M ≃ₜ M),
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Ioo a b ∧
      (∀ q, (H q).val.1 = q.val.1 ∧ old (H q).val = rimHeightInterpolation χ old new q.val) ∧
      (∀ q, q.val.1 ∈ Icc c d → old (H q).val = new q.val) ∧
      (∀ q, K (e q) = e (H q)) ∧ EqOn K id fixed ∧
      ∀ y ∉ e '' {q | q.val ∈ OpenRimRectangle a b l u}, K y = y := by
  obtain ⟨χ, H, K, hχ, hsupp, _, _, hH, hcore, hK, hF, hfar⟩ :=
    exists_ambient_rimRectangle_interpolation_with_cutoff hac hcd hdb hlu e he hopen hfixed
      ho hn hOld hNew hEnds
  exact ⟨χ, H, K, hχ, hsupp, hH, hcore, hK, hF, hfar⟩

end ExoticS4.KnotBar.SignedDepth
