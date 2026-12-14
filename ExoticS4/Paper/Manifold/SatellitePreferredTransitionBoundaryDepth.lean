import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Smooth depth and defining functions for side annuli

Smooth cutoffs extend local coordinates at the two boundary circles to a
smooth depth function on the cylinder. They also extend local defining
functions to a signed defining function on the cylinder. These constructions
are used for the side annuli of the external circle in the knot bar
(Paper X, §2.2, lines 649–656, and §2.4, lines 857–875).
-/

open Filter Function Manifold Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CylinderDepth := C^∞⟮CylinderModel, Cylinder; 𝓘(ℝ), ℝ⟯
private abbrev CylinderCollar := PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞

private theorem contMDiff_mul_of_tsupport_subset
    {U : Set Cylinder} (hU : IsOpen U) {β u : Cylinder → ℝ}
    (hβ : ContMDiff CylinderModel 𝓘(ℝ) ∞ β) (hβU : tsupport β ⊆ U)
    (hu : ContMDiffOn CylinderModel 𝓘(ℝ) ∞ u U) :
    ContMDiff CylinderModel 𝓘(ℝ) ∞ (fun x ↦ β x * u x) := by
  intro x
  by_cases hx : x ∈ U
  · exact (hβ x).mul ((hu x hx).contMDiffAt (hU.mem_nhds hx))
  · have hn : (tsupport β)ᶜ ∈ 𝓝 x :=
      (isClosed_tsupport β).isOpen_compl.mem_nhds (fun hxβ ↦ hx (hβU hxβ))
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hn] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

private theorem exists_boundaryCutoffs {C U : Bool → Set Cylinder}
    (hC : ∀ i, IsCompact (C i)) (hU : ∀ i, IsOpen (U i))
    (hCU : ∀ i, C i ⊆ U i) (hdisj : Disjoint (U false) (U true)) :
    ∃ (β : Bool → Cylinder → ℝ) (V : Bool → Set Cylinder),
      (∀ i, ContMDiff CylinderModel 𝓘(ℝ) ∞ (β i)) ∧
      (∀ i, tsupport (β i) ⊆ U i) ∧ (∀ i x, β i x ∈ Icc 0 1) ∧
      (∀ i, IsOpen (V i) ∧ C i ⊆ V i ∧ V i ⊆ U i) ∧
      (∀ x ∈ V false, β false x = 1 ∧ β true x = 0) ∧
      (∀ x ∈ V true, β false x = 0 ∧ β true x = 1) := by
  choose β hβ hone hcompact hsupport hrange using fun i ↦
    (hC i).exists_contMDiff_one_nhds_tsupport_subset CylinderModel (hU i) (hCU i)
  let V i := U i ∩ interior {x | β i x = 1}
  have hVC (i : Bool) : C i ⊆ V i := fun x hx ↦
    ⟨hCU i hx, mem_interior_iff_mem_nhds.mpr (nhds_le_nhdsSet hx (hone i))⟩
  refine ⟨β, V, hβ, hsupport, hrange, fun i ↦
    ⟨(hU i).inter isOpen_interior, hVC i, inter_subset_left⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨interior_subset hx.2, image_eq_zero_of_notMem_tsupport
      (fun hs ↦ disjoint_left.mp hdisj hx.1 (hsupport true hs))⟩
  · intro x hx
    exact ⟨image_eq_zero_of_notMem_tsupport
      (fun hs ↦ disjoint_left.mp hdisj (hsupport false hs) hx.1), interior_subset hx.2⟩

private theorem mfderiv_eq_of_eventuallyEq {u v : Cylinder → ℝ} {x : Cylinder}
    (h : u =ᶠ[𝓝 x] v) :
    mfderiv CylinderModel 𝓘(ℝ) u x = mfderiv CylinderModel 𝓘(ℝ) v x := by
  ext w
  exact DFunLike.congr_fun (h.mfderiv_eq (I := CylinderModel) (I' := 𝓘(ℝ))) w

private theorem exists_smoothBoundaryDepth_in_Ioo
    {C U : Bool → Set Cylinder} (hC : ∀ i, IsCompact (C i))
    (hU : ∀ i, IsOpen (U i)) (hCU : ∀ i, C i ⊆ U i)
    (hdisj : Disjoint (U false) (U true))
    {u : Bool → Cylinder → ℝ}
    (hu : ∀ i, ContMDiffOn CylinderModel 𝓘(ℝ) ∞ (u i) (U i))
    (hlevel : ∀ i x, x ∈ C i → u i x = if i then 1 else 0)
    (hregular : ∀ i x, x ∈ U i → mfderiv CylinderModel 𝓘(ℝ) (u i) x ≠ 0)
    {S : Set Cylinder} (hbetween : ∀ i x, x ∈ S → x ∈ U i → u i x ∈ Ioo 0 1) :
    ∃ (d : CylinderDepth) (V : Bool → Set Cylinder),
      MapsTo d S (Ioo 0 1) ∧
      ∀ i, IsOpen (V i) ∧ C i ⊆ V i ∧ V i ⊆ U i ∧ EqOn d (u i) (V i) ∧
        EqOn d (fun _ ↦ if i then 1 else 0) (C i) ∧
        ∀ x ∈ V i, mfderiv CylinderModel 𝓘(ℝ) d x ≠ 0 := by
  obtain ⟨β, V, hβ, hβU, hβrange, hV, hβ₀, hβ₁⟩ :=
    exists_boundaryCutoffs hC hU hCU hdisj
  let f (x : Cylinder) := β false x * u false x + β true x * u true x +
    (1 - β false x - β true x) * (1 / 2)
  have hf : ContMDiff CylinderModel 𝓘(ℝ) ∞ f :=
    ((contMDiff_mul_of_tsupport_subset (hU false) (hβ false) (hβU false) (hu false)).add
      (contMDiff_mul_of_tsupport_subset (hU true) (hβ true) (hβU true) (hu true))).add
      (((contMDiff_const.sub (hβ false)).sub (hβ true)).mul contMDiff_const)
  have he (i : Bool) : EqOn f (u i) (V i) := by
    cases i
    · intro x hx
      simp [f, (hβ₀ x hx).1, (hβ₀ x hx).2]
    · intro x hx
      simp [f, (hβ₁ x hx).1, (hβ₁ x hx).2]
  have hmid : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hblend (i : Bool) (x : Cylinder) (hx : x ∈ S) (hxU : x ∈ U i) :
      β i x * u i x + (1 - β i x) * (1 / 2) ∈ Ioo 0 1 := by
    change β i x • u i x + (1 - β i x) • (1 / 2 : ℝ) ∈ Ioo 0 1
    exact (convex_Ioo (0 : ℝ) 1) (hbetween i x hx hxU) hmid
      (hβrange i x).1 (sub_nonneg.mpr (hβrange i x).2) (by ring)
  have hoff (i : Bool) (x : Cylinder) (hx : x ∉ U i) : β i x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hβU i h))
  refine ⟨⟨f, hf⟩, V, ?_, fun i ↦ ⟨(hV i).1, (hV i).2.1, (hV i).2.2, he i, ?_, ?_⟩⟩
  · intro x hx
    change f x ∈ Ioo 0 1
    by_cases hx₀ : x ∈ U false
    · have hother : x ∉ U true := disjoint_left.mp hdisj hx₀
      simpa only [f, hoff true x hother, zero_mul, add_zero, sub_zero] using hblend false x hx hx₀
    by_cases hx₁ : x ∈ U true
    · simpa only [f, hoff false x hx₀, zero_mul, zero_add, sub_zero] using hblend true x hx hx₁
    · simpa only [f, hoff false x hx₀, hoff true x hx₁, zero_mul, zero_add, sub_zero, one_mul]
        using hmid
  · exact fun x hx ↦ (he i ((hV i).2.1 hx)).trans (hlevel i x hx)
  · intro x hx
    change mfderiv CylinderModel 𝓘(ℝ) f x ≠ 0
    have hn : ∀ᶠ y in 𝓝 x, y ∈ V i := (hV i).1.mem_nhds hx
    rw [mfderiv_eq_of_eventuallyEq (hn.mono (he i))]
    exact hregular i x ((hV i).2.2 hx)

/-- Given compact sets `C false`, `C true` contained in disjoint open sets `U false`, `U true` and
smooth local functions `u false`, `u true` with nonzero differential taking the values `0` and `1`
on `C false` and `C true`, they extend to a single smooth function on the cylinder agreeing with
`u i` near `C i` with nonzero differential there (for the side annuli associated with the external
circle in Paper X, §2.4, lines 868–875). -/
theorem exists_preferredTransition_smoothBoundaryDepth
    {C U : Bool → Set Cylinder} (hC : ∀ i, IsCompact (C i))
    (hU : ∀ i, IsOpen (U i)) (hCU : ∀ i, C i ⊆ U i)
    (hdisj : Disjoint (U false) (U true))
    {u : Bool → Cylinder → ℝ}
    (hu : ∀ i, ContMDiffOn CylinderModel 𝓘(ℝ) ∞ (u i) (U i))
    (hlevel : ∀ i x, x ∈ C i → u i x = if i then 1 else 0)
    (hregular : ∀ i x, x ∈ U i → mfderiv CylinderModel 𝓘(ℝ) (u i) x ≠ 0) :
    ∃ (d : CylinderDepth) (V : Bool → Set Cylinder),
      ∀ i, IsOpen (V i) ∧ C i ⊆ V i ∧ V i ⊆ U i ∧ EqOn d (u i) (V i) ∧
        EqOn d (fun _ ↦ if i then 1 else 0) (C i) ∧
        ∀ x ∈ V i, mfderiv CylinderModel 𝓘(ℝ) d x ≠ 0 := by
  obtain ⟨d, V, -, hV⟩ :=
    exists_smoothBoundaryDepth_in_Ioo hC hU hCU hdisj hu hlevel hregular
      (S := ∅) (fun _ _ hx _ ↦ hx.elim)
  exact ⟨d, V, hV⟩

/-- Given compact sets `C false`, `C true` covering `frontier K` inside disjoint open sets
`U false`, `U true`, and smooth local defining functions `u false`, `u true` for `K` with nonzero
differential, they extend to a smooth function whose nonpositive sublevel is `K` and whose zero
level is `C false ∪ C true`, agreeing with `u i` near `C i` with nonzero differential there (for
the side annuli associated with the external circle in Paper X, §2.4, lines 868–875). -/
theorem exists_preferredTransition_regularSublevel
    {K : Set Cylinder} {C U : Bool → Set Cylinder}
    (hC : ∀ i, IsCompact (C i)) (hU : ∀ i, IsOpen (U i))
    (hCU : ∀ i, C i ⊆ U i) (hdisj : Disjoint (U false) (U true))
    (hfrontier : frontier K ⊆ C false ∪ C true)
    {u : Bool → Cylinder → ℝ}
    (hu : ∀ i, ContMDiffOn CylinderModel 𝓘(ℝ) ∞ (u i) (U i))
    (hzero : ∀ i x, x ∈ U i → (u i x = 0 ↔ x ∈ C i))
    (hside : ∀ i x, x ∈ U i → (x ∈ K ↔ u i x ≤ 0))
    (hregular : ∀ i x, x ∈ U i → mfderiv CylinderModel 𝓘(ℝ) (u i) x ≠ 0) :
    ∃ (d : CylinderDepth) (V : Bool → Set Cylinder),
      K = d ⁻¹' Iic 0 ∧ d ⁻¹' {0} = C false ∪ C true ∧
      ∀ i, IsOpen (V i) ∧ C i ⊆ V i ∧ V i ⊆ U i ∧ EqOn d (u i) (V i) ∧
        ∀ x ∈ V i, mfderiv CylinderModel 𝓘(ℝ) d x ≠ 0 := by
  classical
  obtain ⟨β, V, hβ, hβU, hβrange, hV, hβ₀, hβ₁⟩ :=
    exists_boundaryCutoffs hC hU hCU hdisj
  let a (x : Cylinder) := 1 - β false x - β true x
  let b (x : Cylinder) : ℝ := if x ∈ K then -1 else 1
  let f (x : Cylinder) := β false x * u false x + β true x * u true x + a x * b x
  have ha : ContMDiff CylinderModel 𝓘(ℝ) ∞ a :=
    (contMDiff_const.sub (hβ false)).sub (hβ true)
  have hab : ContMDiff CylinderModel 𝓘(ℝ) ∞ (fun x ↦ a x * b x) := by
    intro x
    by_cases hx : x ∈ frontier K
    · have hcover := hfrontier hx
      have hn : ∀ᶠ y in 𝓝 x, a y * b y = (0 : ℝ) := by
        rcases hcover with hx₀ | hx₁
        · have hv : ∀ᶠ y in 𝓝 x, y ∈ V false :=
            (hV false).1.mem_nhds ((hV false).2.1 hx₀)
          exact hv.mono (fun y hy ↦ by simp [a, (hβ₀ y hy).1, (hβ₀ y hy).2])
        · have hv : ∀ᶠ y in 𝓝 x, y ∈ V true :=
            (hV true).1.mem_nhds ((hV true).2.1 hx₁)
          exact hv.mono (fun y hy ↦ by simp [a, (hβ₁ y hy).1, (hβ₁ y hy).2])
      exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hn
    · have hx' : x ∈ interior K ∪ interior Kᶜ := by
        rw [← compl_frontier_eq_union_interior]
        exact hx
      rcases hx' with hx' | hx'
      · have hk : ∀ᶠ y in 𝓝 x, y ∈ K := mem_interior_iff_mem_nhds.mp hx'
        exact ((ha x).mul (contMDiffAt_const (c := (-1 : ℝ)))).congr_of_eventuallyEq
          (hk.mono (fun y hy ↦ by simp [b, hy]))
      · have hk : ∀ᶠ y in 𝓝 x, y ∉ K := mem_interior_iff_mem_nhds.mp hx'
        exact ((ha x).mul (contMDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq
          (hk.mono (fun y hy ↦ by simp [b, hy]))
  have hf : ContMDiff CylinderModel 𝓘(ℝ) ∞ f :=
    ((contMDiff_mul_of_tsupport_subset (hU false) (hβ false) (hβU false) (hu false)).add
      (contMDiff_mul_of_tsupport_subset (hU true) (hβ true) (hβU true) (hu true))).add hab
  have he (i : Bool) : EqOn f (u i) (V i) := by
    cases i
    · intro x hx
      simp [f, a, (hβ₀ x hx).1, (hβ₀ x hx).2]
    · intro x hx
      simp [f, a, (hβ₁ x hx).1, (hβ₁ x hx).2]
  have hb (i : Bool) (x : Cylinder) (hx : x ∈ U i) :
      f x = β i x * u i x + (1 - β i x) * b x := by
    cases i
    · have hother : β true x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hs ↦ disjoint_left.mp hdisj hx (hβU true hs))
      simp [f, a, hother]
    · have hother : β false x = 0 := image_eq_zero_of_notMem_tsupport
        (fun hs ↦ disjoint_left.mp hdisj (hβU false hs) hx)
      simp [f, a, hother]
  have hsign (i : Bool) (x : Cylinder) (hx : x ∈ U i) :
      (f x ≤ 0 ↔ x ∈ K) ∧ (f x = 0 ↔ x ∈ C i) := by
    rcases lt_trichotomy (u i x) 0 with hn | hz | hp
    · have hk := (hside i x hx).mpr hn.le
      have hneg : f x < 0 := by
        rw [hb i x hx, show b x = -1 by simp [b, hk]]
        by_cases hβz : β i x = 0
        · simp [hβz]
        · exact add_neg_of_neg_of_nonpos
            (mul_neg_of_pos_of_neg (lt_of_le_of_ne (hβrange i x).1 (Ne.symm hβz)) hn)
            (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hβrange i x).2) (by linarith))
      simp [hneg.le, hk, hneg.ne, ← hzero i x hx, hn.ne]
    · have hc := (hzero i x hx).mp hz
      have hk := (hside i x hx).mpr hz.le
      have hfz := (he i ((hV i).2.1 hc)).trans hz
      simp [hfz, hk, hc]
    · have hk : x ∉ K := fun hm ↦ hp.not_ge ((hside i x hx).mp hm)
      have hpos : 0 < f x := by
        rw [hb i x hx, show b x = 1 by simp [b, hk]]
        by_cases hβz : β i x = 0
        · simp [hβz]
        · exact add_pos_of_pos_of_nonneg
            (mul_pos (lt_of_le_of_ne (hβrange i x).1 (Ne.symm hβz)) hp)
            (mul_nonneg (sub_nonneg.mpr (hβrange i x).2) zero_le_one)
      simp [hpos.not_ge, hk, hpos.ne', ← hzero i x hx, hp.ne']
  have hsignAll (x : Cylinder) :
      (f x ≤ 0 ↔ x ∈ K) ∧ (f x = 0 ↔ x ∈ C false ∪ C true) := by
    by_cases hx₀ : x ∈ U false
    · have hn : x ∉ C true := fun hc ↦ disjoint_left.mp hdisj hx₀ (hCU true hc)
      simpa only [mem_union, hn, or_false] using hsign false x hx₀
    by_cases hx₁ : x ∈ U true
    · have hn : x ∉ C false := fun hc ↦ disjoint_left.mp hdisj (hCU false hc) hx₁
      simpa only [mem_union, hn, false_or] using hsign true x hx₁
    have hβz (i : Bool) : β i x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      cases i
      · exact hx₀ (hβU false hs)
      · exact hx₁ (hβU true hs)
    have hf' : f x = b x := by simp [f, a, hβz]
    have hn₀ : x ∉ C false := fun hx ↦ hx₀ (hCU false hx)
    have hn₁ : x ∉ C true := fun hx ↦ hx₁ (hCU true hx)
    by_cases hk : x ∈ K <;> simp [hf', b, hk, hn₀, hn₁]
  refine ⟨⟨f, hf⟩, V, Set.ext (fun x ↦ (hsignAll x).1.symm),
    Set.ext (fun x ↦ (hsignAll x).2), ?_⟩
  intro i
  refine ⟨(hV i).1, (hV i).2.1, (hV i).2.2, he i, ?_⟩
  intro x hx
  change mfderiv CylinderModel 𝓘(ℝ) f x ≠ 0
  have hn : ∀ᶠ y in 𝓝 x, y ∈ V i := (hV i).1.mem_nhds hx
  rw [mfderiv_eq_of_eventuallyEq (hn.mono (he i))]
  exact hregular i x ((hV i).2.2 hx)

private theorem affineCollarCoordinate_smooth (c : CylinderCollar) (a s : ℝ) :
    ContMDiffOn CylinderModel 𝓘(ℝ) ∞ (fun x ↦ a + s * (c.symm x).2) c.target :=
  contMDiffOn_const.add (contMDiffOn_const.mul
    (contMDiff_snd.comp_contMDiffOn c.contMDiffOn_invFun))

private theorem affineCollarCoordinate_regular (c : CylinderCollar) (a : ℝ) {s : ℝ}
    (hs : s ≠ 0) {x : Cylinder} (hx : x ∈ c.target) :
    mfderiv CylinderModel 𝓘(ℝ) (fun y ↦ a + s * (c.symm y).2) x ≠ 0 := by
  have hlinear : HasDerivAt (fun t : ℝ ↦ a + s * t) s (c.symm x).2 := by
    convert (hasDerivAt_const (c.symm x).2 a).add
      ((hasDerivAt_id (c.symm x).2).const_mul s) using 1
    · rfl
    · simp only [zero_add, mul_one]
  have hdiff := (hlinear.hasFDerivAt.hasMFDerivAt.comp x
    ((hasMFDerivAt_snd (c.symm x)).comp x
      ((c.symm.mdifferentiableAt (by simp) hx).hasMFDerivAt)))
  let e : TangentSpace CylinderModel (c.symm x) := (0, 1)
  obtain ⟨v, hv⟩ := (c.symm.isInvertible_mfderiv (by simp) hx).surjective e
  let g : Cylinder → ℝ := (fun t ↦ a + s * t) ∘ Prod.snd ∘ c.symm
  have hvalue : mfderiv CylinderModel 𝓘(ℝ) g x v = s := by
    change mfderiv CylinderModel 𝓘(ℝ) ((fun t ↦ a + s * t) ∘ Prod.snd ∘ c.symm) x v = s
    rw [hdiff.mfderiv]
    change (mfderiv CylinderModel CylinderModel c.symm x v).2 * s = s
    rw [show (mfderiv CylinderModel CylinderModel c.symm x v).2 = 1 from
      congrArg Prod.snd hv, one_mul]
  change mfderiv CylinderModel 𝓘(ℝ) g x ≠ 0
  intro h
  rw [h, zero_apply] at hvalue
  exact hs hvalue.symm

private def collarZeroSection (c : CylinderCollar) : Set Cylinder :=
  range (fun w : Circle ↦ c (w, 0))

private theorem collarZeroSection_subset (c : CylinderCollar)
    (hsource : ∀ w : Circle, (w, (0 : ℝ)) ∈ c.source) :
    collarZeroSection c ⊆ c.target := by
  rintro _ ⟨w, rfl⟩
  exact c.map_source (hsource w)

private theorem isCompact_collarZeroSection (c : CylinderCollar)
    (hsource : ∀ w : Circle, (w, (0 : ℝ)) ∈ c.source) :
    IsCompact (collarZeroSection c) :=
  isCompact_range (c.contMDiffOn.continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) hsource)

private theorem mem_collarZeroSection_iff (c : CylinderCollar)
    (hsource : ∀ w : Circle, (w, (0 : ℝ)) ∈ c.source)
    {x : Cylinder} (hx : x ∈ c.target) :
    x ∈ collarZeroSection c ↔ (c.symm x).2 = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    change (c.symm (c (w, 0))).2 = 0
    exact congrArg Prod.snd (c.left_inv (hsource w))
  · intro h
    refine ⟨(c.symm x).1, ?_⟩
    change c ((c.symm x).1, 0) = x
    rw [← h, Prod.eta]
    exact c.right_inv hx

private theorem exists_smoothBoundaryDepth_of_collars_in_Ioo
    (c : Bool → CylinderCollar)
    (hsource : ∀ i (w : Circle), (w, (0 : ℝ)) ∈ (c i).source)
    (hdisj : Disjoint (c false).target (c true).target)
    {U : Bool → Set Cylinder} (hU : ∀ i, IsOpen (U i))
    (hUtarget : ∀ i, U i ⊆ (c i).target)
    (hCU : ∀ i, collarZeroSection (c i) ⊆ U i)
    {S : Set Cylinder} (hbetween : ∀ i x, x ∈ S → x ∈ U i →
      (if i then 1 - ((c i).symm x).2 else ((c i).symm x).2) ∈ Ioo 0 1) :
    ∃ (d : CylinderDepth) (V : Bool → Set Cylinder),
      MapsTo d S (Ioo 0 1) ∧
      ∀ i, IsOpen (V i) ∧ (∀ w : Circle, c i (w, 0) ∈ V i) ∧ V i ⊆ (c i).target ∧
        EqOn d (fun x ↦ if i then 1 - ((c i).symm x).2 else ((c i).symm x).2) (V i) ∧
        (∀ w : Circle, d (c i (w, 0)) = if i then 1 else 0) ∧
        ∀ x ∈ V i, mfderiv CylinderModel 𝓘(ℝ) d x ≠ 0 := by
  let C i := collarZeroSection (c i)
  let u (i : Bool) (x : Cylinder) := if i then 1 - ((c i).symm x).2 else ((c i).symm x).2
  have hu₀ : u false = fun x ↦ 0 + 1 * ((c false).symm x).2 := by
    funext x
    simp [u]
  have hu₁ : u true = fun x ↦ 1 + (-1) * ((c true).symm x).2 := by
    funext x
    simp [u, sub_eq_add_neg]
  have hu (i : Bool) : ContMDiffOn CylinderModel 𝓘(ℝ) ∞ (u i) (c i).target := by
    cases i
    · rw [hu₀]
      exact affineCollarCoordinate_smooth _ _ _
    · rw [hu₁]
      exact affineCollarCoordinate_smooth _ _ _
  have hlevel (i : Bool) (x : Cylinder) (hx : x ∈ C i) :
      u i x = if i then 1 else 0 := by
    rcases hx with ⟨w, rfl⟩
    simp [u, (c i).left_inv (hsource i w)]
  have hregular (i : Bool) (x : Cylinder) (hx : x ∈ (c i).target) :
      mfderiv CylinderModel 𝓘(ℝ) (u i) x ≠ 0 := by
    cases i
    · rw [hu₀]
      exact affineCollarCoordinate_regular _ _ one_ne_zero hx
    · rw [hu₁]
      exact affineCollarCoordinate_regular _ _ (by norm_num) hx
  obtain ⟨d, V, hmap, hd⟩ := exists_smoothBoundaryDepth_in_Ioo
    (fun i ↦ isCompact_collarZeroSection (c i) (hsource i)) hU hCU
    (hdisj.mono (hUtarget false) (hUtarget true))
    (fun i ↦ (hu i).mono (hUtarget i)) hlevel
    (fun i x hx ↦ hregular i x (hUtarget i hx)) hbetween
  refine ⟨d, V, hmap, fun i ↦ ?_⟩
  obtain ⟨hopen, hCV, hVU, he, hl, hr⟩ := hd i
  exact ⟨hopen, fun w ↦ hCV (mem_range_self w), hVU.trans (hUtarget i), he,
    fun w ↦ hl (mem_range_self w), hr⟩

/-- Given two smooth collars `c false`, `c true` with disjoint targets whose sources contain the
zero section, there exists a smooth depth function agreeing near `c false (·, 0)` with
`((c false).symm ·).2` and near `c true (·, 0)` with `1 - ((c true).symm ·).2`, with nonzero
differential on those neighborhoods (for the side annuli associated with the external circle in
Paper X, §2.4, lines 868–875). -/
theorem exists_preferredTransition_smoothBoundaryDepth_of_collars
    (c : Bool → CylinderCollar)
    (hsource : ∀ i (w : Circle), (w, (0 : ℝ)) ∈ (c i).source)
    (hdisj : Disjoint (c false).target (c true).target) :
    ∃ (d : CylinderDepth) (V : Bool → Set Cylinder),
      ∀ i, IsOpen (V i) ∧ (∀ w : Circle, c i (w, 0) ∈ V i) ∧ V i ⊆ (c i).target ∧
        EqOn d (fun x ↦ if i then 1 - ((c i).symm x).2 else ((c i).symm x).2) (V i) ∧
        (∀ w : Circle, d (c i (w, 0)) = if i then 1 else 0) ∧
        ∀ x ∈ V i, mfderiv CylinderModel 𝓘(ℝ) d x ≠ 0 := by
  obtain ⟨d, V, -, hV⟩ := exists_smoothBoundaryDepth_of_collars_in_Ioo c hsource hdisj
    (fun i ↦ (c i).open_target) (fun _ ↦ Subset.rfl)
    (fun i ↦ collarZeroSection_subset (c i) (hsource i))
    (S := ∅) (fun _ _ hx _ ↦ hx.elim)
  exact ⟨d, V, hV⟩

/-- Given two inward smooth collars `c false`, `c true` with disjoint targets whose zero sections
form `frontier K`, there exists a smooth depth function with values `0` and `1` on the respective
boundary circles, values in `(0, 1)` on `interior K`, and nonzero differential on open
neighborhoods of both circles (for the side annuli associated with the external circle in Paper X,
§2.4, lines 868–875). -/
theorem exists_preferredTransition_smoothBoundaryDepth_onInterior
    {K : Set Cylinder} (c : Bool → CylinderCollar)
    (hsource : ∀ i (w : Circle), (w, (0 : ℝ)) ∈ (c i).source)
    (hdisj : Disjoint (c false).target (c true).target)
    (hfrontier : frontier K = range (fun w : Circle ↦ c false (w, 0)) ∪
      range (fun w : Circle ↦ c true (w, 0)))
    (hside : ∀ i x, x ∈ (c i).target → (x ∈ K ↔ 0 ≤ ((c i).symm x).2)) :
    ∃ (d : CylinderDepth) (V : Bool → Set Cylinder),
      MapsTo d (interior K) (Ioo 0 1) ∧
      ∀ i, IsOpen (V i) ∧ (∀ w : Circle, c i (w, 0) ∈ V i) ∧ V i ⊆ (c i).target ∧
        EqOn d (fun x ↦ if i then 1 - ((c i).symm x).2 else ((c i).symm x).2) (V i) ∧
        (∀ w : Circle, d (c i (w, 0)) = if i then 1 else 0) ∧
        ∀ x ∈ V i, mfderiv CylinderModel 𝓘(ℝ) d x ≠ 0 := by
  let t (i : Bool) (x : Cylinder) := ((c i).symm x).2
  let U (i : Bool) := (c i).target ∩ t i ⁻¹' Ioo (-(1 / 4) : ℝ) (1 / 4)
  have hU (i : Bool) : IsOpen (U i) := by
    have ht : ContinuousOn (t i) (c i).target :=
      continuous_snd.comp_continuousOn (c i).contMDiffOn_invFun.continuousOn
    exact ht.isOpen_inter_preimage (c i).open_target isOpen_Ioo
  have hCU (i : Bool) : collarZeroSection (c i) ⊆ U i := by
    intro x hx
    have ht := collarZeroSection_subset (c i) (hsource i) hx
    have hz : t i x = 0 := (mem_collarZeroSection_iff (c i) (hsource i) ht).mp hx
    refine ⟨ht, ?_⟩
    change t i x ∈ Ioo _ _
    rw [hz]
    constructor <;> norm_num
  apply exists_smoothBoundaryDepth_of_collars_in_Ioo c hsource hdisj hU
    (fun _ ↦ inter_subset_left) hCU
  intro i x hx hU'
  have hnonneg : 0 ≤ t i x := (hside i x hU'.1).mp (interior_subset hx)
  have hne : t i x ≠ 0 := by
    intro hzero
    have hb := (mem_collarZeroSection_iff (c i) (hsource i) hU'.1).mpr hzero
    apply (disjoint_left.mp disjoint_interior_frontier hx : x ∉ frontier K)
    rw [hfrontier]
    cases i
    · exact Or.inl hb
    · exact Or.inr hb
  have hpos : 0 < t i x := lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hupper : t i x < 1 / 4 := hU'.2.2
  change (if i then 1 - t i x else t i x) ∈ Ioo 0 1
  cases i <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith

/-- Given two inward smooth collars `c false`, `c true` with disjoint targets whose zero sections
cover `frontier K`, there exists a smooth defining function whose nonpositive sublevel is `K` and
whose zero level is the union of the two zero sections, agreeing near each zero section with minus
the inward coordinate and having nonzero differential there (for the side annuli associated with
the external circle in Paper X, §2.4, lines 868–875). -/
theorem exists_preferredTransition_regularSublevel_of_collars
    {K : Set Cylinder} (c : Bool → CylinderCollar)
    (hsource : ∀ i (w : Circle), (w, (0 : ℝ)) ∈ (c i).source)
    (hdisj : Disjoint (c false).target (c true).target)
    (hfrontier : frontier K ⊆ range (fun w : Circle ↦ c false (w, 0)) ∪
      range (fun w : Circle ↦ c true (w, 0)))
    (hside : ∀ i x, x ∈ (c i).target → (x ∈ K ↔ 0 ≤ ((c i).symm x).2)) :
    ∃ (d : CylinderDepth) (V : Bool → Set Cylinder),
      K = d ⁻¹' Iic 0 ∧ d ⁻¹' {0} =
        range (fun w : Circle ↦ c false (w, 0)) ∪ range (fun w : Circle ↦ c true (w, 0)) ∧
      ∀ i, IsOpen (V i) ∧ (∀ w : Circle, c i (w, 0) ∈ V i) ∧ V i ⊆ (c i).target ∧
        EqOn d (fun x ↦ -((c i).symm x).2) (V i) ∧
        ∀ x ∈ V i, mfderiv CylinderModel 𝓘(ℝ) d x ≠ 0 := by
  let u (i : Bool) (x : Cylinder) := -((c i).symm x).2
  have hu (i : Bool) : u i = fun x ↦ 0 + (-1) * ((c i).symm x).2 := by
    funext x
    simp [u]
  obtain ⟨d, V, hK, hz, hV⟩ := exists_preferredTransition_regularSublevel
    (fun i ↦ isCompact_collarZeroSection (c i) (hsource i))
    (fun i ↦ (c i).open_target) (fun i ↦ collarZeroSection_subset (c i) (hsource i))
    hdisj hfrontier
    (u := u) (fun i ↦ hu i ▸ affineCollarCoordinate_smooth (c i) 0 (-1))
    (fun i x hx ↦ by
      simpa only [u, neg_eq_zero] using (mem_collarZeroSection_iff (c i) (hsource i) hx).symm)
    (fun i x hx ↦ by simpa only [u, neg_nonpos] using hside i x hx)
    (fun i x hx ↦ hu i ▸ affineCollarCoordinate_regular (c i) 0 (by norm_num) hx)
  refine ⟨d, V, hK, hz, fun i ↦ ?_⟩
  obtain ⟨hopen, hCV, hVU, he, hr⟩ := hV i
  exact ⟨hopen, fun w ↦ hCV (mem_range_self w), hVU, he, hr⟩

end ExoticS4.KnotBar.Satellite
