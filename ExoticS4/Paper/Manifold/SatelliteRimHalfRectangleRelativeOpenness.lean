import ExoticS4.Paper.Manifold.SatelliteRimHalfRectanglePasting
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Relative openness at the zero face of a half rectangle

Given a smooth local diffeomorphism fixing the zero face and preserving the strict depth
sign on one half-rectangle, its normal derivative is positive at each point in the interior
of the zero face. Its local inverse then preserves the corresponding half-plane near those
points. The resulting relative openness criterion supports the collar constructions for the
boundary marking (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/

open TauCeti Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Plane := ℝ × ℝ
private abbrev Flat := 𝓘(ℝ, Plane)

private theorem open_image_relative {T : Plane → Plane} {U L K : Set Plane}
    (hU : IsOpen U)
    (hT : ∀ p ∈ U ∩ L, IsLocalDiffeomorphAt Flat Flat ∞ T p)
    (hside : ∀ p ∈ U ∩ L, ∀ᶠ z in 𝓝 p, T z ∈ K → z ∈ L) :
    IsOpen ((Subtype.val : K → Plane) ⁻¹' (T '' (U ∩ L))) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro q ⟨p, hp, he⟩
  let h := hT p hp
  let J := h.localInverse
  have heq : T p = q.val := he
  have hJp : J q.val = p := by
    rw [← heq]
    exact h.localInverse_left_inv h.localInverse_mem_target
  have hJq : q.val ∈ J.source := heq ▸ h.localInverse_mem_source
  have hJc : ContinuousAt J q.val :=
    (J.contMDiffOn_toFun.continuousOn).continuousAt (J.open_source.mem_nhds hJq)
  have hc : ContinuousAt (fun z : K ↦ J z.val) q := hJc.comp continuous_subtypeVal.continuousAt
  have hside' : ∀ᶠ z : K in 𝓝 q, T (J z.val) ∈ K → J z.val ∈ L :=
    hc.eventually (hJp.symm ▸ hside p hp)
  have hU' : ∀ᶠ z : K in 𝓝 q, J z.val ∈ U :=
    hc.preimage_mem_nhds (hJp.symm ▸ hU.mem_nhds hp.1)
  have hJ' : ∀ᶠ z : K in 𝓝 q, z.val ∈ J.source :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds (J.open_source.mem_nhds hJq)
  filter_upwards [hside', hU', hJ'] with z hs hz hj
  have hr : T (J z.val) = z.val := h.localInverse_right_inv hj
  exact ⟨J z.val, ⟨hz, hs (hr.symm ▸ z.property)⟩, hr⟩

private theorem normal_signs_near_zero {T : Plane → Plane} {x : ℝ}
    (hT : ContDiffAt ℝ ∞ T (x, 0))
    (hzero : ∀ᶠ y in 𝓝 x, (T (y, 0)).2 = 0)
    (hnormal : 0 < ((fderiv ℝ T (x, 0)) (0, 1)).2) :
    ∀ᶠ q in 𝓝 (x, (0 : ℝ)), ((T q).2 ≤ 0 ↔ q.2 ≤ 0) ∧ (0 ≤ (T q).2 ↔ 0 ≤ q.2) := by
  have hc := ((hT.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := ((0, 1) : Plane)))).snd
  have hp : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), 0 < ((fderiv ℝ T q) (0, 1)).2 :=
    hc.preimage_mem_nhds (Ioi_mem_nhds hnormal)
  obtain ⟨r, hr, hbox⟩ := Metric.mem_nhds_iff.mp
    ((hT.eventually_differentiableAt (by simp)).and hp)
  have hzero' : ∀ᶠ q : Plane in 𝓝 (x, (0 : ℝ)), (T (q.1, 0)).2 = 0 :=
    (continuous_fst.continuousAt : ContinuousAt (fun q : Plane ↦ q.1) (x, 0)).eventually hzero
  filter_upwards [Metric.ball_mem_nhds (x, (0 : ℝ)) hr, hzero'] with q hq hz
  have hq' := hq
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hq'
  have hb (t : ℝ) (ht : t ∈ Ioo (-r) r) : (q.1, t) ∈ Metric.ball (x, (0 : ℝ)) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    exact ⟨hq'.1, abs_lt.mpr ht⟩
  have hm : StrictMonoOn (fun t ↦ (T (q.1, t)).2) (Ioo (-r) r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-r) r)
    · intro t ht
      have hm := (hbox (hb t ht)).1.continuousAt.snd
      exact (hm.comp (continuousAt_const.prodMk continuousAt_id :
        ContinuousAt (fun d : ℝ ↦ (q.1, d)) t)).continuousWithinAt
    intro t ht
    rw [interior_Ioo] at ht
    have hd := hbox (hb t ht)
    have hline : HasDerivAt (fun t : ℝ ↦ (q.1, t)) ((0, 1) : Plane) t :=
      (hasDerivAt_const t q.1).prodMk (hasDerivAt_id t)
    have hD : HasDerivAt (fun d ↦ T (q.1, d)) ((fderiv ℝ T (q.1, t)) (0, 1)) t :=
      hd.1.hasFDerivAt.comp_hasDerivAt t hline
    have hD' : HasDerivAt (fun d ↦ (T (q.1, d)).2) ((fderiv ℝ T (q.1, t)) (0, 1)).2 t := hD.snd
    rw [hD'.deriv]
    exact hd.2
  have ht := abs_lt.mp hq'.2
  have h0 : 0 ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have he : T (q.1, q.2) = T q := by cases q; rfl
  have hn := hm.le_iff_le ht h0
  have hp' := hm.le_iff_le h0 ht
  change (T (q.1, q.2)).2 ≤ (T (q.1, 0)).2 ↔ q.2 ≤ 0 at hn
  change (T (q.1, 0)).2 ≤ (T (q.1, q.2)).2 ↔ 0 ≤ q.2 at hp'
  rw [he, hz] at hn hp'
  exact ⟨hn, hp'⟩

private theorem positive_normal_of_signed_half {T : Plane → Plane} {x : ℝ}
    (hT : IsLocalDiffeomorphAt Flat Flat ∞ T (x, 0))
    (hzero : ∀ᶠ y in 𝓝 x, T (y, 0) = (y, 0))
    (hside : (∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), (T (x, t)).2 < 0) ∨
      (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < (T (x, t)).2)) :
    0 < ((fderiv ℝ T (x, 0)) (0, 1)).2 := by
  let D := fderiv ℝ T (x, 0)
  have hD : HasFDerivAt T D (x, 0) :=
    (hT.contMDiffAt.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun y : ℝ ↦ (y, (0 : ℝ))) ((1, 0) : Plane) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x 0)
  have htline : HasDerivAt (fun y : ℝ ↦ T (y, 0)) (D (1, 0)) x :=
    hD.comp_hasDerivAt x hline
  have haxis : D (1, 0) = (1, 0) := htline.unique
    (hline.congr_of_eventuallyEq hzero)
  have hi := (hT.isInvertible_mfderiv (by simp)).injective
  rw [mfderiv_eq_fderiv] at hi
  change Function.Injective D at hi
  have hne : (D (0, 1)).2 ≠ 0 := by
    intro hz
    have he : D (0, 1) = D ((D (0, 1)).1 • (1, 0)) := by
      rw [map_smul, haxis]
      exact Prod.ext (by simp) (by simpa using hz)
    have hh := congrArg Prod.snd (hi he)
    simp at hh
  have hv : HasDerivAt (fun t : ℝ ↦ T (x, t)) (D (0, 1)) 0 :=
    hD.comp_hasDerivAt 0 ((hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0))
  let f (t : ℝ) := (T (x, t)).2
  have hd : HasDerivAt f (D (0, 1)).2 0 := hv.snd
  have hf₀ : f 0 = 0 := congrArg Prod.snd hzero.self_of_nhds
  have hn : 0 ≤ (D (0, 1)).2 := by
    rcases hside with hneg | hpos
    · apply ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 0))
      filter_upwards [hneg, self_mem_nhdsWithin] with t ht ht'
      change f t < 0 at ht
      rw [slope_def_field, hf₀]
      simp only [sub_zero]
      exact (div_pos_of_neg_of_neg ht ht').le
    · apply ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
      filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht'
      change 0 < f t at ht
      rw [slope_def_field, hf₀]
      simp only [sub_zero]
      exact (div_pos ht ht').le
  exact lt_of_le_of_ne hn hne.symm

/-- Given a smooth local diffeomorphism at each point of the lower relative interior, fixing
the zero face and strictly preserving negative depth, and a negative lower endpoint, the
lower half-open rectangle has relatively open image in the nonpositive half-plane (X, §2.2,
lines 652–656, and §2.4, lines 864–883). -/
theorem lowerRimRelativeInterior_open {T : Plane → Plane} {a b l : ℝ} (hl : l < 0)
    (hT : ∀ q ∈ lowerRimRelativeInterior a b l, IsLocalDiffeomorphAt Flat Flat ∞ T q.val)
    (hzero : ∀ q : ClosedRimRectangle a b l 0, q.val.2 = 0 → T q.val = q.val)
    (hneg : ∀ q : ClosedRimRectangle a b l 0, q.val.2 < 0 → (T q.val).2 < 0) :
    IsOpen ((Subtype.val : NonpositiveRimPlane → Plane) ⁻¹'
      ((fun q : ClosedRimRectangle a b l 0 ↦ T q.val) '' lowerRimRelativeInterior a b l)) := by
  let U := Ioo a b ×ˢ Ioi l
  let Z := NonpositiveRimPlane
  have himage : ((fun q : ClosedRimRectangle a b l 0 ↦ T q.val) '' lowerRimRelativeInterior a b l) =
      T '' (U ∩ Z) := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.val, ⟨hq, q.property.2.2⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, Ioo_subset_Icc_self hq.1.1, hq.1.2.le, hq.2⟩, hq.1, rfl⟩
  rw [himage]
  have hlocal (p : Plane) (hp : p ∈ U ∩ Z) : IsLocalDiffeomorphAt Flat Flat ∞ T p :=
    hT ⟨p, Ioo_subset_Icc_self hp.1.1, hp.1.2.le, hp.2⟩ hp.1
  apply open_image_relative (isOpen_Ioo.prod isOpen_Ioi) hlocal
  rintro ⟨x, t⟩ hp
  rcases lt_or_eq_of_le (show t ≤ 0 from hp.2) with hn | ht₀
  · have hh : ∀ᶠ z : Plane in 𝓝 (x, t), z.2 ∈ Iio (0 : ℝ) :=
      continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hn)
    exact hh.mono fun z hz _ ↦ (show z.2 < 0 from hz).le
  · subst t
    have hx : ∀ᶠ y in 𝓝 x, y ∈ Ioo a b := isOpen_Ioo.mem_nhds hp.1.1
    have hz : ∀ᶠ y in 𝓝 x, T (y, 0) = (y, 0) :=
      hx.mono fun y hy ↦ hzero ⟨(y, 0), Ioo_subset_Icc_self hy, hl.le, le_rfl⟩ rfl
    have hs : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), (T (x, t)).2 < 0 := by
      have hh : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioi l := Ioi_mem_nhds hl
      filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
      have ht₀ : t < 0 := ht'
      exact hneg ⟨(x, t), Ioo_subset_Icc_self hp.1.1, (show l < t from ht).le, ht₀.le⟩ ht₀
    have hloc := hlocal (x, 0) hp
    have hh := normal_signs_near_zero hloc.contMDiffAt.contDiffAt
      (hz.mono fun _ hy ↦ congrArg Prod.snd hy) (positive_normal_of_signed_half hloc hz (Or.inl hs))
    exact hh.mono fun _ h hK ↦ h.1.mp hK

/-- Given a smooth local diffeomorphism at each point of the upper relative interior, fixing
the zero face and strictly preserving positive depth, and a positive upper endpoint, the
upper half-open rectangle has relatively open image in the nonnegative half-plane (X, §2.2,
lines 652–656, and §2.4, lines 864–883). -/
theorem upperRimRelativeInterior_open {T : Plane → Plane} {a b u : ℝ} (hu : 0 < u)
    (hT : ∀ q ∈ upperRimRelativeInterior a b u, IsLocalDiffeomorphAt Flat Flat ∞ T q.val)
    (hzero : ∀ q : ClosedRimRectangle a b 0 u, q.val.2 = 0 → T q.val = q.val)
    (hpos : ∀ q : ClosedRimRectangle a b 0 u, 0 < q.val.2 → 0 < (T q.val).2) :
    IsOpen ((Subtype.val : NonnegativeRimPlane → Plane) ⁻¹'
      ((fun q : ClosedRimRectangle a b 0 u ↦ T q.val) '' upperRimRelativeInterior a b u)) := by
  let U := Ioo a b ×ˢ Iio u
  let Z := NonnegativeRimPlane
  have himage : ((fun q : ClosedRimRectangle a b 0 u ↦ T q.val) '' upperRimRelativeInterior a b u) =
      T '' (U ∩ Z) := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.val, ⟨hq, q.property.2.1⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, Ioo_subset_Icc_self hq.1.1, hq.2, hq.1.2.le⟩, hq.1, rfl⟩
  rw [himage]
  have hlocal (p : Plane) (hp : p ∈ U ∩ Z) : IsLocalDiffeomorphAt Flat Flat ∞ T p :=
    hT ⟨p, Ioo_subset_Icc_self hp.1.1, hp.2, hp.1.2.le⟩ hp.1
  apply open_image_relative (isOpen_Ioo.prod isOpen_Iio) hlocal
  rintro ⟨x, t⟩ hp
  rcases eq_or_lt_of_le (show 0 ≤ t from hp.2) with hzt | hp'
  · subst t
    have hx : ∀ᶠ y in 𝓝 x, y ∈ Ioo a b := isOpen_Ioo.mem_nhds hp.1.1
    have hz : ∀ᶠ y in 𝓝 x, T (y, 0) = (y, 0) :=
      hx.mono fun y hy ↦ hzero ⟨(y, 0), Ioo_subset_Icc_self hy, le_rfl, hu.le⟩ rfl
    have hs : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < (T (x, t)).2 := by
      have hh : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Iio u := Iio_mem_nhds hu
      filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
      have ht₀ : 0 < t := ht'
      exact hpos ⟨(x, t), Ioo_subset_Icc_self hp.1.1, ht₀.le, (show t < u from ht).le⟩ ht₀
    have hloc := hlocal (x, 0) hp
    have hh := normal_signs_near_zero hloc.contMDiffAt.contDiffAt
      (hz.mono fun _ hy ↦ congrArg Prod.snd hy) (positive_normal_of_signed_half hloc hz (Or.inr hs))
    exact hh.mono fun _ h hK ↦ h.2.mp hK
  · have hh : ∀ᶠ z : Plane in 𝓝 (x, t), z.2 ∈ Ioi (0 : ℝ) :=
      continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp')
    exact hh.mono fun z hz _ ↦ (show 0 < z.2 from hz).le

/-- Given embeddings on both closed half-rectangles, smooth local diffeomorphism extensions
on their relative interiors, a fixed zero face, strict depth sign preservation and a depth
interval straddling zero, construct the pair of half-rectangle embeddings with relatively
open images (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
def RimHalfRectangleEmbeddings.ofLocalDiffeomorphisms {a b l u : ℝ} (hl : l < 0) (hu : 0 < u)
    (L U : Plane → Plane)
    (hL : IsEmbedding (fun q : ClosedRimRectangle a b l 0 ↦ L q.val))
    (hU : IsEmbedding (fun q : ClosedRimRectangle a b 0 u ↦ U q.val))
    (hLs : ∀ q ∈ lowerRimRelativeInterior a b l, IsLocalDiffeomorphAt Flat Flat ∞ L q.val)
    (hUs : ∀ q ∈ upperRimRelativeInterior a b u, IsLocalDiffeomorphAt Flat Flat ∞ U q.val)
    (hLneg : ∀ q : ClosedRimRectangle a b l 0, q.val.2 < 0 → (L q.val).2 < 0)
    (hUpos : ∀ q : ClosedRimRectangle a b 0 u, 0 < q.val.2 → 0 < (U q.val).2)
    (hLzero : ∀ q : ClosedRimRectangle a b l 0, q.val.2 = 0 → L q.val = q.val)
    (hUzero : ∀ q : ClosedRimRectangle a b 0 u, q.val.2 = 0 → U q.val = q.val) :
    RimHalfRectangleEmbeddings a b l u where
  lower := fun q ↦ L q.val
  upper := fun q ↦ U q.val
  lower_embedding := hL
  upper_embedding := hU
  lower_negative := hLneg
  upper_positive := hUpos
  lower_zero := hLzero
  upper_zero := hUzero
  lower_open := lowerRimRelativeInterior_open hl hLs hLzero hLneg
  upper_open := upperRimRelativeInterior_open hu hUs hUzero hUpos

end ExoticS4.KnotBar.SignedDepth
