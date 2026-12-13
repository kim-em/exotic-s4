import ExoticS4.Paper.Manifold.SatellitePeriodicSmoothingCylinderDescent
import ExoticS4.Paper.Manifold.SatelliteRimRectangleHorizontalStraightening

/-!
# Embedding a periodic strip by a positive angle-depth Jacobian

On a compact depth interval, the deck law supplies arbitrarily large common
output angle intervals. Horizontal straightening on these rectangles gives
global injectivity of the lift. The integer deck law then descends this
injectivity to the cylinder (X, lines 652–656 and 864–883).
-/

open TauCeti Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Plane := ℝ × ℝ
private abbrev Flat := 𝓘(ℝ, Plane)
private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)

open private cylinderProjection_eq cylinderProjection_translate lift_add_int from
  ExoticS4.Paper.Manifold.SatellitePeriodicSmoothingCylinderDescent
open private local_of_jacobian from
  ExoticS4.Paper.Manifold.SatelliteNontriangularRectangleEmbedding

private theorem angular_integer_translate {S : Set ℝ} {T : Plane → Plane}
    (hdeck : ∀ x t, t ∈ S → T (x + 1, t) = T (x, t) + (1, 0))
    {t : ℝ} (ht : t ∈ S) (n : ℤ) :
    (T ((n : ℝ), t)).1 = (T (0, t)).1 + (n : ℝ) := by
  have he := congrArg Prod.fst (lift_add_int hdeck (0, t) ht n)
  simpa only [Prod.mk_add_mk, zero_add, add_zero, Prod.fst_add] using he

/-- Given a smooth unit-equivariant lift with positive angular partial and
Jacobian on a closed strip in its open domain, it is injective on the whole
real strip. Each pair of points lies in a finite rectangle where the output
angle can be used as horizontal coordinate.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem periodic_lift_injOn_closedStrip {S : Set ℝ} (hS : IsOpen S) {T : Plane → Plane}
    (hT : ContDiffOn ℝ ∞ T (Prod.snd ⁻¹' S))
    (hdeck : ∀ x t, t ∈ S → T (x + 1, t) = T (x, t) + (1, 0))
    {a b : ℝ} (hab : a < b) (hband : Icc a b ⊆ S)
    (hX : ∀ p : Plane, p.2 ∈ Icc a b → 0 < angularPartial T p)
    (hJ : ∀ p : Plane, p.2 ∈ Icc a b → 0 < jacobian (fderiv ℝ T p)) :
    InjOn T ((Prod.snd : Plane → ℝ) ⁻¹' Icc a b) := by
  intro p hp q hq he
  let f (t : ℝ) := (T (0, t)).1
  have hf : ContinuousOn f (Icc a b) :=
    hT.continuousOn.fst.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht ↦ hband ht)
  have hc := isCompact_Icc.image_of_continuousOn hf
  obtain ⟨l, hl⟩ := hc.bddBelow
  obtain ⟨u, hu⟩ := hc.bddAbove
  let y := (T p).1
  obtain ⟨n, hn⟩ := exists_nat_gt (|p.1| + |q.1| + |y| + |l| + |u| + 2)
  let r : ℝ := n
  have hr : 0 < r := by
    change |p.1| + |q.1| + |y| + |l| + |u| + 2 < r at hn
    linarith [abs_nonneg p.1, abs_nonneg q.1, abs_nonneg y, abs_nonneg l, abs_nonneg u]
  have hleft (t : ℝ) (ht : t ∈ Icc a b) : (T (-r, t)).1 < y - 1 := by
    have hh := angular_integer_translate hdeck (hband ht) (-(n : ℤ))
    rw [Int.cast_neg, Int.cast_natCast] at hh
    have he : (T (-r, t)).1 = f t - r := by simpa only [sub_eq_add_neg] using hh
    rw [he]
    have hfu : f t ≤ u := hu (mem_image_of_mem f ht)
    linarith [hfu, le_abs_self u, neg_abs_le y, abs_nonneg p.1, abs_nonneg q.1, abs_nonneg l]
  have hright (t : ℝ) (ht : t ∈ Icc a b) : y + 1 < (T (r, t)).1 := by
    have hh := angular_integer_translate hdeck (hband ht) (n : ℤ)
    rw [Int.cast_natCast] at hh
    change (T (r, t)).1 = f t + r at hh
    rw [hh]
    have hfl : l ≤ f t := hl (mem_image_of_mem f ht)
    linarith [hfl, neg_abs_le l, le_abs_self y, abs_nonneg p.1, abs_nonneg q.1, abs_nonneg u]
  have hR : Icc (-r) r ×ˢ Icc a b ⊆ (Prod.snd : Plane → ℝ) ⁻¹' S :=
    fun _ hz ↦ hband hz.2
  obtain ⟨_, P, _, _, _, _, hinv, _, hEmb⟩ :=
    exists_straightened_rectangle_embeddings (O := T) (N := T)
      (hS.preimage continuous_snd) hT hT (neg_lt_self hr) hab (by linarith : y - 1 < y + 1)
      hR hleft hright (fun z hz ↦ ⟨hX z hz.2, hX z hz.2⟩)
      (fun z hz ↦ ⟨hJ z hz.2, hJ z hz.2⟩) (fun _ _ _ ↦ rfl)
  let R : Set Plane := Icc (y - 1) (y + 1) ×ˢ Icc a b
  have hy : y ∈ Icc (y - 1) (y + 1) := ⟨by linarith, by linarith⟩
  let p' : R := ⟨(y, p.2), hy, hp⟩
  let q' : R := ⟨(y, q.2), hy, hq⟩
  have hpR : p ∈ Icc (-r) r ×ˢ Icc a b := by
    refine ⟨(abs_le.mp (le_of_lt ?_)), hp⟩
    linarith [abs_nonneg q.1, abs_nonneg y, abs_nonneg l, abs_nonneg u]
  have hqR : q ∈ Icc (-r) r ×ˢ Icc a b := by
    refine ⟨(abs_le.mp (le_of_lt ?_)), hq⟩
    linarith [abs_nonneg p.1, abs_nonneg y, abs_nonneg l, abs_nonneg u]
  have heq : (T q).1 = y := (congrArg Prod.fst he).symm
  have hPp : P p'.val = p := hinv p hpR hy
  have hPq : P q'.val = q := by
    have h := hinv q hqR (heq.symm ▸ hy)
    simpa only [q', heq] using h
  have hE := (hEmb T (by simp)).2.2.1
  have he' : p' = q' := hE.injective (hPp.symm ▸ hPq.symm ▸ he)
  exact hPp.symm.trans ((congrArg (fun z : R ↦ P z.val) he').trans hPq)

/-- Given a smooth unit-equivariant lift with positive angular partial and
Jacobian on a closed strip in its open domain, its cylinder descent embeds
the closed band, including both boundary circles, and openly embeds
the interior.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem periodic_cylinderDescent_embedding {S : Set ℝ} (hS : IsOpen S)
    {T : Plane → Plane} (hT : ContDiffOn ℝ ∞ T (Prod.snd ⁻¹' S))
    (hdeck : ∀ x t, t ∈ S → T (x + 1, t) = T (x, t) + (1, 0))
    {a b : ℝ} (hab : a < b) (hband : Icc a b ⊆ S)
    (hX : ∀ p : Plane, p.2 ∈ Icc a b → 0 < angularPartial T p)
    (hJ : ∀ p : Plane, p.2 ∈ Icc a b → 0 < jacobian (fderiv ℝ T p)) :
    InjOn (cylinderDescent T) ((Prod.snd : Cylinder → ℝ) ⁻¹' Icc a b) ∧
      IsClosedEmbedding
        (fun q : ((Prod.snd : Cylinder → ℝ) ⁻¹' Icc a b : Set Cylinder) ↦ cylinderDescent T q.val) ∧
      IsOpenEmbedding
        (fun q : (⟨(Prod.snd : Cylinder → ℝ) ⁻¹' Ioo a b,
            isOpen_Ioo.preimage continuous_snd⟩ : Opens Cylinder) ↦ cylinderDescent T q.val) := by
  let B : Set Cylinder := Prod.snd ⁻¹' Icc a b
  let U : Opens Cylinder := ⟨Prod.snd ⁻¹' Ioo a b, isOpen_Ioo.preimage continuous_snd⟩
  have hc : IsCompact B := by
    have he : B = (univ : Set Circle) ×ˢ Icc a b := by ext q; simp [B]
    rw [he]
    exact isCompact_univ.prod isCompact_Icc
  have hTi := periodic_lift_injOn_closedStrip hS hT hdeck hab hband hX hJ
  have hi : InjOn (cylinderDescent T) B := by
    intro x hx y hy he
    obtain ⟨p, rfl⟩ := cylinderProjection_surjective x
    obtain ⟨q, rfl⟩ := cylinderProjection_surjective y
    have hp : p.2 ∈ Icc a b := hx
    have hq : q.2 ∈ Icc a b := hy
    rw [cylinderDescent_projection hdeck p (hband hp),
      cylinderDescent_projection hdeck q (hband hq)] at he
    obtain ⟨n, hn⟩ := cylinderProjection_eq he
    let q' := q + ((n : ℝ), (0 : ℝ))
    have hq' : q'.2 ∈ Icc a b := by simpa only [q', Prod.snd_add, add_zero] using hq
    have hTq : T p = T q' := hn.trans (lift_add_int hdeck q (hband hq) n).symm
    rw [hTi hp hq' hTq]
    exact cylinderProjection_translate q n
  have : CompactSpace B := isCompact_iff_compactSpace.mp hc
  have hcont : Continuous fun q : B ↦ cylinderDescent T q.val :=
    continuousOn_iff_continuous_domRestrict.mp
      ((cylinderDescent_smoothOn hS hdeck hT).continuousOn.mono (preimage_mono hband))
  have hl (q : Cylinder) (hq : q ∈ B) :
      IsLocalDiffeomorphAt CylinderModel CylinderModel ∞ (cylinderDescent T) q := by
    obtain ⟨p, rfl⟩ := cylinderProjection_surjective q
    exact cylinderDescent_local hS hdeck p (hband hq)
      (local_of_jacobian (hS.preimage continuous_snd) hT (hband hq) (hJ p hq))
  have hU (q : U) : q.val ∈ B := Ioo_subset_Icc_self q.property
  have hloc : IsLocalDiffeomorph CylinderModel CylinderModel ∞
      (fun q : U ↦ cylinderDescent T q.val) := fun q ↦
    (isLocalDiffeomorph_subtype_val («I» := CylinderModel) (n := ∞) q).comp (hg := hl q (hU q))
  exact ⟨hi, hcont.isClosedEmbedding (fun p q h ↦ Subtype.ext (hi p.property q.property h)),
    IsOpenEmbedding.of_continuous_injective_isOpenMap hloc.contMDiff.continuous
      (fun p q h ↦ Subtype.ext (hi (hU p) (hU q) h)) hloc.isOpenMap⟩

end ExoticS4.KnotBar.SignedDepth
