import ExoticS4.Paper.Manifold.FourPlatCrossingZeroCircle

/-!
# Access from the outside marking at height zero

In the crossing model of Paper X, §3.1, Figure 4 and lines 947–955, the outside marking
`crossingMark false` lies at height zero. It is joined to any point of the open upper half-plane
outside the closed crossing disk by a path at height zero. The path avoids the four real strand
punctures and the crossing circle. The maps `overlapProjectionZero` and `zeroToRoundHalf` carry it
to the common punctured plane and then to either round half. The presentation conventions are
given in Paper X, §3.2, lines 1034–1039.
-/

open Set TauCeti
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private theorem one_lt_norm_of_sq {z : ℂ} (h : 1 < z.re ^ 2 + z.im ^ 2) : 1 < ‖z‖ := by
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  by_contra! hz
  nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)]

private theorem upper_outside_of {z : ℂ} (him : 0 < z.im) (h : 1 < (z.re + 1) ^ 2 + z.im ^ 2) :
    0 < z.im ∧ 1 < ‖z + 1‖ :=
  ⟨him, one_lt_norm_of_sq (by simpa using h)⟩

/-- The straight segment from `a` to `b` in the plane. -/
private def planeSegment (a b : ℂ) : Path a b where
  toFun t := a + ((t : ℝ) : ℂ) * (b - a)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private theorem planeSegment_re (a b : ℂ) (t : I) :
    (planeSegment a b t).re = a.re + (t : ℝ) * (b.re - a.re) := by
  change (a + ((t : ℝ) : ℂ) * (b - a)).re = _
  simp

private theorem planeSegment_im (a b : ℂ) (t : I) :
    (planeSegment a b t).im = a.im + (t : ℝ) * (b.im - a.im) := by
  change (a + ((t : ℝ) : ℂ) * (b - a)).im = _
  simp

private theorem trans_forall {X : Type*} [TopologicalSpace X] {x y z : X} {P : X → Prop}
    (p : Path x y) (q : Path y z) (hp : ∀ t, P (p t)) (hq : ∀ t, P (q t)) :
    ∀ t, P (p.trans q t) := by
  intro t
  have ht : (p.trans q) t ∈ range (p.trans q) := mem_range_self t
  rw [Path.trans_range] at ht
  rcases ht with ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [← hu]; exact hp u
  · rw [← hu]; exact hq u

/-- A planar path from `R • Complex.I - 1` to any point `w` of the open upper half-plane outside the
closed unit disk about `-1` (X, lines 947–955). It follows the line `Re = -1` to the height
`H = max 1 (Im w) + 1`, then goes horizontally to `Re w + H * I` and down to `w`. -/
theorem exists_outsideMarkPath {R : ℝ} (hR : 1 < R) {w : ℂ} (hw : 0 < w.im)
    (hn : 1 < ‖w + 1‖) :
    ∃ p : Path (R • Complex.I - 1) w, ∀ t, 0 < (p t).im ∧ 1 < ‖p t + 1‖ := by
  set H : ℝ := max 1 w.im + 1 with hH
  have hH1 : 1 < H := by have := le_max_left 1 w.im; linarith
  have hHw : w.im < H := by have := le_max_right 1 w.im; linarith
  have hwsq : 1 < (w.re + 1) ^ 2 + w.im ^ 2 := by
    have h2 : ‖w + 1‖ ^ 2 = (w.re + 1) ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    nlinarith [norm_nonneg (w + 1)]
  let A : ℂ := R • Complex.I - 1
  let B : ℂ := -1 + (H : ℂ) * Complex.I
  let C : ℂ := (w.re : ℂ) + (H : ℂ) * Complex.I
  have hAre : A.re = -1 := by simp [A]
  have hAim : A.im = R := by simp [A]
  have hBre : B.re = -1 := by simp [B]
  have hBim : B.im = H := by simp [B]
  have hCre : C.re = w.re := by simp [C]
  have hCim : C.im = H := by simp [C]
  refine ⟨((planeSegment A B).trans (planeSegment B C)).trans (planeSegment C w), ?_⟩
  refine trans_forall (P := fun z : ℂ ↦ 0 < z.im ∧ 1 < ‖z + 1‖) _ _
    (trans_forall (P := fun z : ℂ ↦ 0 < z.im ∧ 1 < ‖z + 1‖) (planeSegment A B) (planeSegment B C)
      (fun t ↦ ?_) (fun t ↦ ?_)) (fun t ↦ ?_)
  all_goals
    have h0 : 0 ≤ (t : ℝ) := t.property.1
    have h1 : (t : ℝ) ≤ 1 := t.property.2
    apply upper_outside_of
  all_goals
    have hR1 : 1 < R + (t : ℝ) * (H - R) := by
      rcases eq_or_lt_of_le h0 with ht | ht
      · rw [← ht]; linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr hR).le]
    have hy : w.im ≤ H + (t : ℝ) * (w.im - H) := by nlinarith
  · rw [planeSegment_im, hAim, hBim]
    linarith
  · rw [planeSegment_re, planeSegment_im, hAre, hBre, hAim, hBim]
    nlinarith
  · rw [planeSegment_im, hBim, hCim]
    linarith
  · rw [planeSegment_re, planeSegment_im, hBre, hCre, hBim, hCim]
    nlinarith [sq_nonneg ((-1 : ℝ) + (t : ℝ) * (w.re - -1) + 1)]
  · rw [planeSegment_im, hCim]
    linarith
  · rw [planeSegment_re, planeSegment_im, hCre, hCim]
    nlinarith [sq_nonneg (w.re + (t : ℝ) * (w.re - w.re) + 1),
      mul_nonneg (sub_nonneg.mpr hy) (by linarith : (0 : ℝ) ≤ H + (t : ℝ) * (w.im - H) + w.im)]

private theorem zero_mem_chart {w : ℂ} (hw : 0 < w.im) (hn : 1 < ‖w + 1‖) :
    (w, (0 : ℝ)) ∈ ChartLinkComplement := by
  rintro (⟨z, hz⟩ | ⟨z, hz⟩)
  · have hs : w ∈ strandSlice (⟨0, by norm_num⟩ : Height).val := ⟨z, hz⟩
    rw [strandSlice_eq] at hs
    rcases hs with he | he | he | he <;> rw [he] at hw <;> simp at hw
  · have he : (z : ℂ) - 1 = w := congrArg Prod.fst hz
    have : ‖w + 1‖ = 1 := by rw [← he, sub_add_cancel, Circle.norm_coe]
    exact hn.ne' this

/-- The point of `crossingOverlap` at height zero with plane coordinate `w`, for `w` in the upper
half-plane outside the closed unit disk about `-1` (X, lines 947–955). -/
def zeroOutsidePoint (w : ℂ) (hw : 0 < w.im) (hn : 1 < ‖w + 1‖) : crossingOverlap :=
  ⟨⟨(w, (0 : ℝ)), zero_mem_chart hw hn⟩, by
    change |(0 : ℝ)| < 1 / 12 ∧ ‖w + 1‖ ≠ 1
    exact ⟨by norm_num, hn.ne'⟩⟩

/-- The lift of the planar path of `exists_outsideMarkPath` to the height-zero part of
`crossingOverlap`, starting at the outside marking and ending at height zero over `w`
(X, lines 947–955). -/
theorem exists_outsideCrossingMarkPath {w : ℂ} (hw : 0 < w.im) (hn : 1 < ‖w + 1‖) :
    ∃ n : Path outsideCrossingMark (zeroOutsidePoint w hw hn),
      ∀ t, ∃ (v : ℂ) (hv : 0 < v.im) (hm : 1 < ‖v + 1‖), n t = zeroOutsidePoint v hv hm := by
  obtain ⟨p, hp⟩ := exists_outsideMarkPath (R := 13 / 12) (by norm_num) hw hn
  let n : Path (zeroOutsidePoint (p 0) (hp 0).1 (hp 0).2)
      (zeroOutsidePoint (p 1) (hp 1).1 (hp 1).2) := {
    toFun t := zeroOutsidePoint (p t) (hp t).1 (hp t).2
    continuous_toFun :=
      ((p.continuous.prodMk continuous_const).subtype_mk _).subtype_mk _
    source' := rfl
    target' := rfl }
  have h0 : zeroOutsidePoint (p 0) (hp 0).1 (hp 0).2 = outsideCrossingMark := by
    rw [← Subtype.val_inj, outsideCrossingMark_val]
    apply Subtype.ext
    change (p 0, (0 : ℝ)) = ((13 / 12 : ℝ) • Complex.I - 1, (0 : ℝ))
    rw [p.source]
  have h1 : zeroOutsidePoint (p 1) (hp 1).1 (hp 1).2 = zeroOutsidePoint w hw hn := by
    apply Subtype.ext
    apply Subtype.ext
    change (p 1, (0 : ℝ)) = (w, (0 : ℝ))
    rw [p.target]
  exact ⟨n.cast h0.symm h1.symm, fun t ↦ ⟨p t, (hp t).1, (hp t).2, rfl⟩⟩

/-- The projection of a height-zero overlap point to the common zero plane is its plane
coordinate (X, lines 947–955). -/
theorem overlapProjectionZero_zeroOutsidePoint (w : ℂ) (hw : 0 < w.im) (hn : 1 < ‖w + 1‖) :
    (overlapProjectionZero (zeroOutsidePoint w hw hn)).val = w := by
  let zeroHeight : Height := ⟨0, by norm_num⟩
  -- At height zero each piecewise affine change of radius is the identity.
  let slide (l r a x : ℝ) :=
    x + (a - a) * max 0 (min ((x - l) / (a - l)) ((r - x) / (r - a)))
  change ((slide (7 / 4) 2 (1 + outer zeroHeight) (slide 1 (7 / 4) (1 + inner zeroHeight)
    (slide (1 / 4) 1 (1 - inner zeroHeight) (slide (1 / 10) (1 / 4)
      (1 - outer zeroHeight) ‖w + 1‖)))) / ‖w + 1‖) • (w + 1) - 1 = w
  simp only [slide, sub_self, zero_mul, add_zero]
  rw [div_self (zero_lt_one.trans hn).ne', one_smul, add_sub_cancel_right]

/-- In the common zero plane, a path from the projection of the outside marking to the projection
of the height-zero point over `w`, in the upper half-plane and outside the closed unit disk about
`-1` throughout (X, lines 947–955). -/
theorem exists_zeroOutsideMarkPath {w : ℂ} (hw : 0 < w.im) (hn : 1 < ‖w + 1‖) :
    ∃ q : Path (overlapProjectionZero outsideCrossingMark)
        (overlapProjectionZero (zeroOutsidePoint w hw hn)),
      ∀ t, 0 < (q t).val.im ∧ 1 < ‖(q t).val + 1‖ := by
  obtain ⟨n, hn'⟩ := exists_outsideCrossingMarkPath hw hn
  refine ⟨n.map overlapProjectionZero.continuous, fun t ↦ ?_⟩
  obtain ⟨v, hv, hm, he⟩ := hn' t
  change 0 < (overlapProjectionZero (n t)).val.im ∧ 1 < ‖(overlapProjectionZero (n t)).val + 1‖
  rw [he, overlapProjectionZero_zeroOutsidePoint]
  exact ⟨hv, hm⟩

/-- The same path carried to the round half `b` by `zeroToRoundHalf`
(X, lines 947–955 and 1034–1039). -/
theorem exists_roundHalfOutsideMarkPath (b : Bool) {w : ℂ} (hw : 0 < w.im) (hn : 1 < ‖w + 1‖) :
    ∃ q : Path (zeroToRoundHalf b (overlapProjectionZero outsideCrossingMark))
        (zeroToRoundHalf b (overlapProjectionZero (zeroOutsidePoint w hw hn))),
      ∀ t, ∃ z : ZeroSlice, q t = zeroToRoundHalf b z ∧ 0 < z.val.im ∧ 1 < ‖z.val + 1‖ := by
  obtain ⟨q, hq⟩ := exists_zeroOutsideMarkPath hw hn
  exact ⟨q.map (zeroToRoundHalf b).continuous, fun t ↦ ⟨q t, rfl, hq t⟩⟩

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
