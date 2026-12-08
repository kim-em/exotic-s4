import ExoticS4.Paper.Manifold.CompanionPhaseLoops
import Mathlib.Analysis.Convex.Contractible

/-!
# Localizing the companion's transverse angular contour

After lifting the angular coordinate to the interval from minus pi to pi,
each side of the transverse contour lies in a rectangle with one point
deleted from a boundary edge. Each such rectangle is star-convex. This
permits moving the turn onto the edge of a small transverse rectangle around
the core without changing its based class.
-/

open TauCeti Metric Set Topology
open scoped unitInterval Real

noncomputable section

namespace ExoticS4.KnotBar.Satellite.CompanionGeometricPresentation

private def Strip : Set (ℝ × ℝ) :=
  (Icc (-π) π ×ˢ Icc (0 : ℝ) 1) \ {(0, 0)}

private theorem strip_starConvex : StarConvex ℝ (0, 1) Strip := by
  intro y hy a b ha hb hab
  have hc : ((0, 1) : ℝ × ℝ) ∈ Icc (-π) π ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, ⟨zero_le_one, le_rfl⟩⟩
  refine ⟨((convex_Icc (-π) π).prod (convex_Icc (0 : ℝ) 1)) hc hy.1 ha hb hab, ?_⟩
  intro h
  have hval : a + b * y.2 = 0 := by
    simpa [smul_eq_mul] using congrArg Prod.snd (mem_singleton_iff.mp h)
  have ha0 : a = 0 := by
    linarith [mul_nonneg hb hy.1.2.1]
  have hb1 : b = 1 := by linarith
  apply hy.2
  simpa [ha0, hb1] using h

private instance strip_contractible : ContractibleSpace Strip :=
  strip_starConvex.contractibleSpace
    ⟨(0, 1), ⟨⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, ⟨zero_le_one, le_rfl⟩⟩, by simp⟩⟩

private abbrev Radius := Ioo (0 : ℝ) 1

private theorem phase_eq_one {θ : ℝ} (hθ : θ ∈ Icc (-π) π) (h : Circle.exp θ = 1) : θ = 0 := by
  have hh : Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    simpa only [Circle.coe_exp, Circle.coe_one] using congrArg (fun q : Circle ↦ (q : ℂ)) h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hh
  have hre : θ = (n : ℝ) * (2 * π) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hn
  have hn0 : n = 0 := by
    by_contra hnz
    rcases (lt_or_gt_of_ne hnz) with hneg | hpos
    · have h₁ : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      linarith [hθ.1, mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 2 * π),
        Real.pi_pos]
    · have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      linarith [hθ.2, mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 2 * π),
        Real.pi_pos]
  simpa [hn0] using hre

private def stripRadius (r : Radius) (q : Strip) : Radius :=
  ⟨(1 - q.val.2) * cliffordRadius.val + q.val.2 * r.val,
    (convex_Ioo (0 : ℝ) 1) cliffordRadius.property r.property
      (sub_nonneg.mpr q.property.1.2.2) q.property.1.2.1 (sub_add_cancel _ _)⟩

private theorem stripRadius_eq_iff (r : Radius) (hr : r ≠ cliffordRadius) (q : Strip) :
    stripRadius r q = cliffordRadius ↔ q.val.2 = 0 := by
  constructor
  · intro h
    have hg : q.val.2 * (r.val - cliffordRadius.val) = 0 := by
      have hh := congrArg Subtype.val h
      change (1 - q.val.2) * cliffordRadius.val + q.val.2 * r.val = cliffordRadius.val at hh
      linarith
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr fun he ↦ hr (Subtype.ext he))
  · intro h
    exact Subtype.ext (by simp [stripRadius, h])

private def stripIn (p : ℕ) (hp : Odd p) (r : Radius) (hr : r ≠ cliffordRadius) :
    C(Strip, CompanionComplement p hp) :=
  ⟨fun q ↦
    ⟨companionTransverseChart p hp (1, Circle.exp q.val.1, stripRadius r q), by
      intro hk
      have he := (companionTransverseChart_mem_knot_iff p hp 1
        (Circle.exp q.val.1, stripRadius r q)).mp hk
      exact q.property.2 (Prod.ext (phase_eq_one q.property.1.1 (congrArg Prod.fst he))
        ((stripRadius_eq_iff r hr q).mp (congrArg Prod.snd he)))⟩,
    ((continuous_subtypeVal.comp ((companionTransverseChart p hp).continuous.comp
      (continuous_const.prodMk ((Circle.exp.continuous.comp
        (continuous_fst.comp continuous_subtypeVal)).prodMk
        (by apply Continuous.subtype_mk; fun_prop))))).subtype_mk _)⟩

private def leftBank : Strip :=
  ⟨(-π, 0), ⟨⟨⟨le_rfl, by linarith [Real.pi_pos]⟩, ⟨le_rfl, zero_le_one⟩⟩, by
    simp [Real.pi_ne_zero]⟩⟩

private def rightBank : Strip :=
  ⟨(π, 0), ⟨⟨⟨by linarith [Real.pi_pos], le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, by
    simp [Real.pi_ne_zero]⟩⟩

private def linePoint (x y : ℝ × ℝ) (t : I) : ℝ × ℝ :=
  (1 - (t : ℝ)) • x + (t : ℝ) • y

private theorem linePoint_mem_rectangle (x y : Strip) (t : I) :
    linePoint x.val y.val t ∈ Icc (-π) π ×ˢ Icc (0 : ℝ) 1 :=
  ((convex_Icc (-π) π).prod (convex_Icc (0 : ℝ) 1)) x.property.1 y.property.1
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

private def line (x y : Strip) (h : ∀ t : I, linePoint x.val y.val t ≠ 0) : Path x y where
  toContinuousMap :=
    ⟨fun t ↦ ⟨linePoint x.val y.val t, ⟨linePoint_mem_rectangle x y t, fun hz ↦ h t hz⟩⟩,
      (by unfold linePoint; fun_prop : Continuous (linePoint x.val y.val)).subtype_mk _⟩
  source' := Subtype.ext (by simp [linePoint])
  target' := Subtype.ext (by simp [linePoint])

private theorem linePoint_ne_zero_of_fst_neg {x y : Strip} (hx : x.val.1 < 0)
    (hy : y.val.1 < 0) (t : I) : linePoint x.val y.val t ≠ 0 := by
  intro h
  have hz := congrArg Prod.fst h
  change (1 - (t : ℝ)) * x.val.1 + t.val * y.val.1 = 0 at hz
  have ha := sub_nonneg.mpr t.property.2
  nlinarith [mul_nonneg ha (sub_nonneg.mpr (le_max_left x.val.1 y.val.1)),
    mul_nonneg t.property.1 (sub_nonneg.mpr (le_max_right x.val.1 y.val.1)),
    max_lt hx hy]

private theorem linePoint_ne_zero_of_fst_pos {x y : Strip} (hx : 0 < x.val.1)
    (hy : 0 < y.val.1) (t : I) : linePoint x.val y.val t ≠ 0 := by
  intro h
  have hz := congrArg Prod.fst h
  change (1 - (t : ℝ)) * x.val.1 + t.val * y.val.1 = 0 at hz
  have ha := sub_nonneg.mpr t.property.2
  nlinarith [mul_nonneg ha (sub_nonneg.mpr (min_le_left x.val.1 y.val.1)),
    mul_nonneg t.property.1 (sub_nonneg.mpr (min_le_right x.val.1 y.val.1)),
    lt_min hx hy]

private theorem linePoint_ne_zero_of_snd_one {x y : Strip} (hx : x.val.2 = 1)
    (hy : y.val.2 = 1) (t : I) : linePoint x.val y.val t ≠ 0 := by
  intro h
  have hz := congrArg Prod.snd h
  change (1 - (t : ℝ)) * x.val.2 + t.val * y.val.2 = 0 at hz
  linarith [hx, hy, show (1 - (t : ℝ)) * x.val.2 = 1 - t.val by rw [hx, mul_one],
    show t.val * y.val.2 = t.val by rw [hy, mul_one]]

private def upperPoint (a : ℝ) (ha : a ∈ Icc (-π) π) : Strip :=
  ⟨(a, 1), ⟨⟨ha, ⟨zero_le_one, le_rfl⟩⟩, by simp⟩⟩

private def lowerPoint (a : ℝ) (ha : a ∈ Icc (-π) π) (hne : a ≠ 0) : Strip :=
  ⟨(a, 0), ⟨⟨ha, ⟨le_rfl, zero_le_one⟩⟩, by simpa using hne⟩⟩

private def liftTurn (δ : ℝ) (hδ : 0 < δ) (hπ : δ ≤ π) : Path leftBank rightBank :=
  let leftUp := upperPoint (-δ) ⟨neg_le_neg hπ, by linarith [Real.pi_pos]⟩
  let rightUp := upperPoint δ ⟨by linarith [Real.pi_pos], hπ⟩
  let leftDown := lowerPoint (-δ) ⟨neg_le_neg hπ, by linarith [Real.pi_pos]⟩
    (neg_ne_zero.mpr hδ.ne')
  let rightDown := lowerPoint δ ⟨by linarith [Real.pi_pos], hπ⟩ hδ.ne'
  (((line leftBank leftDown (linePoint_ne_zero_of_fst_neg (neg_neg_of_pos Real.pi_pos)
    (neg_neg_of_pos hδ))).trans
    (line leftDown leftUp (linePoint_ne_zero_of_fst_neg (neg_neg_of_pos hδ) (neg_neg_of_pos hδ)))).trans
    (line leftUp rightUp (linePoint_ne_zero_of_snd_one rfl rfl))).trans
    ((line rightUp rightDown (linePoint_ne_zero_of_fst_pos hδ hδ)).trans
      (line rightDown rightBank (linePoint_ne_zero_of_fst_pos hδ Real.pi_pos)))

private def fullTurn : Path leftBank rightBank :=
  let leftUp := upperPoint (-π) ⟨le_rfl, by linarith [Real.pi_pos]⟩
  let rightUp := upperPoint π ⟨by linarith [Real.pi_pos], le_rfl⟩
  ((line leftBank leftUp (linePoint_ne_zero_of_fst_neg
    (neg_neg_of_pos Real.pi_pos) (neg_neg_of_pos Real.pi_pos))).trans
    (line leftUp rightUp (linePoint_ne_zero_of_snd_one rfl rfl))).trans
    (line rightUp rightBank (linePoint_ne_zero_of_fst_pos Real.pi_pos Real.pi_pos))

private theorem fullTurn_homotopic_liftTurn (δ : ℝ) (hδ : 0 < δ) (hπ : δ ≤ π) :
    fullTurn.Homotopic (liftTurn δ hδ hπ) :=
  SimplyConnectedSpace.paths_homotopic _ _


private theorem circle_exp_pi : Circle.exp π = (-1 : Circle) := by
  apply Circle.ext
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  simp

private theorem circle_exp_neg_pi : Circle.exp (-π) = (-1 : Circle) := by
  simp [Circle.exp_neg, circle_exp_pi]

private theorem base_eq_stripIn_left (p : ℕ) (hp : Odd p) (r : Radius) (hr : r ≠ cliffordRadius) :
    base p hp = stripIn p hp r hr leftBank := by
  apply Subtype.ext
  change (markedFiber p hp 1 : CompanionSphere) =
    (companionTransverseChart p hp (1, Circle.exp (-π), stripRadius r leftBank) : CompanionSphere)
  rw [markedFiber_apply, ← companionTransverseChart_annulus, circle_exp_neg_pi,
    (stripRadius_eq_iff r hr leftBank).mpr rfl]

private theorem base_eq_stripIn_right (p : ℕ) (hp : Odd p) (r : Radius) (hr : r ≠ cliffordRadius) :
    base p hp = stripIn p hp r hr rightBank := by
  apply Subtype.ext
  change (markedFiber p hp 1 : CompanionSphere) =
    (companionTransverseChart p hp (1, Circle.exp π, stripRadius r rightBank) : CompanionSphere)
  rw [markedFiber_apply, ← companionTransverseChart_annulus, circle_exp_pi,
    (stripRadius_eq_iff r hr rightBank).mpr rfl]

private def leftTop : Strip := upperPoint (-π) ⟨le_rfl, by linarith [Real.pi_pos]⟩
private def rightTop : Strip := upperPoint π ⟨by linarith [Real.pi_pos], le_rfl⟩

private theorem turnBase_eq_stripIn_left (p : ℕ) (hp : Odd p) (r : Radius)
    (hr : r ≠ cliffordRadius) :
    transverseAngularMap p hp r hr 1 = stripIn p hp r hr leftTop := by
  apply Subtype.ext
  rw [transverseAngularMap_apply]
  change (companionTransverseChart p hp (1, 1 * (-1 : Circle), r) : CompanionSphere) =
    (companionTransverseChart p hp (1, Circle.exp (-π), stripRadius r leftTop) : CompanionSphere)
  rw [one_mul, circle_exp_neg_pi, show stripRadius r leftTop = r by apply Subtype.ext; simp [stripRadius, leftTop, upperPoint]]

private theorem turnBase_eq_stripIn_right (p : ℕ) (hp : Odd p) (r : Radius)
    (hr : r ≠ cliffordRadius) :
    transverseAngularMap p hp r hr 1 = stripIn p hp r hr rightTop := by
  apply Subtype.ext
  rw [transverseAngularMap_apply]
  change (companionTransverseChart p hp (1, 1 * (-1 : Circle), r) : CompanionSphere) =
    (companionTransverseChart p hp (1, Circle.exp π, stripRadius r rightTop) : CompanionSphere)
  rw [one_mul, circle_exp_pi, show stripRadius r rightTop = r by apply Subtype.ext; simp [stripRadius, rightTop, upperPoint]]

private def basedStripMap (p : ℕ) (hp : Odd p) (r : Radius) (hr : r ≠ cliffordRadius)
    (γ : Path leftBank rightBank) : Path (base p hp) (base p hp) :=
  (γ.map (stripIn p hp r hr).continuous).cast
    (base_eq_stripIn_left p hp r hr) (base_eq_stripIn_right p hp r hr)

private theorem fullTurn_map_eq (p : ℕ) (hp : Odd p) (r : Radius) (hr : r ≠ cliffordRadius) :
    basedStripMap p hp r hr fullTurn =
      KnotBar.basedLoop (transverseRadialAccess p hp r hr)
        (Circle.expLoop.map (transverseAngularMap p hp r hr).continuous) := by
  let L : Path leftBank leftTop := line leftBank leftTop (linePoint_ne_zero_of_fst_neg
    (neg_neg_of_pos Real.pi_pos) (neg_neg_of_pos Real.pi_pos))
  let C : Path leftTop rightTop := line leftTop rightTop (linePoint_ne_zero_of_snd_one rfl rfl)
  let R : Path rightTop rightBank := line rightTop rightBank (linePoint_ne_zero_of_fst_pos
    Real.pi_pos Real.pi_pos)
  let f := stripIn p hp r hr
  have hL : (L.map f.continuous).cast (base_eq_stripIn_left p hp r hr)
      (turnBase_eq_stripIn_left p hp r hr) = transverseRadialAccess p hp r hr := by
    apply Path.ext
    funext t
    apply Subtype.ext
    rw [transverseRadialAccess_apply]
    have hangle : (L t).val.1 = -π := by
      change (1 - (t : ℝ)) * (-π) + t.val * (-π) = -π
      ring
    have hheight : (L t).val.2 = t.val := by
      change (1 - (t : ℝ)) * 0 + t.val * 1 = t.val
      ring
    change (companionTransverseChart p hp (1, Circle.exp (L t).val.1, stripRadius r (L t)) :
      CompanionSphere) = _
    rw [hangle, circle_exp_neg_pi]
    congr 2
    apply congrArg (fun s : Radius ↦ ((1 : Circle), (-1 : Circle), s))
    apply Subtype.ext
    change (1 - (L t).val.2) * cliffordRadius.val + (L t).val.2 * r.val =
      (1 - t.val) * cliffordRadius.val + t.val * r.val
    rw [hheight]
  have hC : (C.map f.continuous).cast (turnBase_eq_stripIn_left p hp r hr)
      (turnBase_eq_stripIn_right p hp r hr) =
        Circle.expLoop.map (transverseAngularMap p hp r hr).continuous := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change (companionTransverseChart p hp (1, Circle.exp (C t).val.1, stripRadius r (C t)) :
      CompanionSphere) = (transverseAngularMap p hp r hr (Circle.expLoop t) : CompanionSphere)
    rw [transverseAngularMap_apply, Circle.expLoop_apply]
    have hangle : (C t).val.1 = 2 * π * t.val + (-π) := by
      change (1 - (t : ℝ)) * (-π) + t.val * π = 2 * π * t.val + (-π)
      ring
    have hheight : (C t).val.2 = 1 := by
      change (1 - (t : ℝ)) * 1 + t.val * 1 = 1
      ring
    rw [hangle, Circle.exp_add, circle_exp_neg_pi]
    congr 2
    apply congrArg (fun s : Radius ↦ ((1 : Circle), Circle.exp (2 * π * t.val) * (-1 : Circle), s))
    apply Subtype.ext
    change (1 - (C t).val.2) * cliffordRadius.val + (C t).val.2 * r.val = r.val
    simp [hheight]
  have hR : (R.map f.continuous).cast (turnBase_eq_stripIn_right p hp r hr)
      (base_eq_stripIn_right p hp r hr) = (transverseRadialAccess p hp r hr).symm := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change (companionTransverseChart p hp (1, Circle.exp (R t).val.1, stripRadius r (R t)) :
      CompanionSphere) = (transverseRadialAccess p hp r hr (unitInterval.symm t) : CompanionSphere)
    rw [transverseRadialAccess_apply]
    have hangle : (R t).val.1 = π := by
      change (1 - (t : ℝ)) * π + t.val * π = π
      ring
    have hheight : (R t).val.2 = (unitInterval.symm t).val := by
      change (1 - (t : ℝ)) * 1 + t.val * 0 = 1 - t.val
      ring
    rw [hangle, circle_exp_pi]
    congr 2
    apply congrArg (fun s : Radius ↦ ((1 : Circle), (-1 : Circle), s))
    apply Subtype.ext
    change (1 - (R t).val.2) * cliffordRadius.val + (R t).val.2 * r.val =
      (1 - (unitInterval.symm t).val) * cliffordRadius.val + (unitInterval.symm t).val * r.val
    rw [hheight]
  change (((L.trans C).trans R).map f.continuous).cast
      (base_eq_stripIn_left p hp r hr) (base_eq_stripIn_right p hp r hr) = _
  rw [Path.map_trans, Path.map_trans,
    Path.cast_trans _ _ _ (turnBase_eq_stripIn_right p hp r hr),
    Path.cast_trans _ _ _ (turnBase_eq_stripIn_left p hp r hr), hL, hC, hR]
  rfl

private theorem basedStripMap_homotopic (p : ℕ) (hp : Odd p) (r : Radius) (hr : r ≠ cliffordRadius)
    {a b : Path leftBank rightBank} (h : a.Homotopic b) :
    (basedStripMap p hp r hr a).Homotopic (basedStripMap p hp r hr b) :=
  (h.map (stripIn p hp r hr)).pathCast
    (base_eq_stripIn_left p hp r hr) (base_eq_stripIn_right p hp r hr)


/-- A based contour through the narrow transverse rectangle with angular bounds ±δ and
radial bounds lo and hi. Its incoming and outgoing central arcs use the original basepoint. -/
def localizedContour (p : ℕ) (hp : Odd p) (lo hi : Radius)
    (hlo : lo.val < cliffordRadius.val) (hhi : cliffordRadius.val < hi.val)
    (δ : ℝ) (hδ : 0 < δ) (hπ : δ ≤ π) : Path (base p hp) (base p hp) :=
  (basedStripMap p hp lo (fun e ↦ hlo.ne (congrArg Subtype.val e)) (liftTurn δ hδ hπ)).trans
    (basedStripMap p hp hi (fun e ↦ hhi.ne' (congrArg Subtype.val e)) (liftTurn δ hδ hπ)).symm

/-- Narrowing the angular contour preserves its based class in the actual companion complement. -/
theorem transverseContour_homotopic_localizedContour (p : ℕ) (hp : Odd p) (lo hi : Radius)
    (hlo : lo.val < cliffordRadius.val) (hhi : cliffordRadius.val < hi.val)
    (δ : ℝ) (hδ : 0 < δ) (hπ : δ ≤ π) :
    (transverseContour p hp lo hi hlo hhi).Homotopic (localizedContour p hp lo hi hlo hhi δ hδ hπ) := by
  let hl : lo ≠ cliffordRadius := fun e ↦ hlo.ne (congrArg Subtype.val e)
  let hh : hi ≠ cliffordRadius := fun e ↦ hhi.ne' (congrArg Subtype.val e)
  have hlo' := basedStripMap_homotopic p hp lo hl (fullTurn_homotopic_liftTurn δ hδ hπ)
  have hhi' := basedStripMap_homotopic p hp hi hh (fullTurn_homotopic_liftTurn δ hδ hπ)
  rw [fullTurn_map_eq, ← lowPhaseLoop_eq_basedAngular p hp lo hlo] at hlo'
  rw [fullTurn_map_eq, ← highPhaseLoop_eq_basedAngular p hp hi hhi] at hhi'
  exact hlo'.hcomp hhi'.symm₂


private def leftCut (δ : ℝ) (hδ : 0 < δ) (hπ : δ ≤ π) : Strip :=
  lowerPoint (-δ) ⟨neg_le_neg hπ, by linarith [Real.pi_pos]⟩ (neg_ne_zero.mpr hδ.ne')

private def rightCut (δ : ℝ) (hδ : 0 < δ) (hπ : δ ≤ π) : Strip :=
  lowerPoint δ ⟨by linarith [Real.pi_pos], hπ⟩ hδ.ne'

private def approach (δ : ℝ) (hδ : 0 < δ) (hπ : δ ≤ π) :
    Path leftBank (leftCut δ hδ hπ) :=
  line _ _ (linePoint_ne_zero_of_fst_neg (neg_neg_of_pos Real.pi_pos) (neg_neg_of_pos hδ))

private def depart (δ : ℝ) (hδ : 0 < δ) (hπ : δ ≤ π) :
    Path (rightCut δ hδ hπ) rightBank :=
  line _ _ (linePoint_ne_zero_of_fst_pos hδ Real.pi_pos)

private def smallTurn (δ : ℝ) (hδ : 0 < δ) (hπ : δ ≤ π) :
    Path (leftCut δ hδ hπ) (rightCut δ hδ hπ) :=
  let leftUp := upperPoint (-δ) ⟨neg_le_neg hπ, by linarith [Real.pi_pos]⟩
  let rightUp := upperPoint δ ⟨by linarith [Real.pi_pos], hπ⟩
  ((line (leftCut δ hδ hπ) leftUp
    (linePoint_ne_zero_of_fst_neg (neg_neg_of_pos hδ) (neg_neg_of_pos hδ))).trans
    (line leftUp rightUp (linePoint_ne_zero_of_snd_one rfl rfl))).trans
    (line rightUp (rightCut δ hδ hπ) (linePoint_ne_zero_of_fst_pos hδ hδ))

private theorem liftTurn_homotopic_pieces (δ : ℝ) (hδ : 0 < δ) (hπ : δ ≤ π) :
    (liftTurn δ hδ hπ).Homotopic
      (((approach δ hδ hπ).trans (smallTurn δ hδ hπ)).trans (depart δ hδ hπ)) :=
  SimplyConnectedSpace.paths_homotopic _ _

private theorem stripIn_eq_of_height_zero (p : ℕ) (hp : Odd p) (r s : Radius)
    (hr : r ≠ cliffordRadius) (hs : s ≠ cliffordRadius) (q : Strip) (hq : q.val.2 = 0) :
    stripIn p hp r hr q = stripIn p hp s hs q := by
  apply Subtype.ext
  change (companionTransverseChart p hp (1, Circle.exp q.val.1, stripRadius r q) : CompanionSphere) =
    (companionTransverseChart p hp (1, Circle.exp q.val.1, stripRadius s q) : CompanionSphere)
  rw [(stripRadius_eq_iff r hr q).mpr hq, (stripRadius_eq_iff s hs q).mpr hq]

private theorem common_exit_cancel {X : Type*} [TopologicalSpace X] {x a b : X}
    (l : Path x a) (u v : Path a b) (r : Path b x) :
    (((l.trans u).trans r).trans ((l.trans v).trans r).symm).Homotopic
      (KnotBar.basedLoop l (u.trans v.symm)) := by
  rw [← Path.Homotopic.Quotient.eq]
  simp only [KnotBar.basedLoop, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]
  generalize hl : Path.Homotopic.Quotient.mk l = L
  generalize hu : Path.Homotopic.Quotient.mk u = U
  generalize hv : Path.Homotopic.Quotient.mk v = V
  generalize hr : Path.Homotopic.Quotient.mk r = R
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc R, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]
  simp [Path.Homotopic.Quotient.trans_assoc]


section Rectangle

variable (p : ℕ) (hp : Odd p) (lo hi : Radius)
  (hlo : lo.val < cliffordRadius.val) (hhi : cliffordRadius.val < hi.val)
  (δ : ℝ) (hδ : 0 < δ) (hπ : δ ≤ π)

private abbrev loMap := stripIn p hp lo (fun e ↦ hlo.ne (congrArg Subtype.val e))
private abbrev hiMap := stripIn p hp hi (fun e ↦ hhi.ne' (congrArg Subtype.val e))
private abbrev leftAngle := loMap p hp lo hlo (leftCut δ hδ hπ)
private abbrev rightAngle := loMap p hp lo hlo (rightCut δ hδ hπ)

private theorem leftAngle_eq_high :
    leftAngle p hp lo hlo δ hδ hπ = hiMap p hp hi hhi (leftCut δ hδ hπ) :=
  stripIn_eq_of_height_zero p hp lo hi _ _ _ rfl

private theorem rightAngle_eq_high :
    rightAngle p hp lo hlo δ hδ hπ = hiMap p hp hi hhi (rightCut δ hδ hπ) :=
  stripIn_eq_of_height_zero p hp lo hi _ _ _ rfl

/-- The central arc from the original basepoint to the left bank of the meridian rectangle. -/
def rectangleAccess : Path (base p hp) (leftAngle p hp lo hlo δ hδ hπ) :=
  ((approach δ hδ hπ).map (loMap p hp lo hlo).continuous).cast (base_eq_stripIn_left p hp lo _) rfl

theorem rectangleAccess_coe (t : I) :
    (rectangleAccess p hp lo hlo δ hδ hπ t : CompanionSphere) =
      (companionTransverseChart p hp
        (1, Circle.exp ((1 - (t : ℝ)) * (-π) + t.val * (-δ)), cliffordRadius) : CompanionSphere) := by
  let q := approach δ hδ hπ t
  have hzero : q.val.2 = 0 := by
    change (1 - (t : ℝ)) * 0 + t.val * 0 = 0
    simp
  change (companionTransverseChart p hp
    (1, Circle.exp q.val.1, stripRadius lo q) : CompanionSphere) = _
  rw [(stripRadius_eq_iff lo (fun e ↦ hlo.ne (congrArg Subtype.val e)) q).mpr hzero]
  rfl

private def trailingArc : Path (rightAngle p hp lo hlo δ hδ hπ) (base p hp) :=
  ((depart δ hδ hπ).map (loMap p hp lo hlo).continuous).cast rfl (base_eq_stripIn_right p hp lo _)

private def lowerEdges : Path (leftAngle p hp lo hlo δ hδ hπ) (rightAngle p hp lo hlo δ hδ hπ) :=
  (smallTurn δ hδ hπ).map (loMap p hp lo hlo).continuous

private def upperEdges : Path (leftAngle p hp lo hlo δ hδ hπ) (rightAngle p hp lo hlo δ hδ hπ) :=
  ((smallTurn δ hδ hπ).map (hiMap p hp hi hhi).continuous).cast
    (leftAngle_eq_high p hp lo hi hlo hhi δ hδ hπ)
    (rightAngle_eq_high p hp lo hi hlo hhi δ hδ hπ)

private theorem rectangleAccess_eq_high :
    rectangleAccess p hp lo hlo δ hδ hπ =
      ((approach δ hδ hπ).map (hiMap p hp hi hhi).continuous).cast
        (base_eq_stripIn_left p hp hi _) (leftAngle_eq_high p hp lo hi hlo hhi δ hδ hπ) := by
  apply Path.ext
  funext t
  refine stripIn_eq_of_height_zero p hp lo hi (fun e ↦ hlo.ne (congrArg Subtype.val e))
    (fun e ↦ hhi.ne' (congrArg Subtype.val e)) _ ?_
  change (1 - (t : ℝ)) * 0 + t.val * 0 = 0
  simp

private theorem trailingArc_eq_high :
    trailingArc p hp lo hlo δ hδ hπ =
      ((depart δ hδ hπ).map (hiMap p hp hi hhi).continuous).cast
        (rightAngle_eq_high p hp lo hi hlo hhi δ hδ hπ) (base_eq_stripIn_right p hp hi _) := by
  apply Path.ext
  funext t
  refine stripIn_eq_of_height_zero p hp lo hi (fun e ↦ hlo.ne (congrArg Subtype.val e))
    (fun e ↦ hhi.ne' (congrArg Subtype.val e)) _ ?_
  change (1 - (t : ℝ)) * 0 + t.val * 0 = 0
  simp

/-- The boundary of the small transverse rectangle, based at its left central point. -/
def meridianRectangle : Path (leftAngle p hp lo hlo δ hδ hπ) (leftAngle p hp lo hlo δ hδ hπ) :=
  (lowerEdges p hp lo hlo δ hδ hπ).trans (upperEdges p hp lo hi hlo hhi δ hδ hπ).symm

/-- The original transverse Bézout contour is a small physical rectangle after the displayed
central basing arc. Its angular width and the two radii can be chosen arbitrarily small. -/
theorem transverseContour_homotopic_basedRectangle :
    (transverseContour p hp lo hi hlo hhi).Homotopic
      (KnotBar.basedLoop (rectangleAccess p hp lo hlo δ hδ hπ)
        (meridianRectangle p hp lo hi hlo hhi δ hδ hπ)) := by
  apply (transverseContour_homotopic_localizedContour p hp lo hi hlo hhi δ hδ hπ).trans
  have hL := basedStripMap_homotopic p hp lo (fun e ↦ hlo.ne (congrArg Subtype.val e))
    (liftTurn_homotopic_pieces δ hδ hπ)
  have hH := basedStripMap_homotopic p hp hi (fun e ↦ hhi.ne' (congrArg Subtype.val e))
    (liftTurn_homotopic_pieces δ hδ hπ)
  refine (hL.hcomp hH.symm₂).trans ?_
  have h₁ : basedStripMap p hp lo (fun e ↦ hlo.ne (congrArg Subtype.val e))
      (((approach δ hδ hπ).trans (smallTurn δ hδ hπ)).trans (depart δ hδ hπ)) =
      (((rectangleAccess p hp lo hlo δ hδ hπ).trans (lowerEdges p hp lo hlo δ hδ hπ)).trans
        (trailingArc p hp lo hlo δ hδ hπ)) := by
    unfold basedStripMap rectangleAccess lowerEdges trailingArc
    rw [Path.map_trans, Path.map_trans, Path.cast_trans _ _ _ rfl, Path.cast_trans _ _ _ rfl]
    rw [Path.cast_rfl_rfl]
  have h₂ : basedStripMap p hp hi (fun e ↦ hhi.ne' (congrArg Subtype.val e))
      (((approach δ hδ hπ).trans (smallTurn δ hδ hπ)).trans (depart δ hδ hπ)) =
      (((rectangleAccess p hp lo hlo δ hδ hπ).trans (upperEdges p hp lo hi hlo hhi δ hδ hπ)).trans
        (trailingArc p hp lo hlo δ hδ hπ)) := by
    unfold basedStripMap upperEdges
    rw [rectangleAccess_eq_high p hp lo hi hlo hhi δ hδ hπ,
      trailingArc_eq_high p hp lo hi hlo hhi δ hδ hπ]
    rw [Path.map_trans, Path.map_trans,
      Path.cast_trans _ _ _ (rightAngle_eq_high p hp lo hi hlo hhi δ hδ hπ),
      Path.cast_trans _ _ _ (leftAngle_eq_high p hp lo hi hlo hhi δ hδ hπ)]
  rw [h₁, h₂]
  exact common_exit_cancel _ _ _ _

end Rectangle


private theorem line_angle_in {a b : ℝ} (x y : Strip) (h : ∀ t : I, linePoint x.val y.val t ≠ 0)
    (hx : x.val.1 ∈ Icc a b) (hy : y.val.1 ∈ Icc a b) :
    ∀ t : I, (line x y h t).val.1 ∈ Icc a b := by
  intro t
  exact (convex_Icc a b) hx hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

private theorem smallTurn_angle_in (δ : ℝ) (hδ : 0 < δ) (hπ : δ ≤ π) :
    ∀ t : I, (smallTurn δ hδ hπ t).val.1 ∈ Icc (-δ) δ := by
  have ha : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have hb : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  unfold smallTurn
  apply KnotBar.path_trans_mem (S := {q : Strip | q.val.1 ∈ Icc (-δ) δ})
  · apply KnotBar.path_trans_mem (S := {q : Strip | q.val.1 ∈ Icc (-δ) δ})
    · exact line_angle_in _ _ _ ha ha
    · exact line_angle_in _ _ _ ha hb
  · exact line_angle_in _ _ _ hb hb

private theorem stripRadius_in (lo hi r : Radius) (hlo : lo.val ≤ cliffordRadius.val)
    (hhi : cliffordRadius.val ≤ hi.val) (hr : r.val ∈ Icc lo.val hi.val) (q : Strip) :
    (stripRadius r q).val ∈ Icc lo.val hi.val :=
  (convex_Icc lo.val hi.val) ⟨hlo, hhi⟩ hr
    (sub_nonneg.mpr q.property.1.2.2) q.property.1.2.1 (sub_add_cancel _ _)

/-- Every point of the meridian rectangle has transverse angle between −δ and δ and
first radius between lo and hi, at the marked fiber coordinate 1. -/
theorem meridianRectangle_mem_image (p : ℕ) (hp : Odd p) (lo hi : Radius)
    (hlo : lo.val < cliffordRadius.val) (hhi : cliffordRadius.val < hi.val)
    (δ : ℝ) (hδ : 0 < δ) (hπ : δ ≤ π) (t : I) :
    ∃ (θ : ℝ) (r : Radius), θ ∈ Icc (-δ) δ ∧ r.val ∈ Icc lo.val hi.val ∧
      (meridianRectangle p hp lo hi hlo hhi δ hδ hπ t : CompanionSphere) =
        (companionTransverseChart p hp (1, Circle.exp θ, r) : CompanionSphere) := by
  let S : Set (CompanionComplement p hp) :=
    {x | ∃ (θ : ℝ) (r : Radius), θ ∈ Icc (-δ) δ ∧ r.val ∈ Icc lo.val hi.val ∧
      (x : CompanionSphere) = (companionTransverseChart p hp (1, Circle.exp θ, r) : CompanionSphere)}
  change meridianRectangle p hp lo hi hlo hhi δ hδ hπ t ∈ S
  apply KnotBar.path_trans_mem
  · intro s
    let q := smallTurn δ hδ hπ s
    exact ⟨q.val.1, stripRadius lo q, smallTurn_angle_in δ hδ hπ s,
      stripRadius_in lo hi lo hlo.le hhi.le ⟨le_rfl, hlo.le.trans hhi.le⟩ q, rfl⟩
  · intro s
    let q := smallTurn δ hδ hπ (unitInterval.symm s)
    exact ⟨q.val.1, stripRadius hi q, smallTurn_angle_in δ hδ hπ _,
      stripRadius_in lo hi hi hlo.le hhi.le ⟨hlo.le.trans hhi.le, le_rfl⟩ q, rfl⟩

/-- The based rectangle can be chosen in any open neighborhood of the core point,
with any positive bound on its angular width. -/
theorem exists_meridianRectangle_inside_of_width (p : ℕ) (hp : Odd p) (U : Set CompanionSphere)
    (hU : IsOpen U) (hcore : companionKnot p hp 1 ∈ U) (η : ℝ) (hη : 0 < η) :
    ∃ (lo hi : Radius) (hlo : lo.val < cliffordRadius.val) (hhi : cliffordRadius.val < hi.val)
      (δ : ℝ) (hδ : 0 < δ) (hπ : δ ≤ π),
      δ < η ∧ ∀ t : I, (meridianRectangle p hp lo hi hlo hhi δ hδ hπ t : CompanionSphere) ∈ U := by
  let f : ℝ × Radius → CompanionSphere := fun q ↦ companionTransverseChart p hp (1, Circle.exp q.1, q.2)
  have hf : Continuous f :=
    continuous_subtypeVal.comp ((companionTransverseChart p hp).continuous.comp
      (continuous_const.prodMk ((Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd)))
  have h0 : ((0 : ℝ), cliffordRadius) ∈ f ⁻¹' U := by
    change (companionTransverseChart p hp (1, Circle.exp 0, cliffordRadius) : CompanionSphere) ∈ U
    rw [Circle.exp_zero, companionTransverseChart_core]
    exact hcore
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hf) _ h0
  let e := min (ε / 2) (min (cliffordRadius.val / 2) ((1 - cliffordRadius.val) / 2))
  have he : 0 < e := by
    exact lt_min (by positivity) (lt_min (by linarith [cliffordRadius.property.1])
      (by linarith [cliffordRadius.property.2]))
  have helo : e ≤ cliffordRadius.val / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hehi : e ≤ (1 - cliffordRadius.val) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have heε : e < ε := (min_le_left _ _).trans_lt (by linarith)
  let lo : Radius := ⟨cliffordRadius.val - e, by constructor <;> linarith [cliffordRadius.property.1,
    cliffordRadius.property.2]⟩
  let hi : Radius := ⟨cliffordRadius.val + e, by constructor <;> linarith [cliffordRadius.property.1,
    cliffordRadius.property.2]⟩
  have hlo : lo.val < cliffordRadius.val := by change cliffordRadius.val - e < _; linarith
  have hhi : cliffordRadius.val < hi.val := by change _ < cliffordRadius.val + e; linarith
  let δ := min e (min (π / 2) (η / 2))
  have hδ : 0 < δ := lt_min he (lt_min (by linarith [Real.pi_pos]) (by linarith))
  have hπ : δ ≤ π := ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith [Real.pi_pos])
  have hδη : δ < η := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  refine ⟨lo, hi, hlo, hhi, δ, hδ, hπ, hδη, fun t ↦ ?_⟩
  obtain ⟨θ, r, hθ, hr, hq⟩ := meridianRectangle_mem_image p hp lo hi hlo hhi δ hδ hπ t
  rw [hq]
  change (θ, r) ∈ f ⁻¹' U
  apply hball
  rw [Metric.mem_ball, Prod.dist_eq]
  apply max_lt
  · rw [Real.dist_eq, sub_zero, abs_lt]
    have hδε : δ < ε := (min_le_left _ _).trans_lt heε
    exact ⟨by linarith [hθ.1], hθ.2.trans_lt hδε⟩
  · rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    change cliffordRadius.val - e ≤ r.val ∧ r.val ≤ cliffordRadius.val + e at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- The based rectangle can be chosen in any given open neighborhood of the marked core point. -/
theorem exists_meridianRectangle_inside (p : ℕ) (hp : Odd p) (U : Set CompanionSphere)
    (hU : IsOpen U) (hcore : companionKnot p hp 1 ∈ U) :
    ∃ (lo hi : Radius) (hlo : lo.val < cliffordRadius.val) (hhi : cliffordRadius.val < hi.val)
      (δ : ℝ) (hδ : 0 < δ) (hπ : δ ≤ π),
      ∀ t : I, (meridianRectangle p hp lo hi hlo hhi δ hδ hπ t : CompanionSphere) ∈ U := by
  obtain ⟨lo, hi, hlo, hhi, δ, hδ, hπ, -, h⟩ :=
    exists_meridianRectangle_inside_of_width p hp U hU hcore 1 one_pos
  exact ⟨lo, hi, hlo, hhi, δ, hδ, hπ, h⟩

end ExoticS4.KnotBar.Satellite.CompanionGeometricPresentation
