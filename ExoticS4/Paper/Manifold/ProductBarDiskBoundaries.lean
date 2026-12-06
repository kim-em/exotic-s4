module

public import ExoticS4.Paper.Manifold.ProductBarDiskCharts
import all ExoticS4.Paper.Manifold.ProductBarDiskCharts
import all ExoticS4.Paper.Manifold.ProductBarCore

/-! # Nonseparating boundaries of the two rounded-core meridian disks (X l.1477–1480) -/

public noncomputable section

open Set Topology Metric

namespace ExoticS4.KnotBar.ProductBar

private def edge (v : Circle) := Real.sqrt (5 / 2 + (v : ℂ).re)

private theorem edge_sq (v : Circle) : edge v ^ 2 = 5 / 2 + (v : ℂ).re :=
  Real.sq_sqrt (by linarith [re_ge_neg_one v])

private def clamp (p : axis × Circle) : axis :=
  ⟨min (max p.1.val (-edge p.2)) (edge p.2), by
    have h := p.1.property
    have he := Real.sqrt_nonneg (5 / 2 + (p.2 : ℂ).re)
    change -Real.sqrt 2 < _ ∧ _ < Real.sqrt 2 at h ⊢
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    dsimp only [edge]
    exact ⟨lt_min (lt_max_of_lt_left h.1) (by linarith),
      lt_of_le_of_lt (min_le_left _ _) (max_lt h.2 (by linarith))⟩⟩

private theorem clamp_bound (p : axis × Circle) :
    (clamp p).val ^ 2 ≤ 5 / 2 + (p.2 : ℂ).re := by
  rw [← edge_sq]
  apply sq_le_sq' _ (min_le_right _ _)
  exact le_min (le_max_right _ _) (neg_le_self (Real.sqrt_nonneg _))

private def diskSheetAmbient (s : ℝ) (p : axis × Circle) : Ambient :=
  ((-(halfAngleHomeomorph.symm (clamp p)).val, p.2),
    s * Real.sqrt (5 / 2 + (p.2 : ℂ).re - (clamp p).val ^ 2))

private def diskSheet (s : ℝ) (hs : s ^ 2 = 1) (p : axis × Circle) : RoundedBoundary :=
  let q := diskSheetAmbient s p
  have h : coreEquation q = 0 := by
    change (s * Real.sqrt _) ^ 2 + 1 / 2 -
      (2 + -((clamp p).val ^ 2 - 1) + (p.2 : ℂ).re) = 0
    rw [mul_pow, hs, one_mul, Real.sq_sqrt (sub_nonneg.mpr (clamp_bound p))]
    ring
  ⟨⟨q, h.le⟩, (Set.ext_iff.mp roundedCore_boundary _).mpr h⟩

private theorem diskSheet_continuous (s : ℝ) (hs : s ^ 2 = 1) : Continuous (diskSheet s hs) := by
  have he : Continuous edge := by unfold edge; fun_prop
  have ha : Continuous clamp := Continuous.subtype_mk
    (((continuous_subtypeVal.comp continuous_fst).max (he.comp continuous_snd).neg).min
      (he.comp continuous_snd)) _
  have hu := (continuous_subtypeVal.comp (halfAngleHomeomorph.symm.continuous.comp ha)).neg
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (hu.prodMk continuous_snd).prodMk (continuous_const.mul (Real.continuous_sqrt.comp
    ((continuous_const.add (by fun_prop : Continuous (fun p : axis × Circle => (p.2 : ℂ).re))).sub
      ((continuous_subtypeVal.comp ha).pow 2))))

private def diskSlit := {q : RoundedBoundary | q.val.val.1.1 ≠ -1}

private theorem diskSheet_mem (s hs p) : diskSheet s hs p ∈ diskSlit :=
  fun h => (halfAngleHomeomorph.symm (clamp p)).property (neg_injective h)

private theorem diskSlit_union :
    diskSlit = range (diskSheet 1 (by norm_num)) ∪ range (diskSheet (-1) (by norm_num)) := by
  refine Subset.antisymm (fun q hq => ?_) (union_subset (fun _ ⟨p, hp⟩ => hp ▸ diskSheet_mem _ _ p)
    (fun _ ⟨p, hp⟩ => hp ▸ diskSheet_mem _ _ p))
  let u : oppositeCircle := ⟨-q.val.val.1.1, fun h => hq (by simpa using congrArg Neg.neg h)⟩
  let x := halfAngleHomeomorph u
  let p : axis × Circle := (x, q.val.val.1.2)
  have hx : x.val ^ 2 = 1 - (q.val.val.1.1 : ℂ).re := by
    simpa [x, u, halfAngleHomeomorph, sub_eq_add_neg] using halfAngle_sq u
  have ht := height_sq q
  change q.val.val.2 ^ 2 = 2 + (q.val.val.1.1 : ℂ).re + (p.2 : ℂ).re - 1/2 at ht
  have hb : |x.val| ≤ edge p.2 := abs_le_of_sq_le_sq (by
    rw [edge_sq]; linarith [sq_nonneg q.val.val.2]) (Real.sqrt_nonneg _)
  have hcl : clamp p = x := Subtype.ext ((min_eq_left (by
    change max x.val (-edge p.2) ≤ edge p.2
    rw [max_eq_left (abs_le.mp hb).1]
    exact (abs_le.mp hb).2)).trans (max_eq_left (abs_le.mp hb).1))
  have ha : -(halfAngleHomeomorph.symm (clamp p)).val = q.val.val.1.1 := by
    rw [hcl, halfAngleHomeomorph.symm_apply_apply]; exact neg_neg _
  have hk : Real.sqrt (5 / 2 + (p.2 : ℂ).re - (clamp p).val ^ 2) = |q.val.val.2| := by
    rw [← Real.sqrt_sq_eq_abs, hcl, hx]; congr 1; linarith
  by_cases hp : 0 ≤ q.val.val.2
  · left
    exact ⟨p, Subtype.ext (Subtype.ext (Prod.ext (Prod.ext ha rfl)
      (by change 1 * Real.sqrt _ = _; rw [one_mul, hk, abs_of_nonneg hp])))⟩
  · right
    exact ⟨p, Subtype.ext (Subtype.ext (Prod.ext (Prod.ext ha rfl)
      (by change -1 * Real.sqrt _ = _
          rw [neg_one_mul, hk, abs_of_neg (lt_of_not_ge hp), neg_neg])))⟩

private theorem diskSlit_connected : IsPathConnected diskSlit := by
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let : PathConnectedSpace axis := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo (-Real.sqrt 2) (Real.sqrt 2)).isPathConnected ⟨0, neg_neg_of_pos hr, hr⟩)
  rw [diskSlit_union]
  apply (isPathConnected_range (diskSheet_continuous _ _)).union
    (isPathConnected_range (diskSheet_continuous _ _))
  let x : axis := ⟨Real.sqrt (3 / 2), axis_of_sq_lt (by rw [Real.sq_sqrt (by norm_num)]; norm_num)⟩
  let p : axis × Circle := (x, -1)
  have he : edge p.2 = x.val := by norm_num [p, x, edge]
  have hc : clamp p = x := by
    apply Subtype.ext
    change min (max x.val (-edge p.2)) (edge p.2) = _
    rw [he, max_eq_left (neg_le_self (Real.sqrt_nonneg _)), min_self]
  refine ⟨diskSheet 1 (by norm_num) p, ⟨p, rfl⟩, p, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  change -1 * Real.sqrt _ = 1 * Real.sqrt _
  rw [hc]
  have hx : x.val ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  rw [hx]
  norm_num [p]

private theorem disk_image (q : RoundedBoundary) :
    q.val.val ∈ horizontalDiskChart '' (sphere (0 : ℂ) 1 ×ˢ {0}) ↔ q.val.val.1.1 = -1 := by
  constructor
  · rintro ⟨⟨w,s⟩, ⟨hw, rfl : s = 0⟩, he⟩
    have hp := horizontalDiskChart_contains
      (show (w, (0 : ℝ)) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 from
        ⟨sphere_subset_closedBall hw, by norm_num⟩)
    rw [← he, horizontal_apply _ hp]
    apply Circle.ext
    apply Complex.ext <;> simp [fromHalfAngleCircle, fromHalfAngle]
  · intro h
    obtain ⟨p, hp, he⟩ := exists_disk_preimage q.val.val q.val.property (by rw [h]; norm_num)
    have hlong := horizontal_longitude p hp
    rw [he, h] at hlong
    have hh : (width * p.2) ^ 2 = 0 := by norm_num at hlong; linarith
    have hw : width * p.2 = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hh
    have h0 := (mul_eq_zero.mp hw).resolve_left width_pos.ne'
    refine ⟨p, ⟨(horizontalDiskChart_on_boundary_iff p hp).mp ?_, h0⟩, he⟩
    rw [he]; exact (Set.ext_iff.mp roundedCore_boundary _).mp q.property

/-- Removing the boundary of the horizontal meridian disk leaves a path-connected
rounded surface (X l.1477–1480). -/
theorem horizontalDisk_boundary_nonseparating :
    IsPathConnected {q : RoundedBoundary |
      q.val.val ∉ horizontalDiskChart '' (sphere (0 : ℂ) 1 ×ˢ {0})} := by
  simpa only [disk_image, diskSlit] using diskSlit_connected

private def swapBoundary (q : RoundedBoundary) : RoundedBoundary :=
  let w := swapAxes q.val.val
  have h : coreEquation w = 0 := by
    have he := (Set.ext_iff.mp roundedCore_boundary _).mp q.property
    change q.val.val.2 ^ 2 + 1/2 -
      (2 + (q.val.val.1.2 : ℂ).re + (q.val.val.1.1 : ℂ).re) = 0
    rw [add_right_comm]
    exact he
  ⟨⟨w, h.le⟩, (Set.ext_iff.mp roundedCore_boundary _).mpr h⟩

/-- The vertical meridian also has nonseparating boundary. Exchanging
longitude coordinates identifies the two disk complements (X l.1477–1480). -/
theorem verticalDisk_boundary_nonseparating :
    IsPathConnected {q : RoundedBoundary |
      q.val.val ∉ verticalDiskChart '' (sphere (0 : ℂ) 1 ×ˢ {0})} := by
  have hs : Continuous swapBoundary :=
    ((swapAxes.continuous.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk
      _).subtype_mk _
  convert horizontalDisk_boundary_nonseparating.image hs using 1
  ext q
  constructor
  · intro h
    exact ⟨swapBoundary q, fun hm => h ((vertical_image _ _).mpr hm), rfl⟩
  · rintro ⟨w, hw, rfl⟩ hm
    exact hw ((vertical_image _ _).mp hm)

end ExoticS4.KnotBar.ProductBar
