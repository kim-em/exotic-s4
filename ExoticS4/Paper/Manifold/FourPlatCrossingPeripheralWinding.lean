import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.PeripheralLoops

/-!
# Comparison of positive peripheral loops by winding number

In the twice-punctured plane, a loop of winding one in a disk about one
puncture represents the standard positive peripheral class after basing
through the closed upper half-plane. This gives a local comparison for the
four-plat meridians (X, lines 947–955 and 1034–1039).
-/

open TauCeti Set Topology Metric Complex
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private theorem isSimplyConnected_upper {V P : Set ℂ} (hV : Convex ℝ V) (hPV : P ⊆ V)
    (hu : ∀ z ∈ V, 0 < z.im → z ∈ P) (u : P) (hi : 0 < u.val.im) :
    IsSimplyConnected {z : P | 0 ≤ z.val.im} := by
  rw [← IsEmbedding.subtypeVal.isSimplyConnected_image]
  change IsSimplyConnected (Subtype.val '' (Subtype.val ⁻¹' {z : ℂ | 0 ≤ z.im}))
  rw [Subtype.image_preimage_coe]
  have hstar : StarConvex ℝ u.val (P ∩ {z : ℂ | 0 ≤ z.im}) := by
    rintro z ⟨hz, hiz⟩ a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · have hb' : b = 1 := by simpa using hab
      simpa [hb'] using And.intro hz hiz
    · have hp := hV (hPV u.property) (hPV hz) ha.le hb hab
      have him : 0 < (a • u.val + b • z).im := by
        simpa [Complex.real_smul, Complex.mul_im] using
          add_pos_of_pos_of_nonneg (mul_pos ha hi) (mul_nonneg hb hiz)
      exact ⟨hu _ hp him, him.le⟩
  have := hstar.contractibleSpace ⟨u.val, u.property, hi.le⟩
  exact SimplyConnectedSpace.ofContractible _

private theorem exists_upper_path_of_isSimplyConnected {P : Set ℂ}
    (h : IsSimplyConnected {z : P | 0 ≤ z.val.im})
    {x y : P} (hx : 0 ≤ x.val.im) (hy : 0 ≤ y.val.im) :
    ∃ a : Path x y, ∀ t, 0 ≤ (a t).val.im := by
  let joined := h.isPathConnected.joinedIn x hx y hy
  exact ⟨joined.somePath, joined.somePath_mem⟩

/-- Given a region `P ⊆ ℂ` containing the open upper half-plane and two paths `a`, `b` in `P`
with the same endpoints staying in the closed upper half-plane, `a` and `b` are homotopic
relative to their endpoints. -/
theorem homotopic_of_im_nonneg {P : Set ℂ} (hu : ∀ z : ℂ, 0 < z.im → z ∈ P)
    {x y : P} (a b : Path x y)
    (ha : ∀ t, 0 ≤ (a t).val.im) (hb : ∀ t, 0 ≤ (b t).val.im) : a.Homotopic b :=
  (isSimplyConnected_upper (V := univ) convex_univ (subset_univ _)
    (fun z _ ↦ hu z) ⟨Complex.I, hu _ (by simp)⟩ (by simp)).isPathHomotopyTrivial
      a b (range_subset_iff.mpr ha) (range_subset_iff.mpr hb)

/-- Given a region `P ⊆ ℂ` containing the open upper half-plane and two points `x`, `y` of `P`
in the closed upper half-plane, there exists a path from `x` to `y` in `P` staying in the closed
upper half-plane. -/
theorem exists_path_im_nonneg {P : Set ℂ} (hu : ∀ z : ℂ, 0 < z.im → z ∈ P)
    {x y : P} (hx : 0 ≤ x.val.im) (hy : 0 ≤ y.val.im) :
    ∃ a : Path x y, ∀ t, 0 ≤ (a t).val.im :=
  exists_upper_path_of_isSimplyConnected
    (isSimplyConnected_upper (V := univ) convex_univ (subset_univ _)
      (fun z _ ↦ hu z) ⟨Complex.I, hu _ (by simp)⟩ (by simp)) hx hy

/-- The selected puncture in the normalized twice-punctured plane. -/
def rightPuncture (i : Fin 2) : ℂ := ![0, 1] i

/-- The two positive standard peripheral loops of the right factor. -/
def rightPeripheral (i : Fin 2) :
    Path ThricePuncturedSphere.basePt ThricePuncturedSphere.basePt :=
  ![ThricePuncturedSphere.γ0, ThricePuncturedSphere.γ1] i

private theorem rightPuncture_im (i : Fin 2) : (rightPuncture i).im = 0 := by
  fin_cases i <;> simp [rightPuncture]

private theorem rightPeripheral_shape (i : Fin 2) (t : I) :
    (rightPeripheral i t).val =
      circleMap (rightPuncture i) (![1 / 2, -(1 / 2)] i) (0 + 2 * Real.pi * t) := by
  fin_cases i <;> simp [rightPeripheral, rightPuncture]

private abbrev RightDisk (i : Fin 2) := ball (rightPuncture i) 1 \ {rightPuncture i}

private theorem rightDisk_avoids (i : Fin 2) (z : RightDisk i) : z.val ≠ 0 ∧ z.val ≠ 1 := by
  have hn := mem_ball.mp z.property.1
  have hc : z.val ≠ rightPuncture i := mem_singleton_iff.not.mp z.property.2
  fin_cases i
  · refine ⟨hc, ?_⟩
    intro he
    rw [he] at hn
    norm_num [rightPuncture, dist_eq_norm] at hn
  · refine ⟨?_, hc⟩
    intro he
    rw [he] at hn
    norm_num [rightPuncture, dist_eq_norm] at hn

private def rightDiskInclusion (i : Fin 2) : C(RightDisk i, ThricePuncturedSphere) :=
  ⟨fun z ↦ ⟨z.val, rightDisk_avoids i z⟩, continuous_subtypeVal.subtype_mk _⟩

private theorem rightPeripheral_mem (i : Fin 2) (t : I) :
    (rightPeripheral i t).val ∈ RightDisk i := by
  have hnorm : ‖(rightPeripheral i t).val - rightPuncture i‖ = 1 / 2 := by
    rw [rightPeripheral_shape, circleMap_sub_center, norm_circleMap_zero]
    fin_cases i <;> norm_num
  exact ⟨by rw [mem_ball, dist_eq_norm, hnorm]; norm_num, by
    intro he
    rw [mem_singleton_iff] at he
    rw [he, sub_self, norm_zero] at hnorm
    norm_num at hnorm⟩

/-- Given a puncture `rightPuncture i ∈ {0, 1}`, a loop `m` in `ℂ \ {0, 1}` based at `y` with
`0 ≤ y.im` staying at distance `< 1` from `rightPuncture i`, and a loop `q` in
`ℂ \ {rightPuncture i}` with the same complex coordinates whose radial projection to the unit
circle has degree `1`, there exists a path `a` from `ThricePuncturedSphere.basePt` (`1 / 2`) to `y`
in the closed upper half-plane such that `rightPeripheral i` is homotopic to
`a.trans (m.trans a.symm)` (X, §3.1, lines 947–955, and §3.2, lines 1034–1039). -/
theorem exists_upper_path_trans_rightPeripheral (i : Fin 2) {y : ThricePuncturedSphere}
    (m : Path y y) (hy : 0 ≤ y.val.im)
    (hm : ∀ t, dist (m t).val (rightPuncture i) < 1)
    {z : ↥((univ : Set ℂ) \ {rightPuncture i})} (q : Path z z)
    (hq : ∀ t, (q t).val = (m t).val)
    (hw : Circle.degree (q.map ((rightPuncture i).directionFrom univ).continuous) = 1) :
    ∃ a : Path ThricePuncturedSphere.basePt y, (∀ t, 0 ≤ (a t).val.im) ∧
      (rightPeripheral i).Homotopic (a.trans (m.trans a.symm)) := by
  let c := rightPuncture i
  have hlocal (t : I) : (m t).val ∈ RightDisk i := by
    refine ⟨hm t, ?_⟩
    rw [mem_singleton_iff]
    fin_cases i
    · exact (m t).property.1
    · exact (m t).property.2
  let x' : RightDisk i := ⟨ThricePuncturedSphere.basePt.val, by
    simpa only [(rightPeripheral i).source] using rightPeripheral_mem i 0⟩
  let y' : RightDisk i := ⟨y.val, by simpa only [m.source] using hlocal 0⟩
  let γ : Path x' x' := ((rightPeripheral i).map continuous_subtypeVal).codRestrict
    (x := x') (y := x') (rightPeripheral_mem i)
  let μ : Path y' y' := (m.map continuous_subtypeVal).codRestrict (x := y') (y := y') hlocal
  let d := c.directionFrom (ball c 1)
  have hd : Function.Injective (FundamentalGroup.map d x') :=
    ((convex_ball c 1).starConvex (mem_ball_self one_pos)
      |>.fundamentalGroup_map_directionFrom_bijective
      (r := 1 / 2) (by norm_num) (sphere_subset_ball (by norm_num)) x').injective
  have hγ : Circle.degree (γ.map d.continuous) = 1 :=
    Complex.degree_map_directionFrom_of_eq_circleMap γ (rightPeripheral_shape i)
  have hμ : Circle.degree (μ.map d.continuous) = 1 := by
    refine (Circle.degree_congr _ _ (fun t ↦ ?_)).trans hw
    apply Circle.ext
    change ((c.directionFrom (ball c 1)) (μ t) : ℂ) = ((c.directionFrom univ) (q t) : ℂ)
    rw [Complex.coe_directionFrom_apply, Complex.coe_directionFrom_apply]
    change ((m t).val - c) / ‖(m t).val - c‖ = ((q t).val - c) / ‖(q t).val - c‖
    rw [hq]
  let u : ℂ := c + Complex.I / 2
  have hui : u.im > 0 := by
    have hc : c.im = 0 := rightPuncture_im i
    simp [u, hc]
  have hu : u ∈ RightDisk i := by
    constructor
    · rw [mem_ball, dist_eq_norm]
      change ‖c + Complex.I / 2 - c‖ < 1
      rw [add_sub_cancel_left, norm_div, Complex.norm_I]
      norm_num
    · rw [mem_singleton_iff]
      intro he
      rw [he, rightPuncture_im] at hui
      exact (lt_irrefl _ hui)
  have hupper : IsSimplyConnected {z : RightDisk i | 0 ≤ z.val.im} :=
    isSimplyConnected_upper (convex_ball c 1) (fun _ hz ↦ hz.1) (fun w hw' hi' ↦
      ⟨hw', by
        rw [mem_singleton_iff]
        intro he
        rw [he, rightPuncture_im] at hi'
        exact lt_irrefl _ hi'⟩)
      ⟨u, hu⟩ hui
  obtain ⟨a, ha⟩ :=
    exists_upper_path_of_isSimplyConnected hupper (x := x') (y := y') (by simp [x']) hy
  let inc := rightDiskInclusion i
  have h := (Circle.homotopic_trans_of_degree_map_eq hd (hγ.trans hμ.symm) a).map inc
  have ha₀ : inc x' = ThricePuncturedSphere.basePt := rfl
  have ha₁ : inc y' = y := rfl
  refine ⟨(a.map inc.continuous).cast ha₀.symm ha₁.symm, ha, ?_⟩
  change (rightPeripheral i).Homotopic ((a.map inc.continuous).trans
    (m.trans (a.map inc.continuous).symm))
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at h
  exact h

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
