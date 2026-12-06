/- The disk-relative Thom lift for an opposite pair (X l.8162–8169). -/
module

public import ExoticS4.Lib.Gluing.VacuumLiftExtension

/-!
# Normal collapse along an arc joining two opposite points

Fold the horizontal coordinate about the midpoint of the arc from `(1,0)`
to `(2,0)`. The two normal maps at the ends are then the same map in the
folded coordinate. Moving the fold past the support of a single normal
collapse gives the nullhomotopy, relative to the exterior of the rectangle.
-/

public noncomputable section

namespace ExoticS4.TorusPairDisk

open Filter Set
open scoped Topology unitInterval

/-- Radial rescaling into the normal sphere, with zero denominator sent to infinity
(F 220–228). -/
@[expose] def radialValue (v : E2) (d : ℝ) : OnePoint E2 :=
  if d = 0 then OnePoint.infty else ((d⁻¹ • v : E2) : OnePoint E2)

/-- The radial collapse varies continuously in both entries whenever they have no
common zero (F 220–228). -/
theorem continuous_radialValue {A : Type} [TopologicalSpace A]
    {v : A → E2} {d : A → ℝ} (hv : Continuous v) (hd : Continuous d)
    (h : ∀ x, d x = 0 → v x ≠ 0) : Continuous fun x => radialValue (v x) (d x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : d x = 0
  · rw [ContinuousAt, show radialValue (v x) (d x) = OnePoint.infty by simp [radialValue, hx]]
    refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr fun K hK => ?_
    obtain ⟨R, hR, hBound⟩ := hK.2.isBounded.exists_pos_norm_le
    have hn : 0 < ‖v x‖ := norm_pos_iff.mpr (h x hx)
    have hd' : ∀ᶠ y in 𝓝 x, |d y| < ‖v x‖ / (2 * R) :=
      hd.abs.continuousAt.eventually_lt continuousAt_const
        (by rw [hx, abs_zero]; positivity)
    have hv' : ∀ᶠ y in 𝓝 x, ‖v x‖ / 2 < ‖v y‖ :=
      continuousAt_const.eventually_lt hv.norm.continuousAt (by linarith)
    filter_upwards [hd', hv'] with y hdy hvy
    by_cases hy : d y = 0
    · simp [radialValue, hy]
    · refine Or.inl ⟨(d y)⁻¹ • v y, ?_, by simp [radialValue, hy]⟩
      intro hmem
      have hb := hBound _ hmem
      rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_eq_div] at hb
      have habs : 0 < |d y| := abs_pos.mpr hy
      have hmul := (div_le_iff₀ habs).mp hb
      have hlt := (lt_div_iff₀ (show 0 < 2 * R by positivity)).mp hdy
      nlinarith
  · have he : ∀ᶠ y in 𝓝 x, d y ≠ 0 := hd.continuousAt.eventually_ne hx
    exact (OnePoint.continuous_coe.continuousAt.comp
      ((hd.continuousAt.inv₀ hx).smul hv.continuousAt)).congr (he.mono fun y hy => by
        simp [radialValue, hy])

private abbrev coord (i : Fin 2) : E2 → ℝ := EuclideanSpace.proj i

private def lobeBox : Set E2 := {z | |coord 0 z - 2| ≤ 1 / 4 ∧ |coord 1 z| ≤ 1 / 4}

private def lobeTube : Set E2 := {z | |coord 0 z - 2| < 1 / 4 ∧ |coord 1 z| < 1 / 4}

private theorem isClosed_lobeBox : IsClosed lobeBox :=
  (isClosed_le ((EuclideanSpace.proj (0 : Fin 2)).continuous.sub continuous_const).abs
    continuous_const).inter (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous.abs
      continuous_const)

private theorem isOpen_lobeTube : IsOpen lobeTube :=
  (isOpen_lt ((EuclideanSpace.proj (0 : Fin 2)).continuous.sub continuous_const).abs
    continuous_const).inter (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous.abs
      continuous_const)

private theorem lobeTube_subset_box : lobeTube ⊆ lobeBox := fun _ hz => ⟨hz.1.le, hz.2.le⟩

private def width (z : E2) : ℝ :=
  (1 / 4 - |coord 0 z - 2|) * (1 / 4 - |coord 1 z|)

private theorem continuous_width : Continuous width :=
  (continuous_const.sub ((EuclideanSpace.proj (0 : Fin 2)).continuous.sub continuous_const).abs).mul
    (continuous_const.sub (EuclideanSpace.proj (1 : Fin 2)).continuous.abs)

private theorem width_pos {z : E2} (hz : z ∈ lobeTube) : 0 < width z :=
  mul_pos (sub_pos.mpr hz.1) (sub_pos.mpr hz.2)

private theorem width_eq_zero {z : E2} (hz : z ∈ lobeBox) (hn : z ∉ lobeTube) : width z = 0 :=
  (mul_eq_zero).mpr ((not_and_or.mp hn).imp
    (fun h => sub_eq_zero.mpr (hz.1.antisymm (le_of_not_gt h)).symm)
    (fun h => sub_eq_zero.mpr (hz.2.antisymm (le_of_not_gt h)).symm))

private theorem germ_zero_in_box {z : E2} (hz : z ∈ lobeBox) (h : torusGerm z = 0) :
    coord 0 z = 2 ∧ coord 1 z = 0 := by
  have hb : -(1 / 4) ≤ z 0 - 2 ∧ z 0 - 2 ≤ 1 / 4 := abs_le.mp hz.1
  obtain ⟨hy, m, hm₁, hm₂, hx⟩ := mem_torusPoints_of_torusGerm_eq_zero
    (j := 1) (show 1 / 2 < z 0 by linarith) (show z 0 < 2 * (1 : ℕ) + 1 / 2 by
      norm_num; linarith) h
  have hm : m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl
  · norm_num at hx
    exact False.elim (by linarith)
  · exact ⟨by simpa using hx, hy⟩

private def lobe : C(E2, OnePoint E2) :=
  extendByConstant isClosed_lobeBox
    ⟨fun z => radialValue (torusGerm z) (width z),
      continuous_radialValue (contDiff_torusGerm.continuous.comp continuous_subtypeVal)
        (continuous_width.comp continuous_subtypeVal) fun z hd hg =>
          let ⟨hx, hy⟩ := germ_zero_in_box z.property hg
          (width_pos (show z.val ∈ lobeTube from by
            change |coord 0 z.val - 2| < 1 / 4 ∧ |coord 1 z.val| < 1 / 4
            rw [hx, hy]
            norm_num)).ne' hd⟩
    OnePoint.infty fun z hz => by
      have hn : z.val ∉ lobeTube := fun ht =>
        hz (interior_maximal lobeTube_subset_box isOpen_lobeTube ht)
      simp [radialValue, width_eq_zero z.property hn]

private theorem lobe_of_mem {z : E2} (hz : z ∈ lobeTube) :
    lobe z = (((width z)⁻¹ • torusGerm z : E2) : OnePoint E2) := by
  rw [lobe, extendByConstant_apply_of_mem _ _ _ _ (lobeTube_subset_box hz)]
  simp [radialValue, (width_pos hz).ne']

private theorem lobe_of_notMem {z : E2} (hz : z ∉ lobeTube) : lobe z = OnePoint.infty := by
  by_cases hb : z ∈ lobeBox
  · rw [lobe, extendByConstant_apply_of_mem _ _ _ _ hb]
    simp [radialValue, width_eq_zero hb hz]
  · exact extendByConstant_apply_of_notMem _ _ _ _ hb

private def fold (t : unitInterval) (z : E2) : E2 :=
  !₂[3 / 2 + |coord 0 z - 3 / 2| + (1 - (t : ℝ)), coord 1 z]

private theorem continuous_fold : Continuous fun z : unitInterval × E2 => fold z.1 z.2 :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isInducing.continuous_iff.mpr
    (continuous_pi fun i => by
      fin_cases i
      · exact (continuous_const.add
          (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd).sub
            continuous_const).abs).add
          (continuous_const.sub (continuous_subtypeVal.comp continuous_fst))
      · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd)

private theorem germ_fold_one (z : E2) : torusGerm (fold 1 z) = torusGerm z := by
  ext i
  fin_cases i
  · change Real.sin ((3 / 2 + |coord 0 z - 3 / 2| + (1 - (1 : ℝ))) * Real.pi) =
      Real.sin (coord 0 z * Real.pi)
    by_cases hx : 3 / 2 ≤ coord 0 z
    · rw [abs_of_nonneg (sub_nonneg.mpr hx)]
      congr 1
      ring
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hx))]
      have he : (3 / 2 + -(coord 0 z - 3 / 2) + (1 - (1 : ℝ))) * Real.pi =
          (Real.pi - coord 0 z * Real.pi) + 2 * Real.pi := by ring
      rw [he, Real.sin_add_two_pi, Real.sin_pi_sub]
  · rfl

/-- The signed points bounding the segment from `(1,0)` to `(2,0)`
(X l.8164–8169). -/
@[expose] def surface : SurfaceData E2 := ⟨torusPoints 1, torusGerm⟩

/-- The initial tubes are disjoint strips about the two endpoints of the arc,
with a common vertical bound (F l.220–228, X l.8164–8169). -/
def tube : Set E2 := fold 1 ⁻¹' lobeTube

/-- Inverse image of the single lobe at the end of the fold gives two
disjoint rectangular tubes (F l.220–228, X l.8164–8169). -/
theorem mem_tube_iff {z : E2} : z ∈ tube ↔
    (|z 0 - 1| < 1 / 4 ∨ |z 0 - 2| < 1 / 4) ∧ |z 1| < 1 / 4 := by
  change |(3 / 2 + |z 0 - 3 / 2| + (1 - (1 : ℝ))) - 2| < 1 / 4 ∧ _ ↔ _
  by_cases hx : 3 / 2 ≤ z 0
  · rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    have he : 3 / 2 + (z 0 - 3 / 2) + (1 - (1 : ℝ)) - 2 = z 0 - 2 := by ring
    rw [he]
    exact and_congr_left fun _ => or_iff_right (fun h => by linarith [(abs_lt.mp h).2]) |>.symm
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hx))]
    have he : 3 / 2 + -(z 0 - 3 / 2) + (1 - (1 : ℝ)) - 2 = -(z 0 - 1) := by ring
    rw [he, abs_neg]
    exact and_congr_left fun _ => or_iff_left (fun h => by linarith [(abs_lt.mp h).1]) |>.symm

private theorem carrier_subset_tube : surface.carrier ⊆ tube := by
  rintro z ⟨hy, m, hm₁, hm₂, hx⟩
  have hm : m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl
  · norm_num [mem_tube_iff, hx, hy]
  · norm_num [mem_tube_iff, hx, hy]

private theorem mem_carrier_of_germ_zero {z : E2} (hz : z ∈ tube) (h : torusGerm z = 0) :
    z ∈ surface.carrier := by
  obtain ⟨hx | hx, _⟩ := mem_tube_iff.mp hz
  · exact mem_torusPoints_of_torusGerm_eq_zero (by linarith [(abs_lt.mp hx).1])
      (by norm_num; linarith [(abs_lt.mp hx).2]) h
  · exact mem_torusPoints_of_torusGerm_eq_zero (by linarith [(abs_lt.mp hx).1])
      (by norm_num; linarith [(abs_lt.mp hx).2]) h

/-- The collapse stays at infinity throughout the homotopy off the open rectangle
around the joining arc (X l.8164–8169, F l.220–228). -/
private theorem stationary (t : unitInterval) (z : E2)
    (hz : ¬ (|z 0 - 3 / 2| < 3 / 4 ∧ |z 1| < 1 / 4)) :
    lobe (fold t z) = OnePoint.infty := by
  apply lobe_of_notMem
  intro ht
  change |3 / 2 + |z 0 - 3 / 2| + (1 - (t : ℝ)) - 2| < 1 / 4 ∧ |z 1| < 1 / 4 at ht
  exact hz ⟨by linarith [(abs_lt.mp ht.1).2, t.property.2], ht.2⟩

/-- The lift of the actual oriented normal maps on the two disjoint tubes.
The entire path factors through the normal sphere and the chosen generator
of the integral target (X l.231–237, 8164–8169, F l.220–228). -/
def lift (T : ThomModel) : FramedLift T surface where
  collapse := ⟨fun z => lobe (fold 1 z), lobe.continuous.comp
    (continuous_fold.comp (continuous_const.prodMk continuous_id))⟩
  tube := tube
  isOpen_tube := isOpen_lobeTube.preimage
    (continuous_fold.comp (continuous_const.prodMk continuous_id))
  carrier_subset := carrier_subset_tube
  normal z hz := ⟨(width (fold 1 z))⁻¹, inv_pos.mpr (width_pos hz), by
    change lobe (fold 1 z) = ↑((width (fold 1 z))⁻¹ • torusGerm z)
    rw [lobe_of_mem hz, germ_fold_one]⟩
  zero_fiber := by
    ext z
    change lobe (fold 1 z) = ↑(0 : E2) ↔ z ∈ surface.carrier
    by_cases hz : z ∈ tube
    · rw [lobe_of_mem hz, OnePoint.coe_eq_coe, germ_fold_one]
      simpa [(width_pos hz).ne'] using
        ⟨mem_carrier_of_germ_zero hz, torusGerm_eq_zero⟩
    · rw [lobe_of_notMem hz]
      exact ⟨fun h => (OnePoint.infty_ne_coe _ h).elim,
        fun h => (hz (carrier_subset_tube h)).elim⟩
  outside _ hz := lobe_of_notMem hz
  path :=
    { toContinuousMap := ⟨fun z => T.sphere (lobe (fold z.1 z.2)),
        T.sphere.continuous.comp (lobe.continuous.comp continuous_fold)⟩
      map_zero_left := fun z =>
        (congrArg T.sphere (lobe_of_notMem (show fold 0 z ∉ lobeTube from fun h => by
          change |3 / 2 + |z 0 - 3 / 2| + (1 - (0 : ℝ)) - 2| < 1 / 4 ∧ _ at h
          linarith [(abs_lt.mp h.1).2, abs_nonneg (z 0 - 3 / 2)]))).trans T.sphere_infty
      map_one_left := fun _ => rfl }

/-- The lift uses the two endpoint tubes of this disk construction
(F l.220–228, X l.8164–8169). -/
theorem lift_tube (T : ThomModel) : (lift T).tube = tube := by simp only [lift]

/-- All times on the exterior of the disk rectangle read the same chosen
zero cocycle (X l.8164–8169, F l.220–228). -/
theorem lift_path_off (T : ThomModel) (t : unitInterval) (z : E2)
    (hz : ¬ (|z 0 - 3 / 2| < 3 / 4 ∧ |z 1| < 1 / 4)) : (lift T).path (t, z) = T.zero :=
  (congrArg T.sphere (stationary t z hz)).trans T.sphere_infty

/-- Reflect the transverse disk about the midpoint between the two opposite
torus sheets (X l.1841–1847, F l.245–250). -/
def reflectPair : C(E2, E2) :=
  ⟨fun z => !₂[3 - coord 0 z, coord 1 z],
    (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isInducing.continuous_iff.mpr
      (continuous_pi fun i => by
        fin_cases i
        · exact continuous_const.sub (EuclideanSpace.proj (0 : Fin 2)).continuous
        · exact (EuclideanSpace.proj (1 : Fin 2)).continuous)⟩

private theorem fold_reflectPair (t : unitInterval) (z : E2) :
    fold t (reflectPair z) = fold t z := by
  have hx : 3 - coord 0 z - 3 / 2 = -(coord 0 z - 3 / 2) := by ring
  change !₂[3 / 2 + |3 - coord 0 z - 3 / 2| + (1 - (t : ℝ)), coord 1 z] = _
  rw [hx, abs_neg]
  rfl

/-- Exchanging the sheets preserves the entire relative Thom lift, including
the path at every intermediate time (X l.1841–1847, F l.943–962). -/
theorem lift_reflectPair (T : ThomModel) (t : unitInterval) (z : E2) :
    (lift T).collapse (reflectPair z) = (lift T).collapse z ∧
      (lift T).path (t, reflectPair z) = (lift T).path (t, z) :=
  ⟨congrArg lobe (fold_reflectPair 1 z),
    congrArg (fun w => T.sphere (lobe w)) (fold_reflectPair t z)⟩

end ExoticS4.TorusPairDisk
