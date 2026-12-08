import ExoticS4.Paper.Manifold.GenusTwoPantsEnds
import ExoticS4.Paper.Manifold.SatelliteSectorCollapse
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# An explicit collapse of the planar external satellite sector

The logarithmic coordinates used for the actual rectangular end extend over the
slit plane. Conjugating the radial square collapse in this chart gives a supported
planar comparison with a prescribed approach direction (X l.652–656, 864–883).
-/

open Filter Metric Set Topology
open scoped ContDiff Manifold
open scoped Classical

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open SectorCollapse

/-- Angular half-width of the rectangular sector around the separating chord. -/
def aperture := Real.arccos (1/4)
theorem aperture_pos : 0 < aperture := Real.arccos_pos.mpr (by norm_num)

/-- Logarithmic radial half-width of the external sector. -/
def reach := Real.log (5/3)
theorem reach_pos : 0 < reach := Real.log_pos (by norm_num)

/-- Planar exponential coordinates for the external rectangular sector. -/
def sectorMap (v : ℝ × ℝ) : ℂ :=
  (Real.exp (reach*v.2) : ℂ)*(Circle.exp (aperture*v.1) : ℂ)

theorem sector_cont : Continuous sectorMap := by unfold sectorMap; fun_prop

/-- The closed external sector removed from the physical cut-cylinder coordinates. -/
def sector := sectorMap '' closedBall (0 : ℝ × ℝ) 1


private abbrev Plane := ℝ × ℝ
private def encode (x : Plane) : ℂ := ⟨reach*x.2,aperture*x.1⟩
private def decode (z : ℂ) : Plane := (z.im/aperture,z.re/reach)

private theorem decode_encode (x : Plane) : decode (encode x) = x := by
  ext <;> simp [decode, encode, aperture_pos.ne', reach_pos.ne']

private theorem encode_decode (z : ℂ) : encode (decode z) = z := by
  apply Complex.ext <;> dsimp [decode, encode] <;> field_simp [aperture_pos.ne', reach_pos.ne']

private theorem sector_exp (x : Plane) : sectorMap x = Complex.exp (encode x) := by
  rw [sectorMap, Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [encode]

/-- Recover logarithmic height and angle from the physical punctured-plane coordinate. -/
def sectorRead (z : ℂ) : ℝ × ℝ := decode (Complex.log z)

private def sectorWindow := {x : Plane | |aperture*x.1| < Real.pi}

private theorem map_slit {x : Plane} (hx : x ∈ sectorWindow) : sectorMap x ∈ Complex.slitPlane := by
  rw [sector_exp]
  exact Complex.expOpenPartialHomeomorph.map_source (abs_lt.mp hx)

private theorem read_map {x : Plane} (hx : x ∈ sectorWindow) : sectorRead (sectorMap x) = x := by
  rw [sectorRead, sector_exp, Complex.log_exp (abs_lt.mp hx).1 (abs_lt.mp hx).2.le, decode_encode]

private theorem map_read {z : ℂ} (hz : z ∈ Complex.slitPlane) : sectorMap (sectorRead z) = z := by
  rw [sector_exp, sectorRead, encode_decode, Complex.exp_log (Complex.slitPlane_ne_zero hz)]

private theorem read_window {z : ℂ} (hz : z ∈ Complex.slitPlane) : sectorRead z ∈ sectorWindow := by
  have H := Complex.expOpenPartialHomeomorph.map_target hz
  change (Complex.log z).im ∈ Ioo (-Real.pi) Real.pi at H
  change |aperture*((Complex.log z).im/aperture)| < Real.pi
  rw [show aperture * ((Complex.log z).im / aperture) = (Complex.log z).im by field_simp [aperture_pos.ne']]
  exact abs_lt.mpr H

private theorem sector_smooth : ContDiff ℝ ∞ sectorMap := by
  have h : sectorMap = Complex.exp ∘ encode := funext sector_exp
  rw [h]
  apply (Complex.contDiff_exp (𝕜:=ℝ)).comp
  change ContDiff ℝ ∞ (fun x : Plane ↦ Complex.equivRealProdCLM.symm (reach*x.2,aperture*x.1))
  apply Complex.equivRealProdCLM.symm.contDiff.comp
  fun_prop

private theorem read_smooth : ContDiffOn ℝ ∞ sectorRead Complex.slitPlane := by
  intro z hz
  have h := (Complex.contDiffAt_log (n:=∞) hz).restrict_scalars ℝ
  exact ((Complex.imCLM.contDiff.contDiffAt.comp z h).div_const _ |>.prodMk
    ((Complex.reCLM.contDiff.contDiffAt.comp z h).div_const _)).contDiffWithinAt

private theorem small_window {x : Plane} (hx : ‖x‖ ≤ 6/5) : x ∈ sectorWindow := by
  have hp : aperture < Real.pi/2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  have ht : |x.1| ≤ 6/5 := (le_max_left _ _).trans hx
  change |aperture*x.1| < Real.pi
  rw [abs_mul, abs_of_pos aperture_pos]
  nlinarith [mul_le_mul_of_nonneg_left ht aperture_pos.le, Real.pi_pos]

/-- The native logarithmic angle and height are recovered throughout the transition square. -/
theorem sectorRead_sectorMap {x : ℝ × ℝ} (hx : ‖x‖ ≤ 6/5) : sectorRead (sectorMap x) = x :=
  read_map (small_window hx)

theorem sectorMap_ne_zero (x : ℝ × ℝ) : sectorMap x ≠ 0 := by
  rw [sector_exp]
  exact Complex.exp_ne_zero _

/-- The compact support containing the planar sector and the whole transition region. -/
private def supportBox := sectorMap '' closedBall (0 : Plane) (6/5)

private theorem support_closed : IsClosed supportBox := ((isCompact_closedBall _ _).image sector_cont).isClosed

private theorem support_slit : supportBox ⊆ Complex.slitPlane := by
  rintro _ ⟨x,hx,rfl⟩
  exact map_slit (small_window (by simpa using hx))

/-- The collapse of the planar satellite sector, extended by the identity off its chart. -/
def sectorCollapse (z : ℂ) : ℂ := if z ∈ Complex.slitPlane then sectorMap (collapse (sectorRead z)) else z

private theorem collapse_fixed_off {z : ℂ} (hz : z ∉ supportBox) : sectorCollapse z = z := by
  by_cases hm : z ∈ Complex.slitPlane
  · have hh : 6/5 ≤ ‖sectorRead z‖ := by
      by_contra! h
      exact hz ⟨sectorRead z, by simpa using h.le, map_read hm⟩
    simp [sectorCollapse, hm, collapse_fixed _ hh, map_read hm]
  · simp [sectorCollapse, hm]

/-- The compact planar change is smooth even across the slit of its logarithm. -/
theorem sectorCollapse_smooth : ContDiff ℝ ∞ sectorCollapse := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ Complex.slitPlane
  · have h := sector_smooth.contDiffAt.comp z (collapse_smooth.contDiffAt.comp z
      ((read_smooth z hz).contDiffAt (Complex.isOpen_slitPlane.mem_nhds hz)))
    apply h.congr_of_eventuallyEq
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with y hy
    simp [sectorCollapse, hy]
  · apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [support_closed.isOpen_compl.mem_nhds (show z ∉ supportBox from fun h ↦ hz (support_slit h))] with y hy
    exact collapse_fixed_off hy

private theorem collapse_window {x : Plane} (hx : x ∈ sectorWindow) : collapse x ∈ sectorWindow := by
  by_cases h : 6/5 ≤ ‖x‖
  · rwa [collapse_fixed _ h]
  · apply small_window
    rw [collapse, norm_smul, Real.norm_of_nonneg (weight_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (le_of_not_ge h)

/-- In the actual sector chart the planar collapse preserves every logarithmic approach
ray with its exact positive multiplier. -/
theorem sectorCollapse_coordinates (x : ℝ × ℝ) (hx : |aperture*x.1| < Real.pi) :
    sectorRead (sectorCollapse (sectorMap x)) = weight x • x := by
  rw [sectorCollapse, ite_eq_left (map_slit hx), read_map hx, read_map (collapse_window hx)]
  rfl

private theorem sectorCollapse_mem_slit {z : ℂ} : sectorCollapse z ∈ Complex.slitPlane ↔ z ∈ Complex.slitPlane := by
  by_cases hz : z ∈ Complex.slitPlane
  · exact iff_of_true (by rw [sectorCollapse, ite_eq_left hz]; exact map_slit (collapse_window (read_window hz))) hz
  · simp [sectorCollapse, hz]

private theorem in_sector {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ∈ sector ↔ ‖sectorRead z‖ ≤ 1 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h : ‖x‖ ≤ 1 := by simpa using (show x ∈ closedBall (0 : Plane) 1 from hx)
    rwa [read_map (small_window (by linarith))]
  · intro h
    exact ⟨sectorRead z, (show sectorRead z ∈ closedBall (0 : Plane) 1 by simpa using h), map_read hz⟩

/-- The unique nonsingleton fiber in the plane is the actual closed external sector. -/
theorem sectorCollapse_eq_one (z : ℂ) : sectorCollapse z = 1 ↔ z ∈ sector := by
  have h₀ : sectorMap 0 = 1 := by simp [sectorMap]
  have hw : (0 : Plane) ∈ sectorWindow := small_window (by norm_num)
  have h₁ : (1:ℂ) ∈ Complex.slitPlane := h₀ ▸ map_slit hw
  constructor
  · intro h
    have hz := sectorCollapse_mem_slit.mp (h ▸ h₁)
    rw [← map_read hz, sectorCollapse, ite_eq_left (map_slit (read_window hz)), read_map (read_window hz), ← h₀] at h
    have hh := congrArg sectorRead h
    rw [read_map (collapse_window (read_window hz)), read_map hw] at hh
    exact (in_sector hz).mpr ((collapse_eq_zero _).mp hh)
  · rintro ⟨x,hx,rfl⟩
    have hn : ‖x‖ ≤ 1 := by simpa using (show x ∈ closedBall (0 : Plane) 1 from hx)
    have h := small_window (x:=x) (by linarith)
    rw [sectorCollapse, ite_eq_left (map_slit h), read_map h, (collapse_eq_zero _).mpr hn, h₀]

/-- Every point of the plane has a preimage, including the collapsed external puncture. -/
theorem sectorCollapse_surjective : Function.Surjective sectorCollapse := by
  intro y
  by_cases hy : y ∈ Complex.slitPlane
  · obtain ⟨x,hx⟩ := collapse_surjective (sectorRead y)
    have hw : x ∈ sectorWindow := by
      by_cases h : 6/5 ≤ ‖x‖
      · rw [collapse_fixed _ h] at hx
        exact hx ▸ read_window hy
      · exact small_window (le_of_not_ge h)
    exact ⟨sectorMap x, by rw [sectorCollapse, ite_eq_left (map_slit hw), read_map hw, hx, map_read hy]⟩
  · exact ⟨y, by simp [sectorCollapse, hy]⟩

/-- Distinct exterior points remain distinct under the smooth collapse. -/
theorem sectorCollapse_injOn : InjOn sectorCollapse sectorᶜ := by
  intro x hx y hy h
  have hs : x ∈ Complex.slitPlane ↔ y ∈ Complex.slitPlane := by
    rw [← sectorCollapse_mem_slit, h, sectorCollapse_mem_slit]
  by_cases h₁ : x ∈ Complex.slitPlane
  · have h₂ := hs.mp h₁
    rw [sectorCollapse, ite_eq_left h₁, sectorCollapse, ite_eq_left h₂] at h
    have hh := congrArg sectorRead h
    rw [read_map (collapse_window (read_window h₁)), read_map (collapse_window (read_window h₂))] at hh
    have hv := collapse_injOn (not_le.mp (fun h ↦ hx ((in_sector h₁).mpr h)))
      (not_le.mp (fun h ↦ hy ((in_sector h₂).mpr h))) hh
    simpa [map_read h₁, map_read h₂] using congrArg sectorMap hv
  · simpa [sectorCollapse, h₁, mt hs.mpr h₁] using h

private def logChart : OpenPartialHomeomorph Plane ℂ where
  toFun := sectorMap
  invFun := sectorRead
  source := sectorWindow
  target := Complex.slitPlane
  map_source' _ := map_slit
  map_target' _ := read_window
  left_inv' _ := read_map
  right_inv' _ := map_read
  open_source := isOpen_lt ((continuous_const.mul continuous_fst).abs) continuous_const
  open_target := Complex.isOpen_slitPlane
  continuousOn_toFun := sector_cont.continuousOn
  continuousOn_invFun := read_smooth.continuousOn

private def logDiffeo : PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) Plane ℂ ∞ :=
  TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph logChart sector_smooth.contDiffOn read_smooth

/-- The exterior of the whole planar sector has a smooth local inverse at every point. -/
theorem sectorCollapse_local {z : ℂ} (hz : z ∉ sector) :
    IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ sectorCollapse z := by
  by_cases hm : z ∈ Complex.slitPlane
  · have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Plane) ∞ sectorRead z :=
      logDiffeo.symm.isLocalDiffeomorphAt _ _ _ hm
    have h₂ := collapse_local (not_le.mp (fun h ↦ hz ((in_sector hm).mpr h)))
    have h₃ : IsLocalDiffeomorphAt 𝓘(ℝ,Plane) 𝓘(ℝ,ℂ) ∞ sectorMap (collapse (sectorRead z)) :=
      logDiffeo.isLocalDiffeomorphAt _ _ _ (collapse_window (read_window hm))
    have h₁₂ := IsLocalDiffeomorphAt.comp (hf:=h₁) (hg:=h₂)
    apply (IsLocalDiffeomorphAt.comp (hf:=h₁₂) (hg:=h₃)).congr_of_eventuallyEq
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hm] with y hy
    simp [sectorCollapse, hy]
  · apply ((Diffeomorph.refl 𝓘(ℝ,ℂ) ℂ ∞).isLocalDiffeomorph z).congr_of_eventuallyEq
    filter_upwards [support_closed.isOpen_compl.mem_nhds (show z ∉ supportBox from fun h ↦ hm (support_slit h))] with y hy
    exact collapse_fixed_off hy

private theorem support_annulus : supportBox ⊆ {z : ℂ | 1/2 < ‖z‖ ∧ ‖z‖ < 2} := by
  rintro _ ⟨x,hx,rfl⟩
  have hn : ‖x‖ ≤ 6/5 := by simpa using hx
  have ht := abs_le.mp ((le_max_right |x.1| |x.2|).trans hn)
  have hlog := Real.log_lt_log (show (0:ℝ) < (5/3)^6 by norm_num) (show (5/3:ℝ)^6 < 2^5 by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlog
  have h : reach*(6/5) < Real.log 2 := by dsimp [reach]; norm_num at hlog; linarith
  change 1/2 < ‖sectorMap x‖ ∧ ‖sectorMap x‖ < 2
  have hn' : ‖sectorMap x‖ = Real.exp (reach*x.2) := by
    rw [sector_exp, Complex.norm_exp]; rfl
  rw [hn', ← Real.log_lt_iff_lt_exp (by norm_num), ← Real.lt_log_iff_exp_lt (by norm_num)]
  have hi : Real.log (1/2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [hi]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left ht.1 reach_pos.le],
    by nlinarith [mul_le_mul_of_nonneg_left ht.2 reach_pos.le]⟩

/-- The whole closed domain of the external bank maps into the middle radial annulus. -/
theorem sectorMap_norm_bounds {x : ℝ × ℝ} (hx : ‖x‖ ≤ 6/5) :
    1/2 < ‖sectorMap x‖ ∧ ‖sectorMap x‖ < 2 :=
  support_annulus ⟨x,by simpa using hx,rfl⟩

/-- Neither self-meridian bank is changed by the explicit collapse. -/
theorem sectorCollapse_fixed_ends (z : ℂ) (hz : ‖z‖ ≤ 1/2 ∨ 2 ≤ ‖z‖) : sectorCollapse z = z := by
  apply collapse_fixed_off
  intro h
  obtain ⟨hl,hu⟩ := support_annulus h
  rcases hz with h|h <;> linarith

private theorem collapse_zero_iff (z : ℂ) : sectorCollapse z = 0 ↔ z = 0 := by
  by_cases hz : z ∈ Complex.slitPlane
  · exact iff_of_false (Complex.slitPlane_ne_zero (sectorCollapse_mem_slit.mpr hz)) (Complex.slitPlane_ne_zero hz)
  · simp [sectorCollapse, hz]

/-- The twice-punctured cylinder plane with its rectangular external sector excised. -/
def sectorPants : TopologicalSpace.Opens ℂ :=
  ⟨{z : ℂ | z ≠ 0 ∧ z ∉ sector},
    isOpen_ne_fun continuous_id continuous_const |>.inter (((isCompact_closedBall _ _).image sector_cont).isClosed.isOpen_compl)⟩

private def puncturedCollapse (x : sectorPants) : StandardMarking.planarPants :=
  ⟨sectorCollapse x.val, (collapse_zero_iff _).not.mpr x.property.1, (sectorCollapse_eq_one _).not.mpr x.property.2⟩

/-- The explicit sector collapse is a global diffeomorphism between the two punctured
planar domains, with their inherited real smooth structures. -/
def sectorPantsDiffeomorph : sectorPants ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ StandardMarking.planarPants := by
  have hl : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ puncturedCollapse := by
    intro x
    have h₁ := TauCeti.isLocalDiffeomorph_subtype_val (I:=𝓘(ℝ,ℂ)) (n:=∞) x
    have h₂ := sectorCollapse_local x.property.2
    apply IsLocalDiffeomorphAt.of_comp_left (f := (Subtype.val : StandardMarking.planarPants → ℂ))
      (IsLocalDiffeomorphAt.comp (hf:=h₁) (hg:=h₂)) (TauCeti.isLocalDiffeomorph_subtype_val _)
    exact (sectorCollapse_smooth.continuous.comp continuous_subtypeVal).subtype_mk _ |>.continuousAt
  apply hl.diffeomorphOfBijective
  constructor
  · intro x y he
    exact Subtype.ext (sectorCollapse_injOn x.property.2 y.property.2 (congrArg Subtype.val he))
  · intro y
    obtain ⟨x,hx⟩ := sectorCollapse_surjective y.val
    have hy : sectorCollapse x ≠ 0 ∧ sectorCollapse x ≠ 1 := hx ▸ y.property
    exact ⟨⟨x,(collapse_zero_iff _).not.mp hy.1,(sectorCollapse_eq_one _).not.mp hy.2⟩,Subtype.ext hx⟩

theorem sectorPantsDiffeomorph_apply (x : sectorPants) :
    (sectorPantsDiffeomorph x).val = sectorCollapse x.val := rfl

/-- A positive logarithmic parallel of the square in a specified perimeter direction. -/
def sectorParallel (v : sphere (0 : ℝ × ℝ) 1) (r : Ioc (1 : ℝ) (6/5)) : sectorPants := by
  have hv : ‖v.val‖ = 1 := by simp
  have hr : 0 < r.val := lt_trans zero_lt_one r.property.1
  have hn : ‖r.val • v.val‖ = r.val := by rw [norm_smul, Real.norm_of_nonneg hr.le, hv, mul_one]
  have hw := small_window (x:=r.val • v.val) (hn.le.trans r.property.2)
  refine ⟨sectorMap (r.val • v.val),Complex.slitPlane_ne_zero (map_slit hw),?_⟩
  rw [in_sector (map_slit hw), read_map hw, hn]
  exact not_le.mpr r.property.1

/-- The direction and radial distance of the normalized external parallel before the Möbius map. -/
theorem sectorParallel_coordinates (v : sphere (0 : ℝ × ℝ) 1) (r : Ioc (1 : ℝ) (6/5)) :
    sectorRead (sectorPantsDiffeomorph (sectorParallel v r)).val =
      (r.val * weight (r.val • v.val)) • v.val := by
  have hv : ‖v.val‖ = 1 := by simp
  have hw : ‖r.val • v.val‖ ≤ 6/5 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [r.property.1]), hv, mul_one]
    exact r.property.2
  rw [sectorPantsDiffeomorph_apply]
  change sectorRead (sectorCollapse (sectorMap _)) = _
  rw [sectorCollapse_coordinates _ (small_window hw), smul_smul, mul_comm]

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
