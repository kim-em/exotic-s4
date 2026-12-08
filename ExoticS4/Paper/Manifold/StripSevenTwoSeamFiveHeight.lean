import ExoticS4.Paper.Manifold.SeamFiveRayTaper
import ExoticS4.Paper.Manifold.StripSevenTwoReceivingHeight

/-!
# Native seam-five height along the entire 5|0 crossing

In the stationary chart the connector contracts the fiber along its
incoming ray about `-1` and fixes its physical base. The directional
taper comparison therefore forces its seam-five height to diverge on
the actual rounded-bar overlap (X l.589–605, 640–648, 692–711).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.StripSevenTwoConnector

open BarPantsCollar

/-- Fraction of the incoming physical displacement retained at crossing time `t`. -/
def rayFraction (d : Entry) (level : ℝ) (t : I) : I :=
  let n := ‖normal d.val‖
  let r := receivingRadius d.val level
  let v := AffineMap.lineMap n r (t : ℝ)
  have hn : 0 < n := norm_pos_iff.mpr (normal_ne_zero _)
  have hr : 0 < r := (receivingRadius_mem _ _).1
  have hle : r ≤ n := (receivingRadius_lt_normal d level).le
  have hv : v ∈ Icc 0 n := (convex_Icc 0 n).lineMap_mem ⟨hn.le,le_rfl⟩ ⟨hr.le,hle⟩ t.property
  ⟨v/n,div_nonneg hv.1 hn.le,(div_le_one hn).mpr hv.2⟩

/-- The measured physical displacement from the exchanged puncture is a
real contraction of the incoming stationary displacement, at every time. -/
theorem stationaryFiber_eq_ray (d : Entry) (level : ℝ) (t : I) :
    stationaryFiber d level t = -1 + ((rayFraction d level t : ℝ) : ℂ) * ((seamFiveCoord d.val).1 + 1) := by
  let n := normal d.val
  let R := seamZeroRadius (sheet d.val)
  let v := AffineMap.lineMap ‖n‖ (receivingRadius d.val level) (t : ℝ)
  let u := ((target d.val level).1 : ℂ)
  have hn : (‖n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (normal_ne_zero _))
  have hu : (‖n‖ : ℂ) * u = n := mul_div_cancel₀ _ hn
  have hs : sheet d.val ≠ 1 := fun h ↦ by
    have hh := sheet_re d.val
    rw [h,Complex.one_re] at hh
    linarith
  have hR : R ≠ 0 := seamZeroRadius_ne_zero hs
  have hf : (seamFiveCoord d.val).1 + 1 = -(R * ((‖n‖ : ℂ)*u)) := by
    rw [hu]
    change _ = -(R * ((-(seamFiveCoord d.val).1-1)/R))
    rw [mul_div_cancel₀ _ hR]
    ring
  change -(1+R*((v : ℂ)*u)) = -1 + ((v/‖n‖ : ℝ) : ℂ) * _
  rw [hf,Complex.ofReal_div]
  field_simp [hn]
  ring

private def displacement (d : Domain) : ℂ := (seamFiveCoord d).1 + 1

private theorem displacement_ne (d : Domain) : displacement d ≠ 0 := by
  intro h
  have he : (seamFiveCoord d).1 = -1 := by change (seamFiveCoord d).1+1 = 0 at h; linear_combination h
  exact (seamFiveCoord_mem d).1 (by simp [punctures,he])

private def direction (d : Domain) : Circle := PantsShear.circlePhase (displacement d) (displacement_ne d)

private theorem fiber_eq_polar (d : Domain) :
    (seamFiveCoord d).1 = -1 + (‖displacement d‖ : ℂ) * direction d := by
  have h : (‖displacement d‖ : ℂ) * direction d = displacement d :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (displacement_ne d)))
  rw [h,displacement]
  ring

/-- Every eventual native seam-five representative of the physical path
has divergent height as the entering pants approaches one at divergent height. -/
theorem seamFive_height {ι : Type*} {l : Filter ι} (d : ι → Entry) (level : ι → ℝ)
    (t : ι → I) (q : ι → Domain) (hz : Tendsto (fun j ↦ ((d j).val.2.1 : ℂ)) l (𝓝 1))
    (hh : Tendsto (fun j ↦ (d j).val.2.2) l atTop)
    (he : ∀ᶠ j in l, path (d j) (level j) (t j) = seamFiveCollar (q j)) :
    Tendsto (fun j ↦ (q j).2.2) l atTop := by
  let p := fun j ↦ (d j).val
  have hr : Tendsto (fun j ↦ ‖displacement (p j)‖) l (𝓝 0) := by
    change Tendsto (fun j ↦ ‖seamFiveFiberMap (d j).val.2.1 + 1‖) l (𝓝 0)
    simpa only [neg_add_cancel, norm_zero] using ((fiber_at_one hz).add_const 1).norm
  apply SeamFiveRay.height_of_coordinates (fun j ↦ direction (p j)) (fun j ↦ ‖displacement (p j)‖)
    (fun j ↦ rayFraction (d j) (level j) (t j)) p q hr (.of_forall fun j ↦ norm_pos_iff.mpr (displacement_ne _)) hh
  filter_upwards [he] with j hj
  obtain ⟨_,ht,hpath⟩ := path_stationary_coordinates (d j) (level j) (t j)
  have hq := (congrArg seamFiveChart.symm (seamFiveParam_apply (q j)).symm).symm
  have hcoords := seamFiveChart.symm.injOn ht (seamFiveImage_subset_target (seamFiveCoord_mem (q j)))
    (hpath.symm.trans (hj.trans hq))
  have hb := congrArg Prod.snd hcoords
  refine ⟨fiber_eq_polar _,?_,hb⟩
  rw [← congrArg Prod.fst hcoords]
  change stationaryFiber (d j) (level j) (t j) = _
  rw [stationaryFiber_eq_ray, show (seamFiveCoord (d j).val).1 + 1 = (‖displacement (p j)‖ : ℂ) * direction (p j) by
    rw [fiber_eq_polar (p j)]; ring]
  push_cast
  ring

end ExoticS4.KnotBar.StripSevenTwoConnector

namespace ExoticS4.KnotBar.FourBarAttachment

open CableBar BarPantsCollar StripSevenTwoConnector

/-- At the actual polygon-zero strip-seven exit, all native 45 representatives
of the following crossing leave the compact core and have no rounded-bar limit.
The band, receiving level, and time may vary freely. -/
theorem polygonZeroSevenToTwo_seamFive_escape {ι : Type*} {l : Filter ι} [NeBot l]
    (s : ι → cuffRegion fixedCuffBase) (h : ι → Band) (level : ι → ℝ) (t : ι → I) (a b : ℤ)
    (hentry : ∀ j, ‖normal (polygonZeroStripSevenExit a b (s j) (h j))‖ < 5)
    (hd : Tendsto (fun j ↦ cuffDepth (s j)) l (𝓝 0)) (q : ι → Domain)
    (he : ∀ᶠ j in l, path ⟨polygonZeroStripSevenExit a b (s j) (h j),hentry j⟩ (level j) (t j) = seamFiveCollar (q j)) :
    let f := fun j ↦ collar ProductBar.roundedProductBarPiece 1 a b (q j)
    (∀ᶠ j in l, (f j).2 ∉ ProductBar.roundedProductBarPiece.space.core) ∧ ∀ y, ¬ Tendsto f l (𝓝 y) := by
  apply seamFiveNativeBar_escape_of_height q a b
  exact seamFive_height (fun j ↦ ⟨polygonZeroStripSevenExit a b (s j) (h j),hentry j⟩) level t q
    (polygonZeroStripSevenExit_tendsto_one s h a b hd) (outerCableStationaryHeight_tendsto_atTop s hd) he

end ExoticS4.KnotBar.FourBarAttachment
