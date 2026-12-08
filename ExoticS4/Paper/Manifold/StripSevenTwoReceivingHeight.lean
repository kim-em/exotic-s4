import ExoticS4.Paper.Manifold.StripSevenTwoConnector
import ExoticS4.Paper.Manifold.SeamZeroBarFortyFive

/-!
# Receiving heights along the physical 5|0 crossing

The incoming seam-five endpoint misses the full seam-zero attaching
collar. At fixed sheet and phase, the radii of the latter collar fill
an interval starting at zero. Thus every crossing point that lies on
seam zero has height at least the chosen receiving height (X l.618–623,
640–648, 692–711).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.StripSevenTwoConnector

open BarPantsCollar BarAttachment

local notation "Z" => seamZeroFilledChartIn seamZeroNormalDisk le_rfl

private theorem radius_eq (d : Domain) (level : ℝ) :
    receivingRadius d level = seamZeroTaperRadius (‖sheet d - 1‖ ^ 2)
      (fiberSeamRadius (target d 0).2.1 level) := rfl

private theorem radius_strictMono (d : Domain) : StrictMono (receivingRadius d) := by
  intro l L h
  let z := (target d 0).2.1
  have hf : fiberSeamRadius z l < fiberSeamRadius z L :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (unitSigmoid_strictMono h) (by norm_num : (0 : ℝ) < 1 / 16))
      (pantsTaper_pos z.property)
  exact seamZeroTaperRadius_strictMonoOn (sq_nonneg ‖sheet d - 1‖)
    (fiberSeamRadius_pos z.property l) (fiberSeamRadius_pos z.property L) hf

private theorem exists_radius_of_le (d : Domain) (level : ℝ) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ receivingRadius d level) : ∃ t, receivingRadius d t = r := by
  let a := ‖sheet d - 1‖ ^ 2
  let z := (target d 0).2.1
  have ha : 0 < a := by
    have hs : sheet d ≠ 1 := by
      intro h
      have hh := congrArg Complex.re h
      rw [Complex.one_re] at hh
      linarith [sheet_re d]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hs))
  let u := seamZeroUntaperRadius a r
  obtain ⟨hu,hur⟩ := seamZeroTaperRadius_untaper ha.le hr (fun h ↦ (ha.ne' h).elim)
  have ht := fiberSeamRadius_pos z.property level
  have hcompare : seamZeroTaperRadius a u ≤ seamZeroTaperRadius a (fiberSeamRadius z level) := by
    rw [hur]
    exact hle
  have hb : u ≤ fiberSeamRadius z level := ((seamZeroTaperRadius_strictMonoOn ha.le).le_iff_le
    (show u ∈ Ioi 0 from hu) (show fiberSeamRadius z level ∈ Ioi 0 from ht)).mp hcompare
  let c := (1 / 16 : ℝ) * pantsTaper z
  have hc : 0 < c := mul_pos (by norm_num) (pantsTaper_pos z.property)
  have huc : u < c := hb.trans_lt (fiberSeamRadius_lt_bound z.property level)
  refine ⟨unitLogit (u / c),?_⟩
  have he : fiberSeamRadius z (unitLogit (u / c)) = u := by
    rw [fiberSeamRadius,unitSigmoid_unitLogit (div_pos hu hc) ((div_lt_one hc).mpr huc)]
    change (1 / 16 : ℝ) * (u / c) * pantsTaper z = u
    calc
      _ = c * (u / c) := by dsimp [c]; ring
      _ = u := mul_div_cancel₀ _ hc.ne'
  rw [radius_eq,show fiberSeamRadius (target d 0).2.1 (unitLogit (u / c)) = u from he]
  exact hur

/-- At every certified entry, the incoming seam-five radius exceeds every
receiving radius along the fixed negative sheet and phase. -/
theorem receivingRadius_lt_normal (d : Entry) (level : ℝ) :
    receivingRadius d.val level < ‖normal d.val‖ := by
  by_contra! h
  have hn := norm_pos_iff.mpr (normal_ne_zero d.val)
  obtain ⟨u,hu⟩ := exists_radius_of_le d.val level hn h
  have he : path d u 0 = path d u 1 := by
    apply (Z).injOn (path_mem_extended d u 0) (path_mem_extended d u 1)
    rw [path_coordinates,path_coordinates,hu]
    simp
  rw [Path.source,Path.target] at he
  apply disjoint_left.mp disjoint_seamZero_barFortyFive (mem_range_self (target d.val u))
  rw [← he,SeamPair.target_eq_range]
  exact ⟨.inr d.val,rfl⟩

/-- On the seam-zero overlap the native height of every crossing point
is bounded below by the chosen receiving height, at every interpolation time. -/
theorem receivingHeight_le (d : Entry) (level : ℝ) (t : I) (p : Domain)
    (he : path d level t = seamZeroBarCollar p) : level ≤ p.2.2 := by
  have hpair := (path_coordinates d level t).symm.trans ((congrArg (Z) he).trans (seamZeroBarCollar_coordinates p))
  have hs : -(p.2.1 : ℂ) = sheet d.val := (congrArg Prod.snd hpair).symm
  have hz : p.2.1 = (target d.val 0).2.1 := by
    apply Subtype.ext
    change (p.2.1 : ℂ) = -sheet d.val
    linear_combination -hs
  let r := receivingRadius d.val level
  let v := AffineMap.lineMap ‖normal d.val‖ r (t : ℝ)
  have hlo : r ≤ v := (convex_Ici r).lineMap_mem (receivingRadius_lt_normal d level).le (show r ≤ r from le_rfl) t.property
  have hr : 0 < r := (receivingRadius_mem d.val level).1
  have hp : v = receivingRadius d.val p.2.2 := by
    have hh := congrArg (fun q : ℂ × ℂ ↦ ‖q.1‖) hpair
    change ‖(v : ℂ) * _‖ = ‖((seamZeroTaperRadius (‖(-(p.2.1 : ℂ)) - 1‖ ^ 2)
      (fiberSeamRadius p.2.1 p.2.2) : ℝ) : ℂ) * (p.1 : ℂ)‖ at hh
    rw [hs,hz] at hh
    have hrp := (receivingRadius_mem d.val p.2.2).1
    rw [← radius_eq] at hh
    simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hr.le.trans hlo),
      Real.norm_of_nonneg hrp.le,Circle.norm_coe,mul_one] using hh
  exact (radius_strictMono d.val).le_iff_le.mp (hlo.trans_eq hp)

/-- Along any family with receiving heights tending to positive infinity,
arbitrary native seam-zero representatives of the crossing escape their bar. -/
theorem seamZero_bar_escape {ι : Type*} {l : Filter ι} [NeBot l]
    (H : KnotBarPiece) (hH : H.space.IsClosedRays) (a b : ℤ)
    (d : ι → Entry) (level : ι → ℝ) (t : ι → I) (p : ι → Domain)
    (hl : Tendsto level l atTop) (he : ∀ᶠ j in l, path (d j) (level j) (t j) = seamZeroBarCollar (p j)) :
    let q := fun j ↦ collar H 0 a b (p j)
    (∀ᶠ j in l, (q j).2 ∉ H.space.core) ∧ ∀ y, ¬ Tendsto q l (𝓝 y) := by
  apply escape_of_height H hH 0 p a b
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [tendsto_atTop.mp hl R,he] with j hj hj'
  exact hj.trans (receivingHeight_le (d j) (level j) (t j) (p j) hj')

end ExoticS4.KnotBar.StripSevenTwoConnector
