import ExoticS4.Paper.Manifold.SatellitePhysicalPolarCollar
import ExoticS4.Paper.Manifold.SatelliteThreeCollarTargets
import ExoticS4.Paper.Manifold.GenusTwoSmooth

/-!
# Both complete exterior transitions of the physical polar annulus

In the original planar pants coordinates each exterior half-annulus is exactly
the standard genus-two attaching map. This identifies the smooth forward and
inverse coordinate changes on their full open overlaps (X l.652–656, 864–883).
-/

open Set Topology
open scoped unitInterval ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit CornerRounding StandardMarking

private abbrev bank (i : Fin 2) := decide (i=1)
variable (p : ℕ) (hp : Odd p) (n : ℤ)

private theorem signed_source (i : Fin 2) (w : Circle) (t : ℝ) :
    (w,t) ∈ (cuffToPants i 2).source ↔ (if bank i then 0<t else t<0) := by
  rw [cuffToPants_source]
  fin_cases i <;> simp [bank,legFlip,cuffFlip,cuffAngleFlip,pantsLegReversed]

private theorem pants_value (i : Fin 2) (x : Circle × ℝ) (hx : x ∈ (cuffToPants i 2).source) :
    ((cuffToPants i 2 x : planarPants):ℂ) = fromEnd 2 (cuffDisk (legFlip (pantsLegReversed i 2) x)) := by
  let z := cuffToPants i 2 x
  have h := (cuffToPants_eq_iff i 2 x z).mp ⟨hx,rfl⟩
  rw [h,fromEnd_endCoord 2 z.property]

/-- Every point of each full signed standard exterior half-collar has the very same
physical placement through the ordinary planar pants chart and the raw polar collar. -/
theorem polarCollar_standard (s : I) (i : Fin 2) (x : Circle × ℝ) (hx : x ∈ (cuffToPants i 2).source) :
    polarCollar p hp n s x = (roundedChart p hp n s (decide (i=1))).symm (cuffToPants i 2 x : planarPants).val := by
  rcases x with ⟨w,t⟩
  have h := (signed_source i w t).mp hx
  rw [pants_value i _ hx]
  fin_cases i
  · have ht : t<0 := h
    rw [polarCollar_apply_ne_zero p hp n s w ht.ne,ite_eq_right (not_lt.mpr ht.le),abs_of_neg ht]
    simp only [decide_eq_false (not_lt.mpr ht.le), Fin.isValue]
    apply congrArg (roundedChart p hp n s false).symm
    change _ = (2*(((max (-t) 0/(1+3*max (-t) 0):ℝ):ℂ)*(w:ℂ)))⁻¹
    rw [max_eq_left (neg_nonneg.mpr ht.le)]
    push_cast
    ring
  · have ht : 0<t := h
    rw [polarCollar_apply_ne_zero p hp n s w ht.ne',ite_eq_left ht,abs_of_pos ht]
    simp only [decide_eq_true ht,Fin.isValue]
    apply congrArg (roundedChart p hp n s true).symm
    change _ = (2*(((max t 0/(1+3*max t 0):ℝ):ℂ)*((w⁻¹:Circle):ℂ)))⁻¹
    rw [max_eq_left ht.le]
    push_cast
    ring

private theorem threeCuffs_mem_complement (s : I) (i : Fin 2) (w : Circle) :
    threeCuffs p hp n s 2 w ∉ (roundedChart p hp n s (bank i)).source := by
  intro h
  have hu : threeCuffs p hp n s 2 w ∈ (roundedChart p hp n s false).source ∪ (roundedChart p hp n s true).source := by
    fin_cases i
    · exact Or.inl h
    · exact Or.inr h
  rw [roundedCharts_complement_threeCuffs] at hu
  exact hu (mem_iUnion_of_mem 2 (mem_range_self w))

/-- The physical overlap in collar coordinates is exactly the corresponding signed
standard half-cylinder. In particular no point of the opposite bank enters it. -/
theorem polarCollar_mem_chart_iff (s : I) (i : Fin 2) (x : Circle × ℝ) :
    polarCollar p hp n s x ∈ (roundedChart p hp n s (decide (i=1))).source ↔ x ∈ (cuffToPants i 2).source := by
  rcases x with ⟨w,t⟩
  constructor
  · intro hm
    have ht : t≠0 := by
      rintro rfl
      rw [polarCollar_zero] at hm
      have he := threeCollars_zero p hp n s (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 2 ((perimeterPhase p hp n).symm w)
      exact threeCuffs_mem_complement p hp n s i _ (he ▸ hm)
    have hs := (polarCollar_off p hp n s w ht).1
    rw [signed_source]
    fin_cases i
    · change t<0
      by_contra! h
      have h' := lt_of_le_of_ne h ht.symm
      rw [decide_eq_true h'] at hs
      exact disjoint_left.mp (roundedCharts_disjoint p hp n s) hm hs
    · change 0<t
      by_contra! h
      rw [decide_eq_false (not_lt.mpr h)] at hs
      exact disjoint_left.mp (roundedCharts_disjoint p hp n s) hs hm
  · intro hx
    rw [polarCollar_standard p hp n s i _ hx]
    exact (roundedChart p hp n s _).map_target (by rw [roundedChart_target]; exact (cuffToPants i 2 (w,t)).property)

/-- The physical overlap in planar coordinates is precisely the standard exterior end disk. -/
theorem roundedChart_symm_mem_polarCollar_iff (s : I) (i : Fin 2) (z : planarPants) :
    (roundedChart p hp n s (decide (i=1))).symm z.val ∈ (polarCollar p hp n s).target ↔
      z ∈ (cuffToPants i 2).target := by
  let R := roundedChart p hp n s (bank i)
  let C := polarCollar p hp n s
  have hz : z.val ∈ R.target := by rw [show R.target = _ from roundedChart_target p hp n s (bank i)]; exact z.property
  constructor
  · intro hm
    let x := C.symm (R.symm z.val)
    have he : C x = R.symm z.val := C.right_inv hm
    have hx : x ∈ (cuffToPants i 2).source :=
      (polarCollar_mem_chart_iff p hp n s i x).mp (he ▸ R.map_target hz)
    let y := cuffToPants i 2 x
    have hy : y.val ∈ R.target := by rw [show R.target = _ from roundedChart_target p hp n s (bank i)]; exact y.property
    have h : R.symm y.val = R.symm z.val := (polarCollar_standard p hp n s i x hx).symm.trans he
    have hyz : y=z := Subtype.ext ((R.right_inv hy).symm.trans ((congrArg R h).trans (R.right_inv hz)))
    exact hyz ▸ (cuffToPants i 2).map_source hx
  · intro ht
    let x := (cuffToPants i 2).symm z
    have he := polarCollar_standard p hp n s i x ((cuffToPants i 2).map_target ht)
    rw [(cuffToPants i 2).right_inv ht] at he
    rw [← he]
    exact C.map_source (by simp [C])

/-- Both coordinate changes on the full physical exterior overlap are the standard
smooth cylinder/plane transitions. -/
theorem polarCollar_transitions_smooth (s : I) (i : Fin 2) :
    ContMDiffOn cuffModel 𝓘(ℝ,ℂ) ∞
      (fun x ↦ roundedChart p hp n s (decide (i=1)) (polarCollar p hp n s x)) (cuffToPants i 2).source ∧
    ContMDiffOn 𝓘(ℝ,ℂ) cuffModel ∞ (fun z : planarPants ↦
      (polarCollar p hp n s).symm ((roundedChart p hp n s (decide (i=1))).symm z.val)) (cuffToPants i 2).target := by
  constructor
  · apply (contMDiff_subtypeVal.comp_contMDiffOn (cuffToPants_smooth i 2)).congr
    intro x hx
    rw [polarCollar_standard p hp n s i x hx]
    exact (roundedChart p hp n s _).right_inv (by rw [roundedChart_target]; exact (cuffToPants i 2 x).property)
  · apply (cuffToPants_symm_smooth i 2).congr
    intro z hz
    let x := (cuffToPants i 2).symm z
    have hx : x ∈ (cuffToPants i 2).source := (cuffToPants i 2).map_target hz
    have he := polarCollar_standard p hp n s i x hx
    rw [(cuffToPants i 2).right_inv hz] at he
    rw [← he,(polarCollar p hp n s).left_inv (by simp)]

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
