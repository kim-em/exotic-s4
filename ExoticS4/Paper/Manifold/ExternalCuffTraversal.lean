import ExoticS4.Paper.Manifold.BarPantsCollar

/-!
# Crossing the marked exterior cuff

The two open halves of the exterior collar lie in opposite marked pants.
The signs are fixed by the marked exterior legs. Reflection across the
central circle therefore gives a crossing in the four-dimensional bar,
with the normal circle and outward height held fixed (X l.618–623, 640–648).
-/

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.GenusTwoMarking

private def halfHeight (i : Fin 2) : Set ℝ := if i = 0 then Iio 0 else Ioi 0

private theorem external_half_mem (M : GenusTwoMarking) (i : Fin 2) (u : Circle) {v : ℝ} (hv : v ∈ halfHeight i) :
    M.cuffCollar 2 (u,v) ∈ (M.pantsChart i).source := by
  let C := M.cuffCollar 2
  have hc := C.isOpenEmbedding (M.cuffCollar_source 2)
  let A := C '' (univ ×ˢ halfHeight i)
  have hcA : IsPreconnected A := by
    apply IsPreconnected.image _ _ hc.continuous.continuousOn
    apply isPreconnected_univ.prod
    fin_cases i
    · exact isPreconnected_Iio
    · exact isPreconnected_Ioi
  have hcov : A ⊆ (M.torusRegion 0 : Set M.carrier) ∪ M.torusRegion 1 := by
    rw [← M.external_complement]
    rintro _ ⟨⟨w,t⟩,ht,rfl⟩ ⟨w',he⟩
    have heq : C (w',0) = C (w,t) := (M.cuffCollar_zero 2 w').trans he
    have ht0 : (0 : ℝ) = t := congrArg Prod.snd (hc.injective heq)
    have hne : t ≠ 0 := by
      fin_cases i
      · exact (show t < 0 from ht.2).ne
      · exact (show 0 < t from ht.2).ne'
    exact hne ht0.symm
  have hhit : (A ∩ (M.torusRegion i : Set M.carrier)).Nonempty := by
    let P := M.pantsChart i
    let z := PantsShear.legLoop 2 0
    have ht : z ∈ P.target := M.pants_target i ▸ PantsShear.legLoop_mem 2 0
    refine ⟨P.symm z, ?_, M.torusRegion_eq i ▸ Or.inl (P.map_target ht)⟩
    have hleg := M.pants_leg_collar i 2 0
    simp only [pantsLegCuff] at hleg
    refine ⟨_,⟨trivial,?_⟩,hleg.symm⟩
    fin_cases i <;> norm_num [halfHeight,pantsLegHeight]
  have hown : A ⊆ M.torusRegion i := by
    fin_cases i
    · exact hcA.subset_left_of_subset_union (M.torusRegion 0).isOpen (M.torusRegion 1).isOpen M.disjoint_torusRegions hcov hhit
    · exact hcA.subset_right_of_subset_union (M.torusRegion 0).isOpen (M.torusRegion 1).isOpen M.disjoint_torusRegions hcov hhit
  have hm := hown (show C (u,v) ∈ A from ⟨_,⟨trivial,hv⟩,rfl⟩)
  rw [M.torusRegion_eq] at hm
  refine hm.resolve_right ?_
  rintro ⟨w, hw⟩
  have hself := (M.cuffCollar i.castSucc).map_source (M.cuffCollar_source i.castSucc ▸ mem_univ (w,0))
  rw [M.cuffCollar_zero,hw] at hself
  exact disjoint_left.mp (M.disjoint_cuffCollars (by fin_cases i <;> decide : 2 ≠ i.castSucc))
    (C.map_source (M.cuffCollar_source 2 ▸ mem_univ (u,v))) hself

/-- The negative side of the exterior marked collar lies in the first pants,
and its positive side lies in the second pants. -/
theorem externalCollar_mem_pants (M : GenusTwoMarking) (u : Circle) {v : ℝ} :
    (v < 0 → M.cuffCollar 2 (u,v) ∈ (M.pantsChart 0).source) ∧
    (0 < v → M.cuffCollar 2 (u,v) ∈ (M.pantsChart 1).source) :=
  ⟨external_half_mem M 0 u,external_half_mem M 1 u⟩

/-- A point of the exterior collar in the first pants has negative
transverse parameter. -/
theorem externalCollar_neg_of_first (M : GenusTwoMarking) {u : Circle} {v : ℝ}
    (h : M.cuffCollar 2 (u,v) ∈ (M.pantsChart 0).source) : v < 0 := by
  rcases lt_trichotomy v 0 with hneg | rfl | hpos
  · exact hneg
  · rw [M.cuffCollar_zero] at h
    have hm : M.cuff 2 u ∈ (M.pantsChart 0).source ∪ (M.pantsChart 1).source := Or.inl h
    rw [M.pants_complement] at hm
    exact (hm (mem_iUnion_of_mem 2 (mem_range_self u))).elim
  · exact (disjoint_left.mp M.disjoint_torusRegions
      (show M.cuffCollar 2 (u,v) ∈ (M.torusRegion 0 : Set M.carrier) from M.torusRegion_eq 0 ▸ Or.inl h)
      (show M.cuffCollar 2 (u,v) ∈ (M.torusRegion 1 : Set M.carrier) from
        M.torusRegion_eq 1 ▸ Or.inl ((M.externalCollar_mem_pants u).2 hpos))).elim

end ExoticS4.KnotBar.GenusTwoMarking

namespace ExoticS4.KnotBar.ExternalCuffTraversal

open BarPantsCollar

variable (H : KnotBarPiece)

local notation "M" => H.space.boundary
local notation "P₀" => H.space.boundary.pantsChart 0
local notation "P₁" => H.space.boundary.pantsChart 1
local notation "C" => H.space.boundary.cuffCollar 2

/-- First-side attaching data lying in the negative marked exterior half-collar. -/
abbrev Entry := {p : Domain // (P₀).symm (p.2.1 : ℂ) ∈ C '' (univ ×ˢ Ioo (-1 : ℝ) 0)}

private def coord (p : Entry H) : Circle × ℝ := (C).symm ((P₀).symm (p.val.2.1 : ℂ))

private theorem coord_spec (p : Entry H) :
    (coord H p).2 ∈ Ioo (-1 : ℝ) 0 ∧ C (coord H p) = (P₀).symm (p.val.2.1 : ℂ) := by
  obtain ⟨q,hq,he⟩ := p.property
  have heq : coord H p = q := by
    change (C).symm ((P₀).symm (p.val.2.1 : ℂ)) = _
    rw [← he,(C).left_inv ((M).cuffCollar_source 2 ▸ mem_univ q)]
  exact heq ▸ ⟨hq.2,he⟩

private def otherSide (p : Entry H) : (M).carrier := C ((coord H p).1,-(coord H p).2)

private theorem other_spec (p : Entry H) : otherSide H p ∈ (P₁).source :=
  ((M).externalCollar_mem_pants _).2 (neg_pos.mpr (coord_spec H p).1.2)

private def otherPants (p : Entry H) : ↥PantsShear.pants :=
  ⟨P₁ (otherSide H p), (M).pants_target 1 ▸ (P₁).map_source (other_spec H p)⟩

/-- Opposite-side attaching parameter. Independent source and target shears
give the same physical normal circle coordinate at the two ends. -/
def exit (a b c d : ℤ) (p : Entry H) : Domain :=
  ((p.val.1 * multiplier a b p.val.2.1) / multiplier c d (otherPants H p), otherPants H p, p.val.2.2)

/-- The exit lies at the reflected transverse depth in the same angular
coordinate of the marked exterior collar. -/
theorem exit_cuff_coordinates (a b c d : ℤ) (p : Entry H) :
    ∃ (u : Circle) (v : ℝ), v ∈ Ioo (-1 : ℝ) 0 ∧ C (u,v) = (P₀).symm (p.val.2.1 : ℂ) ∧
      C (u,-v) = (P₁).symm ((exit H a b c d p).2.1 : ℂ) := by
  refine ⟨(coord H p).1,(coord H p).2,(coord_spec H p).1,(coord_spec H p).2,?_⟩
  exact ((P₁).left_inv (other_spec H p)).symm

private def move (p : Entry H) (t : I) : (M).carrier :=
  C ((coord H p).1, (1 - 2 * (t : ℝ)) * (coord H p).2)

private theorem move_continuous (p : Entry H) : Continuous (move H p) :=
  ((C).isOpenEmbedding ((M).cuffCollar_source 2)).continuous.comp
    (continuous_const.prodMk ((continuous_const.sub (continuous_const.mul continuous_subtypeVal)).mul continuous_const))

private theorem move_zero (p : Entry H) : move H p 0 = (P₀).symm (p.val.2.1 : ℂ) := by
  change C ((coord H p).1, (1 - 2 * (0 : ℝ)) * (coord H p).2) = _
  simpa only [mul_zero, sub_zero, one_mul] using (coord_spec H p).2

private theorem move_one (a b c d : ℤ) (p : Entry H) : move H p 1 = (P₁).symm ((exit H a b c d p).2.1 : ℂ) := by
  change move H p 1 = (P₁).symm (P₁ (otherSide H p))
  rw [(P₁).left_inv (other_spec H p)]
  change C ((coord H p).1, (1 - 2 * (1 : ℝ)) * (coord H p).2) = _
  rw [show (1 - 2 * (1 : ℝ)) = -1 by norm_num, neg_one_mul]
  rfl

private def native (a b : ℤ) (p : Entry H) (t : I) : H.Bar :=
  (p.val.1 * multiplier a b p.val.2.1, H.space.collar (move H p t, p.val.2.2))

/-- The exterior-strip crossing in the actual four-dimensional bar, retaining
the physical circle coordinate and the original outward height. -/
def path (a b c d : ℤ) (p : Entry H) : Path (collar H 0 a b p.val) (collar H 1 c d (exit H a b c d p)) where
  toFun := native H a b p
  continuous_toFun := continuous_const.prodMk (H.space.continuous_collar.comp
    ((move_continuous H p).prodMk continuous_const))
  source' := by
    change (p.val.1 * multiplier a b p.val.2.1, H.space.collar (move H p 0, p.val.2.2)) =
      (p.val.1 * multiplier a b p.val.2.1, H.space.collar ((P₀).symm (p.val.2.1 : ℂ), p.val.2.2))
    rw [move_zero]
  target' := by
    change (p.val.1 * multiplier a b p.val.2.1, H.space.collar (move H p 1, p.val.2.2)) =
      ((exit H a b c d p).1 * multiplier c d (exit H a b c d p).2.1,
        H.space.collar ((P₁).symm ((exit H a b c d p).2.1 : ℂ), p.val.2.2))
    rw [move_one H a b c d p]
    exact Prod.ext (div_mul_cancel _ _).symm rfl

/-- Physical angular phase and transverse depth for all times along the
native passage. The transverse coordinate starts negative and changes sign. -/
theorem exists_path_cuff_coordinates (a b c d : ℤ) (p : Entry H) :
    ∃ (u : Circle) (v : ℝ), v ∈ Ioo (-1 : ℝ) 0 ∧ C (u,v) = (P₀).symm (p.val.2.1 : ℂ) ∧
      ∀ t : I, path H a b c d p t = (p.val.1 * multiplier a b p.val.2.1,
        H.space.collar (C (u, (1 - 2 * (t : ℝ)) * v), p.val.2.2)) :=
  ⟨_, _, (coord_spec H p).1, (coord_spec H p).2, fun _ ↦ rfl⟩

/-- At time one half the path reaches the central marked exterior circle. -/
theorem path_midpoint (a b c d : ℤ) (p : Entry H) :
    ∃ u : Circle, path H a b c d p ⟨1 / 2, by norm_num, by norm_num⟩ =
      (p.val.1 * multiplier a b p.val.2.1, H.space.collar ((M).cuff 2 u, p.val.2.2)) := by
  refine ⟨(coord H p).1, ?_⟩
  change (_, H.space.collar (C (_, (1 - 2 * (1 / 2 : ℝ)) * _), _)) = _
  rw [show (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num, zero_mul, (M).cuffCollar_zero]

private theorem coord_continuous : Continuous (coord H) := by
  have hc : Continuous (fun p : Entry H ↦ (p.val.2.1 : ℂ)) :=
    continuous_subtypeVal.comp (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal))
  have hc' : Continuous (fun p : Entry H ↦ (P₀).symm (p.val.2.1 : ℂ)) :=
    (P₀).continuousOn_symm.comp_continuous hc (fun p ↦ (M).pants_target 0 ▸ p.val.2.1.property)
  exact (C).continuousOn_symm.comp_continuous hc' (fun p ↦ (coord_spec H p).2 ▸
    (C).map_source ((M).cuffCollar_source 2 ▸ mem_univ (coord H p)))

/-- The native paths vary jointly continuously with the incoming pants
and circle parameters, the outward height, and the crossing time. -/
theorem continuous_path (a b c d : ℤ) : Continuous (fun q : Entry H × I ↦ path H a b c d q.1 q.2) := by
  have hp : Continuous (fun q : Entry H × I ↦ q.1.val) := continuous_subtypeVal.comp continuous_fst
  have hc : Continuous (fun q : Entry H × I ↦ coord H q.1) := (coord_continuous H).comp continuous_fst
  have hcuff := ((C).isOpenEmbedding ((M).cuffCollar_source 2)).continuous
  have hline : Continuous (fun q : Entry H × I ↦ (1 - 2 * (q.2 : ℝ)) * (coord H q.1).2) :=
    (continuous_const.sub (continuous_const.mul (continuous_subtypeVal.comp continuous_snd))).mul hc.snd
  exact (hp.fst.mul ((multiplier_smooth a b).continuous.comp hp.snd.fst)).prodMk
    (H.space.continuous_collar.comp ((hcuff.comp (hc.fst.prodMk hline)).prodMk hp.snd.snd))

end ExoticS4.KnotBar.ExternalCuffTraversal
