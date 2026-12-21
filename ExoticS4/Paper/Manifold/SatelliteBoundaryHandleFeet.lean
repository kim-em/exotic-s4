import ExoticS4.Paper.Manifold.SatelliteBandDisk

/-! # The two unrounded feet of the satellite boundary handle

X l.1445–1451. The two normal end disks of the actual band block are
embedded, disjoint rectangular disks. Removing the middle normal slices
retains both feet. These definitions refer to the compact satellite pushout;
no identification of the complement with the chosen smooth knot exterior
is assumed.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk

/-- The two normal endpoints of the band block (X l.1445–1447). -/
def footLevel (i : Fin 2) : Normal :=
  ⟨if i = 0 then -(1 / 8) else 1 / 8, by split <;> norm_num⟩

private theorem footLevel_injective : Function.Injective footLevel := by
  intro i j h
  have hh := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> norm_num [footLevel] at *

private theorem eq_footLevel_of_notMem_middle {y : Normal}
    (hy : y.val ∉ Ioo (-(1 / 8) : ℝ) (1 / 8)) : ∃ i, y = footLevel i := by
  exact (not_and_or.mp hy).elim
    (fun h ↦ ⟨0, Subtype.ext ((le_of_not_gt h).antisymm y.property.1)⟩)
    (fun h ↦ ⟨1, Subtype.ext (y.property.2.antisymm (le_of_not_gt h))⟩)

variable (p : ℕ) (hp : Odd p)

/-- A normal end disk of the actual embedded band block. The arc and height
coordinates form its rectangular cross section, before rounding
(X l.1445–1451). -/
def foot (i : Fin 2) : C(I × I, Bar p hp) :=
  (thickening p hp).comp
    ⟨fun q ↦ (q.1, q.2, footLevel i),
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)⟩

/-- Each actual unrounded foot is an embedded closed disk (X l.1445–1451). -/
theorem foot_closed (i : Fin 2) : IsClosedEmbedding (foot p hp i) := by
  exact (foot p hp i).continuous.isClosedEmbedding fun _ _ h ↦
    congrArg (fun q : I × I × Normal ↦ (q.1, q.2.1))
      ((thickening_closed p hp).injective h)

/-- The two foot disks are disjoint in the actual compact satellite pushout
(X l.1448–1451). -/
theorem feet_disjoint : Pairwise fun i j ↦
    Disjoint (range (foot p hp i)) (range (foot p hp j)) := by
  exact fun i j hij ↦ disjoint_range_iff.mpr fun _ _ h ↦
    hij (footLevel_injective (congrArg (fun q : I × I × Normal ↦ q.2.2)
      ((thickening_closed p hp).injective h)))

/-- Each foot is compact (X l.1448–1451). -/
theorem isCompact_foot (i : Fin 2) : IsCompact (range (foot p hp i)) := by
  exact isCompact_range (foot p hp i).continuous

/-- The block feet miss the original exterior constituent. They attach to
the complement after adjoining the pants collar, rather than to the
unchanged exterior subset of the pushout (X l.1445–1451). -/
theorem foot_disjoint_exterior (i : Fin 2) :
    Disjoint (range (foot p hp i)) (range (fromExterior p hp)) := by
  exact Disjoint.mono_left
    (show range (foot p hp i) ⊆ range (thickening p hp) from
      fun _ ⟨q, hq⟩ ↦ ⟨(q.1, q.2, footLevel i), hq⟩)
    (thickening_disjoint_exterior p hp)

/-- Remove the middle normal slices, retaining both end disks of the
unrounded boundary handle (X l.1445–1451). This definition does not assert
a smooth identification of the complement with the knot exterior. -/
def cutComplement : Set (Bar p hp) :=
  (thickening p hp '' {q | q.2.2.val ∈ Ioo (-(1 / 8) : ℝ) (1 / 8)})ᶜ

/-- Both feet survive cutting out the middle of the actual band block
(X l.1445–1451). -/
theorem foot_mem_cutComplement (i : Fin 2) (x : I × I) :
    foot p hp i x ∈ cutComplement p hp := by
  rintro ⟨q, hq, h⟩
  have he : q.2.2 = footLevel i :=
    congrArg (fun r : I × I × Normal ↦ r.2.2) ((thickening_closed p hp).injective h)
  have hn : (footLevel i).val ∈ Ioo (-(1 / 8) : ℝ) (1 / 8) :=
    (congrArg (fun y : Normal ↦ y.val ∈ Ioo (-(1 / 8) : ℝ) (1 / 8)) he).mp hq
  fin_cases i <;> norm_num [footLevel] at hn

/-- The actual handle block and its cut complement cover the bar
(X l.1445–1451). -/
theorem thickening_union_cutComplement :
    range (thickening p hp) ∪ cutComplement p hp = univ := by
  exact eq_univ_of_forall fun x ↦ (Classical.em (x ∈ range (thickening p hp))).elim
    Or.inl (fun hx ↦ Or.inr (fun h ↦ hx (image_subset_range _ _ h)))

/-- The block meets its cut complement in exactly its two actual end disks
(X l.1445–1451). This is a set-theoretic attachment statement before the
smooth comparison of the complement with the exterior. -/
theorem thickening_inter_cutComplement :
    range (thickening p hp) ∩ cutComplement p hp = ⋃ i : Fin 2, range (foot p hp i) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨q, rfl⟩, hq⟩
    obtain ⟨i, hi⟩ := eq_footLevel_of_notMem_middle (y := q.2.2)
      (fun h ↦ hq ⟨q, h, rfl⟩)
    exact mem_iUnion.mpr ⟨i, (q.1, q.2.1),
      congrArg (fun y : Normal ↦ thickening p hp (q.1, q.2.1, y)) hi.symm⟩
  · intro y hy
    obtain ⟨i, x, rfl⟩ := mem_iUnion.mp hy
    exact ⟨⟨(x.1, x.2, footLevel i), rfl⟩, foot_mem_cutComplement p hp i x⟩

/-- The original exterior constituent survives the cut intact
(X l.1445–1451). -/
theorem exterior_subset_cutComplement :
    range (fromExterior p hp) ⊆ cutComplement p hp := by
  exact fun _ hx h ↦ disjoint_left.mp (thickening_disjoint_exterior p hp)
    (image_subset_range _ _ h) hx

/-- The actual new co-core lies entirely in the removed middle of the
boundary handle, away from the cut complement (X l.1445–1451). -/
theorem coCore_disjoint_cutComplement :
    Disjoint (range (coCore p hp)) (cutComplement p hp) := by
  exact disjoint_left.mpr fun _ ⟨q, hq⟩ hx ↦
    hx ⟨(q.1, q.2, ⟨0, by norm_num⟩), by norm_num, hq⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk
