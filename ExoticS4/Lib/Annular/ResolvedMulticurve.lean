module

public import TauCeti.Analysis.Complex.Conformal.Jordan.Annulus
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import Mathlib.Order.Preorder.Finite

/-!
# Removing disk circles from a resolved annular diagram

Take the open annulus to be the plane punctured at zero. Disjoint embedded
circles have an innermost disk-removal order. The remaining circles surround
the puncture and are pairwise parallel by annuli (X 1748–1751, 3931–3933;
F 3944–3948). The coordinate homeomorphisms are topological and retain the position of the puncture.
-/

public section

namespace ExoticS4.Annular

open Set Metric TauCeti
open scoped unitInterval

private theorem hull_inside_of_meets {A B : Set ℂ} (hA : IsJordanCurve A)
    (hB : IsJordanCurve B) (disj : Disjoint A B) (meet : (A ∩ filledHull B).Nonempty) :
    filledHull A ⊆ filledHull B \ B :=
  hB.filledHull_subset_filledHull_sdiff (fun _ hx =>
    ⟨hA.isConnected.isPreconnected.subset_filledHull disj meet hx, disjoint_left.mp disj hx⟩)

/-- Disjoint resolved circles enclosing the puncture are strictly nested. -/
theorem nested_of_enclose {A B : Set ℂ} (hA : IsJordanCurve A) (hB : IsJordanCurve B)
    (disj : Disjoint A B) (a : (0 : ℂ) ∈ filledHull A) (b : (0 : ℂ) ∈ filledHull B) :
    filledHull A ⊆ filledHull B \ B ∨ filledHull B ⊆ filledHull A \ A := by
  by_cases meet : (B ∩ filledHull A).Nonempty
  · exact Or.inr (hull_inside_of_meets hB hA disj.symm meet)
  · obtain ⟨e, _, _, closedDisk⟩ := hA.exists_homeomorph_image_sphere
    have conn : IsPreconnected (filledHull A) := closedDisk ▸
      (convex_closedBall (0 : ℂ) 1).isPreconnected.image e e.continuous.continuousOn
    have sub := conn.subset_filledHull (Set.disjoint_iff_inter_eq_empty.mpr
      (by rwa [Set.inter_comm, ← Set.not_nonempty_iff_eq_empty])) ⟨0, a, b⟩
    exact Or.inl (hull_inside_of_meets hA hB disj
      (hA.nonempty.imp fun _ hx => ⟨hx, sub (subset_filledHull hx)⟩))

/-- An annular homeomorphism between two specified levels. Every chosen parametrization
of its outer boundary extends across the region to the inner circle. -/
def HasCoreCollar (outer inner : Set ℂ) : Prop :=
  inner ⊆ filledHull outer \ outer ∧
  ∀ φ : sphere (0 : ℂ) 1 ≃ₜ outer,
    ∃ Φ : sphere (0 : ℂ) 1 × unitInterval ≃ₜ ↥(filledHull outer \ (filledHull inner \ inner)),
      (∀ u, (Φ (u, 0) : ℂ) = φ u) ∧ (fun p => (Φ p : ℂ)) '' (univ ×ˢ {1}) = inner

private theorem collar_of_nested {A B : Set ℂ} (hA : IsJordanCurve A)
    (inc : filledHull A ⊆ filledHull B \ B) : HasCoreCollar B A :=
  ⟨subset_filledHull.trans inc, exists_homeomorph_sphere_prod_unitInterval_of_homeomorph hA
    (subset_filledHull.trans inc)⟩

variable {ι : Type*} (C : ι → Set ℂ)

/-- A finite removal certificate on the embedded components. A disk misses
every component still present. At termination every component is a core in
a puncture-preserving homeomorphism and every pair cobounds an annulus. -/
inductive MulticurveReduction : Finset ι → Prop where
  | cores (s : Finset ι)
      (charts : ∀ i ∈ s, ∃ e : ℂ ≃ₜ ℂ, e 0 = 0 ∧ e '' sphere 0 1 = C i)
      (parallel : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        HasCoreCollar (C i) (C j) ∨ HasCoreCollar (C j) (C i)) :
      MulticurveReduction s
  | disk {s : Finset ι} {i : ι} (fresh : i ∉ s) (e : ℂ ≃ₜ ℂ)
      (boundary : e '' sphere 0 1 = C i) (puncture : 0 ∉ e '' closedBall 0 1)
      (clear : ∀ j ∈ s, Disjoint (C j) (e '' closedBall 0 1)) :
      MulticurveReduction s → MulticurveReduction (Finset.cons i s fresh)

/-- Every finite disjoint resolved multicurve admits this reduction. Choose
a minimal filled disk among components missing the puncture. Any component
meeting it would bound a strictly smaller eligible disk (F 3944–3946). -/
theorem multicurveReduction (s : Finset ι) (jordan : ∀ i ∈ s, IsJordanCurve (C i))
    (avoids : ∀ i ∈ s, (0 : ℂ) ∉ C i)
    (separate : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j)) :
    MulticurveReduction C s := by
  classical
  let disks : Set ι := {i | i ∈ s ∧ (0 : ℂ) ∉ filledHull (C i)}
  by_cases anyDisk : disks.Nonempty
  · obtain ⟨i, hi, minimal⟩ := Set.Finite.exists_minimalFor (fun i => filledHull (C i)) disks
      (s.finite_toSet.subset (fun _ h => h.1)) anyDisk
    obtain ⟨e, boundary, _, hull⟩ := (jordan i hi.1).exists_homeomorph_image_sphere
    have clear (j) (hj : j ∈ s.erase i) : Disjoint (C j) (filledHull (C i)) := by
      obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
      by_contra meet
      have inc := hull_inside_of_meets (jordan j hjs) (jordan i hi.1)
        (separate j hjs i hi.1 hne) (Set.not_disjoint_iff_nonempty_inter.mp meet)
      have le := inc.trans sdiff_subset
      have rev := minimal (show j ∈ disks from ⟨hjs, fun hz => hi.2 (le hz)⟩) le
      obtain ⟨z, hz⟩ := (jordan i hi.1).nonempty
      exact (inc (rev (subset_filledHull hz))).2 hz
    have rest := multicurveReduction (s.erase i) (fun j hj => jordan j (Finset.mem_of_mem_erase hj))
      (fun j hj => avoids j (Finset.mem_of_mem_erase hj))
      (fun j hj l hl => separate j (Finset.mem_of_mem_erase hj) l (Finset.mem_of_mem_erase hl))
    simpa [Finset.cons_eq_insert, Finset.insert_erase hi.1] using
      (MulticurveReduction.disk (C := C) (i := i) (Finset.notMem_erase i s) e boundary
        (hull.symm ▸ hi.2) (hull.symm ▸ clear) rest)
  · have inside (i) (hi : i ∈ s) : (0 : ℂ) ∈ filledHull (C i) :=
      by_contra fun hz => anyDisk ⟨i, hi, hz⟩
    refine .cores s (fun i hi => ?_) (fun i hi j hj hne => ?_)
    · obtain ⟨e, mark, boundary, _⟩ := (jordan i hi).exists_homeomorph_image_sphere_of_mem
        ⟨inside i hi, avoids i hi⟩
      exact ⟨e, mark, boundary⟩
    · exact (nested_of_enclose (jordan i hi) (jordan j hj) (separate i hi j hj hne)
        (inside i hi) (inside j hj)).symm.imp (collar_of_nested (jordan j hj))
          (collar_of_nested (jordan i hi))
termination_by s.card
decreasing_by classical exact Finset.card_erase_lt_of_mem hi.1

end ExoticS4.Annular
