module

public import ExoticS4.Lib.Annular.MeridionalLevels
public import TauCeti.AlgebraicTopology.Singular.Cech.Map

/-!
# Shared meridional levels

The same ordered levels resolve finitely many smooth cut charts on a common parameter
space. The maps that forget some charts are compatible with the Čech–singular augmentation
(F l.399–404, 421–426).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.MeridionalCut

open CategoryTheory Set TauCeti

variable {B : TopCat} {G G' : Set (B × ℝ)}

/-- Inclusion of admissibility relations gives a cover map preserving every level label
(F l.421–426). -/
theorem mapsTo_fixedLevelOpen (hG : IsOpen G) (hG' : IsOpen G')
    (hsub : G ⊆ G') (t : ℝ) :
    MapsTo (𝟙 B) (fixedLevelOpen G hG t) (fixedLevelOpen G' hG' t) :=
  fun _ h ↦ hsub h

/-- A refinement that keeps the same exterior and level induces a quasi-isomorphism
between the two ordered resolutions whenever both cover the exterior space
(F l.421–426). -/
theorem quasiIso_refineLevels (hG : IsOpen G) (hG' : IsOpen G')
    (hsub : G ⊆ G')
    (hcover : ∀ p : B, ∃ t : ℝ, (p, t) ∈ G) {k : Type} [CommRing k] :
    QuasiIso (cechTotalMap (fixedLevelOpen G hG) (fixedLevelOpen G' hG') (𝟙 B)
      (mapsTo_fixedLevelOpen hG hG' hsub) (ModuleCat.of k k)) := by
  have := quasiIso_forgetLevels hG' (fun p ↦ (hcover p).imp fun _ h ↦ hsub h) (k := k)
  apply (quasiIso_iff_comp_right _ (cechTotalAugmentation (fixedLevelOpen G' hG') _)).mp
  have h := cechTotalMap_comp_cechTotalAugmentation
    (fixedLevelOpen G hG) (fixedLevelOpen G' hG') (𝟙 B)
    (mapsTo_fixedLevelOpen hG hG' hsub) (ModuleCat.of k k)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h.symm ▸ quasiIso_forgetLevels hG hcover (k := k)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {σ : Type} [Finite σ]
variable {ι ν : σ → Type} [∀ s, Finite (ι s)] [∀ s, Finite (ν s)]
variable {J : Set ℝ} {K : ∀ s, ι s → Set ℝ}
variable {height : ∀ s, ι s → P × ℝ → ℝ} {center : ∀ s, ν s → P → ℝ}

open scoped ContDiff

/-- Finitely many chart stages admit a common transverse level in any nonempty open
collar interval. The same level misses the centers at every stage (F l.399–404, 421–426).
The finite index can retain the intermediate exteriors of a fixed substitution diagram. -/
theorem exists_commonGoodLevel (hJ : IsOpen J) (hJne : J.Nonempty)
    (hK : ∀ s i, IsCompact (K s i)) (hh : ∀ s i, ContDiff ℝ ∞ (height s i)) (p : P) :
    ∃ t ∈ J, ∀ s, (p, t) ∈ goodLevels J (K s) (height s) (center s) := by
  obtain ⟨t, ht⟩ := exists_goodLevel (ι := Sigma ι) (ν := Sigma ν) hJ hJne
    (fun i ↦ hK i.1 i.2) (fun i ↦ hh i.1 i.2) (center := fun j ↦ center j.1 j.2) p
  exact ⟨t, ht.1, fun s ↦ ⟨ht.1, fun i ↦ ht.2.1 ⟨s, i⟩, fun j ↦ ht.2.2 ⟨s, j⟩⟩⟩

/-- Avoiding the center is insufficient to keep a chosen level admissible under
substitution into a finite-radius input (F l.380–381, 386–398). The first longitudinal
input center is at `1/4` and has radius `1/8`. The child is placed halfway from this
center to the positive wall. Its center is exactly the previously admissible level. -/
theorem center_clearance_can_fail_under_insertion :
    ∃ (c r u t : ℝ), 0 < r ∧ 0 < c - r ∧ c + r < 1 ∧
      0 < u ∧ u < 1 ∧ 0 < t ∧ t < 1 ∧ c ≠ t ∧ c + r * u = t := by
  refine ⟨1 / 4, 1 / 8, 1 / 2, 5 / 16, ?_⟩
  norm_num

end ExoticS4.Annular.MeridionalCut
