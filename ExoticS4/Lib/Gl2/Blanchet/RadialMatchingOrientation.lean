module

public import ExoticS4.Lib.Gl2.Blanchet.RadialChordIsotopy

/-!
# Oriented radial matching tangles

The simultaneous radial straightening fixes the incoming and outgoing
endpoint subsets separately, with the alternating orientation of the
matching disk webs (BHPW l.597–620; F l.1203–1219).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet

open Set Function Topology
open scoped Manifold ContDiff

namespace EmbeddedBlueTangle

/-- The entire tangle is the union of all compact component images
(BHPW l.597–600). -/
theorem carrier_eq_components {m n : ℕ} (W : EmbeddedBlueTangle m n) :
    W.carrier = (⋃ i, range (W.arc i)) ∪ ⋃ j, range (W.circles j) := by
  ext x
  simp [carrier, parametrization, Sigma.exists]

end EmbeddedBlueTangle

namespace RadialMatching

/-- Reorient every arc of the smooth family from its even endpoint to
its odd endpoint (BHPW l.597–600; F l.1203–1219). -/
def orientedIsotopyArc {m : ℕ} (a : Matching m) (u : unitInterval) (i : Fin m) :
    TauCeti.SmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, DiskPlane) ∞ unitInterval DiskPlane :=
  if Even (MatchingChord.lower a i).val.val then isotopyArc a u i else
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (isotopyArc a u i ∘ unitInterval.symm)
      (TauCeti.isSmoothEmbedding_comp_diffeomorph MatchingChord.intervalReversal
        (isotopyArc a u i).isSmoothEmbedding)

/-- Reorientation changes only the compact parameter direction
(BHPW l.597–600). -/
theorem orientedIsotopyArc_apply {m : ℕ} (a : Matching m) (u : unitInterval)
    (i : Fin m) (t : unitInterval) :
    orientedIsotopyArc a u i t = isotopyArc a u i
      (if Even (MatchingChord.lower a i).val.val then t else unitInterval.symm t) := by
  by_cases h : Even (MatchingChord.lower a i).val.val
  all_goals simp [orientedIsotopyArc, h, TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply]

/-- Reorientation preserves the complete compact image at every time
(BHPW l.597–600). -/
theorem range_orientedIsotopyArc {m : ℕ} (a : Matching m) (u : unitInterval) (i : Fin m) :
    range (orientedIsotopyArc a u i) = range (isotopyArc a u i) := by
  by_cases h : Even (MatchingChord.lower a i).val.val
  · simp [orientedIsotopyArc, h]
  · simpa [orientedIsotopyArc, h, TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding] using
      unitInterval.symm_bijective.surjective.range_comp (isotopyArc a u i)

/-- The simultaneous smooth family with the admissible alternating
orientation of its fixed endpoints (BHPW l.597–620; F l.1203–1219). -/
def orientedIsotopyRealization {m : ℕ} (a : Matching m) (u : unitInterval) :
    EmbeddedBlueTangle m 0 where
  arc := orientedIsotopyArc a u
  circles := TauCeti.SmoothLinkEmbedding.empty
  arc_disjoint := fun i j hij => by
    simpa only [range_orientedIsotopyArc] using pairwise_disjoint_isotopyArc a u hij
  arc_circle_disjoint := fun _ j => Fin.elim0 j
  arc_interior := fun i t ht0 ht1 => by
    rw [orientedIsotopyArc_apply]
    split_ifs
    · exact (isotopyRealization a u).arc_interior i t ht0 ht1
    · exact (isotopyRealization a u).arc_interior i (unitInterval.symm t)
        (sub_pos.mpr ht1) (sub_lt_self 1 ht0)
  arc_boundary := fun i => by
    by_cases h : Even (MatchingChord.lower a i).val.val <;>
      simpa only [isotopyRealization, orientedIsotopyArc_apply, h, ↓reduceIte,
        unitInterval.symm_zero,
        unitInterval.symm_one, and_comm] using (isotopyRealization a u).arc_boundary i
  circle_interior := fun j => Fin.elim0 j

/-- Reorientation preserves all components of the moving tangle,
including their endpoints (BHPW l.597–620). -/
theorem carrier_orientedIsotopyRealization {m : ℕ} (a : Matching m) (u : unitInterval) :
    (orientedIsotopyRealization a u).carrier = (isotopyRealization a u).carrier := by
  simp only [EmbeddedBlueTangle.carrier_eq_components, orientedIsotopyRealization,
    isotopyRealization, range_orientedIsotopyArc]

/-- The whole smooth family fixes the incoming and outgoing endpoint
labels of the admissibly oriented matching (BHPW l.597–600). -/
theorem oriented_endpoint {m : ℕ} (a : Matching m) (u : unitInterval)
    (z : Fin m × Bool) :
    (orientedIsotopyRealization a u).endpoint z =
      (MatchingChord.orientedRealization a).endpoint z := by
  rcases z with ⟨i, b⟩
  cases b <;> by_cases h : Even (MatchingChord.lower a i).val.val
  all_goals simp only [orientedIsotopyRealization, EmbeddedBlueTangle.endpoint,
    orientedIsotopyArc_apply, MatchingChord.orientedRealization,
    MatchingChord.orientedArc_apply, h, ↓reduceIte, Bool.false_eq_true,
    unitInterval.symm_zero, unitInterval.symm_one]
  all_goals first
    | exact isotopyArc_endpoint a u i false
    | exact isotopyArc_endpoint a u i true

/-- The radially collared matching with the admissible alternating
boundary orientation (BHPW l.597–620; F l.1203–1219). -/
def orientedRealization {m : ℕ} (a : Matching m) : EmbeddedBlueTangle m 0 :=
  orientedIsotopyRealization a 1

/-- The oriented radial tangle occupies exactly the unoriented radial
tangle, including both ends of every component (BHPW l.597–620). -/
theorem carrier_orientedRealization {m : ℕ} (a : Matching m) :
    (orientedRealization a).carrier = (realization a).carrier := by
  rw [orientedRealization, carrier_orientedIsotopyRealization]
  have h (i : Fin m) : range (isotopyArc a 1 i) = range ((realization a).arc i) :=
    congrArg range (funext (isotopyArc_one a i))
  simp only [EmbeddedBlueTangle.carrier_eq_components, isotopyRealization, h,
    realization, realizationWithWidth]

/-- The admissibly oriented radial matching has the same entire
endpoint set as the original matching (BHPW l.597–600). -/
theorem range_oriented_endpoint {m : ℕ} (a : Matching m) :
    range (orientedRealization a).endpoint =
      range (fun i : Fin (2 * m) => MatchingChord.point (i.val : ℝ)) := by
  simpa only [orientedRealization, funext (oriented_endpoint a 1)] using
    MatchingChord.range_oriented_endpoint a

/-- The two oriented endpoint subsets are fixed separately during the
whole smooth isotopy (BHPW l.597–600; F l.1203–1219). -/
theorem range_oriented_endpoint_at {m : ℕ} (a : Matching m) (u : unitInterval) (b : Bool) :
    range (fun i => (orientedIsotopyRealization a u).endpoint (i, b)) =
      range (fun j : {j : Fin (2 * m) // Even j.val ↔ b = false} =>
        MatchingChord.point (j.val.val : ℝ)) := by
  simpa only [funext (fun i => oriented_endpoint a u (i, b))] using
    MatchingChord.range_oriented_endpoint_at a b

/-- The admissibly oriented matching retains the exact positive radial
collar of its entire carrier (BHPW l.597–620). -/
theorem exists_oriented_hasRadialEnds {m : ℕ} (a : Matching m) :
    ∃ ε : ℝ, (orientedRealization a).HasRadialEnds ε := by
  obtain ⟨ε, hε⟩ := exists_hasRadialEnds a
  refine ⟨ε, hε.1, hε.2.1, ?_⟩
  rw [carrier_orientedRealization, hε.2.2]
  exact (realization a).radialRange_eq_of_endpoints (orientedRealization a)
    ((range_endpoint a).trans (range_oriented_endpoint a).symm) ε

/-- The product of the oriented radial matching has the fixed radial
side rectangles used for foam stacking (BHPW l.597–620). -/
theorem exists_oriented_hasRadialSide {m : ℕ} (a : Matching m) :
    ∃ ε : ℝ, (orientedRealization a).HasRadialSide
      (range (orientedRealization a).productParametrization) ε :=
  (exists_oriented_hasRadialEnds a).imp (fun _ h => h.productTrace _)

/-- Reversing the arc parameters preserves joint smoothness of the
simultaneous isotopy (BHPW l.597–620). -/
theorem contMDiff_orientedIsotopyArc {m : ℕ} (a : Matching m) (i : Fin m) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, DiskPlane) ∞
      (fun p : unitInterval × unitInterval => orientedIsotopyArc a p.1 i p.2) := by
  by_cases h : Even (MatchingChord.lower a i).val.val
  · simpa only [orientedIsotopyArc_apply, h, ↓reduceIte] using contMDiff_isotopyArc a i
  · simpa only [orientedIsotopyArc_apply, h, ↓reduceIte, Function.comp_def] using
      (contMDiff_isotopyArc a i).comp
        (contMDiff_fst.prodMk (unitInterval.contMDiff_symm.comp contMDiff_snd))

/-- The oriented smooth family starts at the exact oriented chord
realization of #2185 (BHPW l.597–620). -/
theorem orientedIsotopyArc_zero {m : ℕ} (a : Matching m) (i : Fin m) (t : unitInterval) :
    orientedIsotopyArc a 0 i t = (MatchingChord.orientedRealization a).arc i t := by
  simp only [orientedIsotopyArc_apply, isotopyArc_zero, MatchingChord.orientedRealization,
    MatchingChord.orientedArc_apply, MatchingChord.realization]

/-- Every finite collection of oriented matching tangles admits one
positive radial collar width (BHPW l.597–620; F l.1213–1219). -/
theorem exists_common_orientedRadialEnds {m : ℕ} (s : Finset (Matching m)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, (orientedRealization a).HasRadialEnds ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨ε, hε0, hε⟩ := ih
    obtain ⟨δ, hδ⟩ := exists_oriented_hasRadialEnds a
    refine ⟨min ε δ, lt_min hε0 hδ.1, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hδ.mono _ (lt_min hε0 hδ.1) (min_le_right _ _)
    · exact (hε b hb).mono _ (lt_min hε0 hδ.1) (min_le_left _ _)

/-- The actual product fillings of any finite collection of matchings
have one common positive radial side collar (BHPW l.597–620). -/
theorem exists_common_orientedRadialSide {m : ℕ} (s : Finset (Matching m)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, (orientedRealization a).HasRadialSide
      (range (orientedRealization a).productParametrization) ε := by
  obtain ⟨ε, hε0, hε⟩ := exists_common_orientedRadialEnds s
  exact ⟨ε, hε0, fun a ha => (hε a ha).productTrace _⟩

end RadialMatching
end ExoticS4.Gl2.Blanchet
