import ExoticS4.Paper.Manifold.FourPlatPresentationWords
import TauCeti.GroupTheory.Presentation.Tietze

/-!
# Elimination for the four-plat crossing cover

The four algebraic identifications express the lower-cap generators in
terms of the upper words and the crossing stable letter. Eliminating the
two auxiliary generators leaves precisely the two lower-cap relators from
X l.1034–1039.
-/

namespace ExoticS4.KnotBar.Satellite.FourPlat

/-- The outside words for the `14` and `23` cap generators
(X l.1034–1039). -/
def outsideCapWord : Bool → FreeGroup (Fin 3)
  | false => FreeGroup.of 1
  | true => linkTwistWord⁻¹ * (FreeGroup.of 1)⁻¹ * linkTwistWord

/-- The two inside words, transported by the crossing stable letter
(X l.947–955, l.1034–1039). -/
def insideCapWord : Bool → FreeGroup (Fin 3)
  | false => FreeGroup.of 2 * FreeGroup.of 0 * (FreeGroup.of 2)⁻¹
  | true => FreeGroup.of 2 * (linkTwistWord⁻¹ * (FreeGroup.of 0)⁻¹ * linkTwistWord) *
      (FreeGroup.of 2)⁻¹

private def insideCoverRelator (b : Bool) : FreeGroup (Fin 3 ⊕ Bool) :=
  FreeGroup.map Sum.inl (insideCapWord b) * (FreeGroup.of (Sum.inr b))⁻¹

/-- The four word identifications of the inside and outside edges, with the
lower cap generators still present (X l.947–955, l.1037–1039). -/
def crossingCoverRelators : Set (FreeGroup (Fin 3 ⊕ Bool)) :=
  Set.range (fun b ↦ FreeGroup.of (Sum.inr b) *
    (FreeGroup.map Sum.inl (outsideCapWord b))⁻¹) ∪ Set.range insideCoverRelator

private def substituteCaps : FreeGroup (Fin 3 ⊕ Bool) →* FreeGroup (Fin 3) :=
  FreeGroup.lift (Sum.elim FreeGroup.of outsideCapWord)

private theorem substituteCaps_retained (w : FreeGroup (Fin 3)) :
    substituteCaps (FreeGroup.map Sum.inl w) = w := by
  have h : substituteCaps.comp (FreeGroup.map Sum.inl) = MonoidHom.id _ := by
    ext i
    simp [substituteCaps]
  exact DFunLike.congr_fun h w

private theorem substituteCaps_relator (b : Bool) :
    substituteCaps (insideCoverRelator b) =
      if b then straightLowerRelator else linkRelatorOne := by
  cases b <;>
    simp only [insideCoverRelator, map_mul, map_inv, substituteCaps_retained,
      show ∀ b : Bool, substituteCaps (FreeGroup.of (Sum.inr b)) = outsideCapWord b from
        fun _ ↦ FreeGroup.lift_apply_of,
      insideCapWord, outsideCapWord, linkRelatorOne, straightLowerRelator, reduceCtorEq,
      ite_false, ite_true]
  group

private theorem substituteCaps_relators :
    substituteCaps '' Set.range insideCoverRelator = straightLowerRelators := by
  ext r
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    cases b <;> simp [substituteCaps_relator, straightLowerRelators]
  · simp only [straightLowerRelators, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨_, ⟨false, rfl⟩, by rw [substituteCaps_relator]; rfl⟩
    · exact ⟨_, ⟨true, rfl⟩, by rw [substituteCaps_relator]; rfl⟩

/-- Eliminating the two lower-cap generators leaves precisely the straight
lower-slice presentation (X l.1037–1039). -/
def crossingCoverWordsEquiv : PresentedGroup crossingCoverRelators ≃* StraightLowerGroup :=
  (PresentedGroup.eliminateGenerators outsideCapWord (Set.range insideCoverRelator)).trans
    (PresentedGroup.equivOfNormalClosureEq
      (congrArg Subgroup.normalClosure substituteCaps_relators))

/-- The retained-generator map into the four edge-word presentation
(X l.1034–1039). -/
def retainedCrossingWords : FreeGroup (Fin 3) →* PresentedGroup crossingCoverRelators :=
  (PresentedGroup.mk crossingCoverRelators).comp (FreeGroup.map Sum.inl)

private theorem crossingCoverWordsEquiv_symm_mk (w : FreeGroup (Fin 3)) :
    crossingCoverWordsEquiv.symm (PresentedGroup.mk straightLowerRelators w) =
      retainedCrossingWords w := by
  change (PresentedGroup.eliminateGenerators outsideCapWord (Set.range insideCoverRelator)).symm
    ((PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure
      substituteCaps_relators)).symm (PresentedGroup.mk straightLowerRelators w)) = _
  rw [PresentedGroup.equivOfNormalClosureEq_symm_mk]
  exact PresentedGroup.eliminateGenerators_symm_mk outsideCapWord (Set.range insideCoverRelator) w

/-- The algebraic kernel after eliminating the two lower generators is the
normal closure of the two displayed lower-cap relators (X l.1037–1039). -/
theorem ker_retainedCrossingWords :
    retainedCrossingWords.ker = Subgroup.normalClosure straightLowerRelators := by
  ext w
  change retainedCrossingWords w = 1 ↔ w ∈ Subgroup.normalClosure straightLowerRelators
  rw [← crossingCoverWordsEquiv_symm_mk, ← map_one crossingCoverWordsEquiv.symm,
    MulEquiv.apply_eq_iff_eq, PresentedGroup.mk_eq_one_iff]

end ExoticS4.KnotBar.Satellite.FourPlat
