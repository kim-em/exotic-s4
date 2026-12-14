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

private abbrev outsideCoverRelator (b : Bool) : FreeGroup (Fin 3 ⊕ Bool) :=
  FreeGroup.of (Sum.inr b) * (FreeGroup.map Sum.inl (outsideCapWord b))⁻¹

/-- The four word identifications of the inside and outside edges, with the
lower cap generators still present (X l.947–955, l.1037–1039). -/
def crossingCoverRelators : Set (FreeGroup (Fin 3 ⊕ Bool)) :=
  Set.range outsideCoverRelator ∪ Set.range insideCoverRelator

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

/-! ## Native stable-letter coordinates -/

private abbrev nativeRetained (i : Fin 3) : FreeGroup (Fin 3 ⊕ Bool) :=
  FreeGroup.of (Sum.inl i)

private abbrev nativeLower (b : Bool) : FreeGroup (Fin 3 ⊕ Bool) :=
  FreeGroup.of (Sum.inr b)

private abbrev nativeTwist : FreeGroup (Fin 3 ⊕ Bool) :=
  (nativeRetained 0 * (nativeRetained 1)⁻¹) ^ 2

private abbrev nativeMeridian : FreeGroup (Fin 3 ⊕ Bool) :=
  (nativeRetained 2)⁻¹

private def outsideNativeRelator : Bool → FreeGroup (Fin 3 ⊕ Bool)
  | false => nativeLower false * nativeRetained 1
  | true => (nativeLower true)⁻¹ * (nativeTwist⁻¹ * nativeRetained 1 * nativeTwist)⁻¹

private def insideNativeRelator : Bool → FreeGroup (Fin 3 ⊕ Bool)
  | false =>
    nativeMeridian * (nativeRetained 0)⁻¹ * nativeMeridian⁻¹ * (nativeLower false)⁻¹
  | true =>
    nativeMeridian * (nativeTwist⁻¹ * nativeRetained 0 * nativeTwist) * nativeMeridian⁻¹ *
      nativeLower true

private def nativeStrandRelators : Set (FreeGroup (Fin 3 ⊕ Bool)) :=
  Set.range outsideNativeRelator ∪ Set.range insideNativeRelator

private def nativeDiskRelator : FreeGroup (Fin 3 ⊕ Bool) :=
  ((nativeRetained 1)⁻¹ * nativeRetained 0) ^ (-2 : ℤ) * nativeTwist *
    (nativeLower false * (nativeLower true)⁻¹)⁻¹

/-- The five crossing edge relations in the native stable letters (X l.947–955 and
l.1034–1039). The indices `0` and `1` give the two upper letters and `2` gives the
nonpreferred crossing stable letter. The Boolean indices give the two lower letters.
For these letters `a, b, t, c, e`, put `m = t⁻¹` and `d = (a*b⁻¹)^2`.
The exterior strand relations are `b = c⁻¹` and `d⁻¹*b⁻¹*d = e`.
The interior relations are `c = m*a⁻¹*m⁻¹` and `e⁻¹ = m*d⁻¹*a*d*m⁻¹`. -/
def crossingGeometricRelators : Set (FreeGroup (Fin 3 ⊕ Bool)) :=
  insert nativeDiskRelator nativeStrandRelators

/-- Given group elements `a, b, c, e` satisfying the two exterior strand equations `b = c⁻¹`
and `e = ((a * b⁻¹) ^ 2)⁻¹ * b⁻¹ * (a * b⁻¹) ^ 2`, they satisfy the exterior disk equation
`(b⁻¹ * a) ^ (-2 : ℤ) * (a * b⁻¹) ^ 2 = c * e⁻¹` in the native stable-letter signs
(Paper X, §3.1, lines 947–955 and §3.2, lines 1034–1039). -/
theorem crossingDisk_eq_of_strandRelations {G : Type*} [Group G] {a b c e : G}
    (outer : b = c⁻¹) (inner : e = ((a * b⁻¹) ^ 2)⁻¹ * b⁻¹ * (a * b⁻¹) ^ 2) :
    (b⁻¹ * a) ^ (-2 : ℤ) * (a * b⁻¹) ^ 2 = c * e⁻¹ := by
  have hc : c = b⁻¹ := by rw [outer, inv_inv]
  simp only [hc, inner, zpow_neg, zpow_ofNat, pow_two]
  group

private theorem nativeDisk_eq_one {G : Type*} [Group G]
    (f : FreeGroup (Fin 3 ⊕ Bool) →* G)
    (outer : f (outsideNativeRelator false) = 1)
    (inner : f (outsideNativeRelator true) = 1) :
    f nativeDiskRelator = 1 := by
  simp only [outsideNativeRelator, map_mul, map_inv, map_pow, mul_eq_one_iff_eq_inv,
    inv_inv] at outer inner
  simp only [nativeDiskRelator, map_mul, map_inv, map_zpow, map_pow, mul_inv_eq_one]
  apply crossingDisk_eq_of_strandRelations (by rw [outer, inv_inv])
  apply inv_injective
  rw [inner]
  group

private theorem nativeNormalClosure :
    Subgroup.normalClosure crossingGeometricRelators =
      Subgroup.normalClosure nativeStrandRelators := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · apply PresentedGroup.mk_eq_one_iff.mp
      exact nativeDisk_eq_one (PresentedGroup.mk nativeStrandRelators)
        (PresentedGroup.one_of_mem (Or.inl ⟨false, rfl⟩))
        (PresentedGroup.one_of_mem (Or.inl ⟨true, rfl⟩))
    · exact Subgroup.subset_normalClosure hw
  · exact Subgroup.normalClosure_mono (Set.subset_insert _ _)

private def crossingSignWords : Fin 3 ⊕ Bool → FreeGroup (Fin 3 ⊕ Bool)
  | Sum.inl i => (nativeRetained i)⁻¹
  | Sum.inr false => nativeLower false
  | Sum.inr true => (nativeLower true)⁻¹

private theorem crossingSignWords_twice (w : FreeGroup (Fin 3 ⊕ Bool)) :
    FreeGroup.lift crossingSignWords (FreeGroup.lift crossingSignWords w) = w := by
  have h : (FreeGroup.lift crossingSignWords).comp (FreeGroup.lift crossingSignWords) =
      MonoidHom.id _ := by
    ext x
    rcases x with i | b
    · simp [crossingSignWords]
    · cases b <;> simp [crossingSignWords]
  exact DFunLike.congr_fun h w

private theorem crossingSignWords_outside (b : Bool) :
    FreeGroup.lift crossingSignWords (outsideNativeRelator b) = outsideCoverRelator b := by
  cases b <;>
    simp [outsideNativeRelator, outsideCoverRelator, outsideCapWord, linkTwistWord,
      crossingSignWords, MonoidHom.map_inv]

private theorem crossingSignWords_inside (b : Bool) :
    FreeGroup.lift crossingSignWords (insideNativeRelator b) = insideCoverRelator b := by
  cases b <;>
    simp [insideNativeRelator, insideCoverRelator, insideCapWord, linkTwistWord,
      crossingSignWords, MonoidHom.map_inv]

private def nativeStrandEquivCrossingCover :
    PresentedGroup nativeStrandRelators ≃* PresentedGroup crossingCoverRelators := by
  refine PresentedGroup.equivOfGeneratorWords crossingSignWords crossingSignWords ?_ ?_ ?_ ?_
  · rintro _ (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · rw [crossingSignWords_outside]
      exact PresentedGroup.one_of_mem (Or.inl ⟨b, rfl⟩)
    · rw [crossingSignWords_inside]
      exact PresentedGroup.one_of_mem (Or.inr ⟨b, rfl⟩)
  · rintro _ (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · rw [← crossingSignWords_outside, crossingSignWords_twice]
      exact PresentedGroup.one_of_mem (Or.inl ⟨b, rfl⟩)
    · rw [← crossingSignWords_inside, crossingSignWords_twice]
      exact PresentedGroup.one_of_mem (Or.inr ⟨b, rfl⟩)
  all_goals
    intro x
    rw [← FreeGroup.lift_apply_of (f := crossingSignWords) (x := x), crossingSignWords_twice]
    rfl

/-- Delete the redundant exterior disk relation and change the orientations of the
generators to obtain the crossing-cover presentation (X l.947–955 and l.1034–1039). -/
def crossingGeometricEquivCover :
    PresentedGroup crossingGeometricRelators ≃* PresentedGroup crossingCoverRelators :=
  (PresentedGroup.equivOfNormalClosureEq nativeNormalClosure).trans nativeStrandEquivCrossingCover

/-- Both upper letters and the nonpreferred crossing stable letter map to the
inverses of their corresponding retained generators (X l.947–955 and l.1034–1039). -/
@[simp] theorem crossingGeometricEquivCover_inl (i : Fin 3) :
    crossingGeometricEquivCover (PresentedGroup.of (Sum.inl i)) =
      (PresentedGroup.of (Sum.inl i))⁻¹ := by
  unfold crossingGeometricEquivCover
  rw [MulEquiv.trans_apply]
  change nativeStrandEquivCrossingCover
    (PresentedGroup.equivOfNormalClosureEq nativeNormalClosure (PresentedGroup.mk _ _)) = _
  rw [PresentedGroup.equivOfNormalClosureEq_mk]
  change nativeStrandEquivCrossingCover (PresentedGroup.of _) = _
  unfold nativeStrandEquivCrossingCover
  rw [PresentedGroup.equivOfGeneratorWords_of]
  exact map_inv (PresentedGroup.mk _) _

/-- The first lower letter is the first cap generator, and the second lower letter
is the inverse of the second cap generator (X l.947–955 and l.1034–1039). -/
@[simp] theorem crossingGeometricEquivCover_inr (b : Bool) :
    crossingGeometricEquivCover (PresentedGroup.of (Sum.inr b)) =
      if b then (PresentedGroup.of (Sum.inr b))⁻¹ else PresentedGroup.of (Sum.inr b) := by
  unfold crossingGeometricEquivCover
  rw [MulEquiv.trans_apply]
  change nativeStrandEquivCrossingCover
    (PresentedGroup.equivOfNormalClosureEq nativeNormalClosure (PresentedGroup.mk _ _)) = _
  rw [PresentedGroup.equivOfNormalClosureEq_mk]
  change nativeStrandEquivCrossingCover (PresentedGroup.of _) = _
  unfold nativeStrandEquivCrossingCover
  rw [PresentedGroup.equivOfGeneratorWords_of]
  cases b <;> simp [crossingSignWords, PresentedGroup.of]

end ExoticS4.KnotBar.Satellite.FourPlat
