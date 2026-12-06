import ExoticS4.Paper.Manifold.SatelliteLink

/-!
# The two readings of the four-plat presentation

The straight lower slice in the plotted chart conjugates the middle pair by
`d⁻¹`, where `d = (u⁻¹ v)²`. The presentation in `SatelliteLink` uses `d`
(X l.1034–1039). Exchanging the two top meridians and inverting the crossing
meridian gives an exact change of presentation.
-/

namespace ExoticS4.KnotBar.Satellite.FourPlat

/-- The cap `23` relator in the straight, path-order lower slice
(X l.947–950, l.1034–1039). -/
def straightLowerRelator : FreeGroup (Fin 3) :=
  FreeGroup.of 2 * (linkTwistWord⁻¹ * (FreeGroup.of 0)⁻¹ * linkTwistWord) *
    (FreeGroup.of 2)⁻¹ * (linkTwistWord⁻¹ * FreeGroup.of 1 * linkTwistWord)

/-- The two actual lower-cap equations in path order (X l.1037–1039). -/
def straightLowerRelators : Set (FreeGroup (Fin 3)) :=
  {linkRelatorOne, straightLowerRelator}

/-- The presentation with the straight lower-slice convention. -/
abbrev StraightLowerGroup := PresentedGroup straightLowerRelators

private def swapWords : FreeGroup (Fin 3) →* FreeGroup (Fin 3) :=
  FreeGroup.lift ![FreeGroup.of 1, FreeGroup.of 0, (FreeGroup.of 2)⁻¹]

@[simp] private theorem swapWords_0 : swapWords (FreeGroup.of 0) = FreeGroup.of 1 :=
  FreeGroup.lift_apply_of

@[simp] private theorem swapWords_1 : swapWords (FreeGroup.of 1) = FreeGroup.of 0 :=
  FreeGroup.lift_apply_of

@[simp] private theorem swapWords_2 : swapWords (FreeGroup.of 2) = (FreeGroup.of 2)⁻¹ :=
  FreeGroup.lift_apply_of

private theorem swapWords_involutive : swapWords.comp swapWords = MonoidHom.id _ := by
  ext i
  fin_cases i <;> simp

private theorem swapWords_twist : swapWords linkTwistWord = linkTwistWord⁻¹ := by
  simp only [linkTwistWord, map_mul, map_inv, swapWords_0, swapWords_1, pow_two]
  group

private theorem swapWords_first :
    swapWords linkRelatorOne = (FreeGroup.of 2)⁻¹ * linkRelatorOne⁻¹ * FreeGroup.of 2 := by
  simp only [linkRelatorOne, map_mul, map_inv, swapWords_0, swapWords_1, swapWords_2]
  group

private theorem swapWords_straight :
    swapWords straightLowerRelator = (FreeGroup.of 2)⁻¹ * linkRelatorTwo⁻¹ * FreeGroup.of 2 := by
  simp only [straightLowerRelator, linkRelatorTwo, map_mul, map_inv, swapWords_0, swapWords_1,
    swapWords_2, swapWords_twist]
  group

private theorem swapWords_second :
    swapWords linkRelatorTwo = (FreeGroup.of 2)⁻¹ * straightLowerRelator⁻¹ * FreeGroup.of 2 := by
  simp only [straightLowerRelator, linkRelatorTwo, map_mul, map_inv, swapWords_0, swapWords_1,
    swapWords_2, swapWords_twist]
  group

private theorem kill_swapWords {r s : FreeGroup (Fin 3)} (rels : Set (FreeGroup (Fin 3)))
    (hs : s ∈ rels) (hr : swapWords r = (FreeGroup.of 2)⁻¹ * s⁻¹ * FreeGroup.of 2) :
    PresentedGroup.mk rels (swapWords r) = 1 := by
  simp only [hr, map_mul, map_inv, PresentedGroup.one_of_mem hs, inv_one, mul_one,
    inv_mul_cancel]

private def toLink : StraightLowerGroup →* LinkGroup :=
  QuotientGroup.lift _ ((PresentedGroup.mk linkRelators).comp swapWords)
    (Subgroup.normalClosure_le_normal (by
      intro r hr
      apply MonoidHom.mem_ker.mpr
      change PresentedGroup.mk linkRelators (swapWords r) = 1
      rcases (show r = linkRelatorOne ∨ r = straightLowerRelator from by
        simpa only [straightLowerRelators, Set.mem_insert_iff, Set.mem_singleton_iff] using hr)
        with rfl | rfl
      · exact kill_swapWords _ (by simp [linkRelators]) swapWords_first
      · exact kill_swapWords _ (by simp [linkRelators]) swapWords_straight))

private def fromLink : LinkGroup →* StraightLowerGroup :=
  QuotientGroup.lift _ ((PresentedGroup.mk straightLowerRelators).comp swapWords)
    (Subgroup.normalClosure_le_normal (by
      intro r hr
      apply MonoidHom.mem_ker.mpr
      change PresentedGroup.mk straightLowerRelators (swapWords r) = 1
      rcases (show r = linkRelatorOne ∨ r = linkRelatorTwo from by
        simpa only [linkRelators, Set.mem_insert_iff, Set.mem_singleton_iff] using hr)
        with rfl | rfl
      · exact kill_swapWords _ (by simp [straightLowerRelators]) swapWords_first
      · exact kill_swapWords _ (by simp [straightLowerRelators]) swapWords_second))

private theorem swapWords_twice (r : FreeGroup (Fin 3)) : swapWords (swapWords r) = r :=
  DFunLike.congr_fun swapWords_involutive r

/-- The signed change of generators from the straight lower-slice presentation
to the paper's presentation (X l.1034–1039). -/
def straightLowerEquivLink : StraightLowerGroup ≃* LinkGroup :=
  MonoidHom.toMulEquiv toLink fromLink
    ((MonoidHom.cancel_right (PresentedGroup.mk_surjective straightLowerRelators)).mp
      (MonoidHom.ext fun r ↦ congrArg (PresentedGroup.mk straightLowerRelators)
        (swapWords_twice r)))
    ((MonoidHom.cancel_right (PresentedGroup.mk_surjective linkRelators)).mp
      (MonoidHom.ext fun r ↦ congrArg (PresentedGroup.mk linkRelators) (swapWords_twice r)))

@[simp] theorem straightLowerEquivLink_u :
    straightLowerEquivLink (PresentedGroup.of 0) = LinkGroup.v := by
  change PresentedGroup.mk linkRelators (swapWords (FreeGroup.of 0)) = _
  rw [swapWords_0]
  rfl

@[simp] theorem straightLowerEquivLink_v :
    straightLowerEquivLink (PresentedGroup.of 1) = LinkGroup.u := by
  change PresentedGroup.mk linkRelators (swapWords (FreeGroup.of 1)) = _
  rw [swapWords_1]
  rfl

@[simp] theorem straightLowerEquivLink_meridian :
    straightLowerEquivLink (PresentedGroup.of 2) = LinkGroup.mJ⁻¹ := by
  change PresentedGroup.mk linkRelators (swapWords (FreeGroup.of 2)) = _
  rw [swapWords_2, map_inv]
  rfl

/-- The positive disk longitude `u d⁻¹ u⁻¹ d` becomes `lJ` under the same
change of presentation (X l.1036–1037). -/
theorem straightLowerEquivLink_longitude :
    straightLowerEquivLink
      (PresentedGroup.mk straightLowerRelators
        (FreeGroup.of 0 * linkTwistWord⁻¹ * (FreeGroup.of 0)⁻¹ * linkTwistWord)) =
      LinkGroup.lJ := by
  change PresentedGroup.mk linkRelators
    (swapWords (FreeGroup.of 0 * linkTwistWord⁻¹ * (FreeGroup.of 0)⁻¹ * linkTwistWord)) = _
  simp only [map_mul, map_inv, swapWords_0, swapWords_twist, inv_inv]
  change LinkGroup.v * LinkGroup.c * LinkGroup.v⁻¹ * LinkGroup.c⁻¹ = LinkGroup.lJ
  simpa only [LinkGroup.c, LinkGroup.lJ, mul_assoc] using
    LinkGroup.strand_product_eq LinkGroup.u LinkGroup.v

end ExoticS4.KnotBar.Satellite.FourPlat
