import ExoticS4.Spikes.TorusTripleComplement

/-!
# The complement of the torus `T₄₅` after filling the other two tori with slope `-1`

This file takes the presentation of `ExoticS4.TorusTriple.Complement` with all cap slopes
zero, fills the tori of the bars `03` and `12` along `λ μ` (framing `-1`), and studies the
resulting group `G`, the group of the complement of `T₄₅` in `X(-1, -1, ·)`. Filling the
third torus with framing `w` gives the group `Filled w` of `X(-1, -1, w)`.

What is proved:

* `toInt : G →* Multiplicative ℤ` sends the torus meridian `l₄₅` and the cable letter `t₆₇`
  to the generator and the other sixteen generators to `1`, and it is onto. So the
  meridian has infinite order (`l45_zpow_injective`).
* If the meridian generates `G` (`MeridianGenerates`), then `toInt` is an isomorphism
  (`toInt_injective`), the strand meridians `a₄₅`, `e₄₅` are trivial, and `Filled w` is
  the trivial group for every framing `w` (`subsingleton_filled`).

`MeridianGenerates` is a hypothesis here, not a theorem. The coset enumeration of
`scripts/torus-single-complement.g` confirms it in GAP, but it needs a table of more than a
million cosets over `⟨l₄₅⟩`, and Tietze reduction stops at three generators `q`, `t₆₇`,
`t₀₃` with thirteen relators of length up to 136. A Lean certificate in the style of
`ExoticS4.TorusTriple.Complement` therefore needs a derivation that the enumeration does
not supply.
-/

namespace ExoticS4.TorusTriple.Single

open ExoticS4.TorusTriple.Complement CGen

/-- The filling relator `λ μ^{-w}` of a bar with strand meridians `a`, `e` and torus
meridian `l`. -/
def fill (a e l : CGen) (w : ℤ) : FreeGroup CGen := v l * (v a * v e) ^ (-w)

/-- The relators of the complement of `T₄₅` in `X(-1, -1, ·)`: zero cap slopes, and the
tori of bars `03` and `12` filled with framing `-1`. -/
def rels : Set (FreeGroup CGen) :=
  Complement.rels 0 ∪ {fill a03 e03 l03 (-1), fill a12 e12 l12 (-1)}

/-- The group of the complement of `T₄₅` in `X(-1, -1, ·)`. -/
abbrev G : Type := PresentedGroup rels

/-- The relators of `X(-1, -1, w)`. -/
def filledRels (w : ℤ) : Set (FreeGroup CGen) := rels ∪ {fill a45 e45 l45 w}

/-- The group of `X(-1, -1, w)`. -/
abbrev Filled (w : ℤ) : Type := PresentedGroup (filledRels w)

/-- The torus meridian `l₄₅` and the cable letter go to the generator of `ℤ`. -/
def deg : CGen → Multiplicative ℤ
  | l45 => Multiplicative.ofAdd 1
  | t67 => Multiplicative.ofAdd 1
  | _ => 1

/-- The induced map of the free group. -/
def degF : FreeGroup CGen →* Multiplicative ℤ := FreeGroup.lift deg

/-- Every relator has degree zero. -/
theorem degF_rel {r : FreeGroup CGen} (hr : r ∈ rels) : degF r = 1 := by
  simp only [rels, Complement.rels, Set.mem_union, Set.mem_ofPred_eq, List.mem_append,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with (((((hr | hr) | hr) | hr) | hr) | hr) | (rfl | rfl)
  · revert r
    simp [relO, degF, deg, x7, commutatorElement_def]
  · revert r
    simp [relCable, degF, deg, x7, x6]
  · revert r
    simp [rel03, bar, degF, deg, x6, x3, s38, s39, al, z, commutatorElement_def]
  · revert r
    simp [rel12, bar, degF, deg, x7, s18, s29, z, commutatorElement_def]
  · revert r
    simp [rel45, bar, degF, deg, x6, x7, z, commutatorElement_def]
  · revert r
    simp [caps, degF, deg, x3, s38, al, z]
  · simp [fill, degF, deg]
  · simp [fill, degF, deg]

/-- The degree on the group of the complement of `T₄₅`. -/
def toInt : G →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := deg) fun _ hr => degF_rel hr

/-- The degree of a generator. -/
@[simp]
theorem toInt_of (x : CGen) : toInt (PresentedGroup.of x) = deg x :=
  PresentedGroup.toGroup.of _

/-- The torus meridian `l₄₅` in `G`. -/
def meridian : G := PresentedGroup.of l45

/-- The degree of a power of the meridian. -/
theorem toInt_meridian_zpow (n : ℤ) : toInt (meridian ^ n) = Multiplicative.ofAdd n := by
  simp [meridian, deg, ← ofAdd_zsmul]

/-- The degree is onto. -/
theorem toInt_surjective : Function.Surjective toInt := fun n =>
  ⟨meridian ^ n.toAdd, by rw [toInt_meridian_zpow, ofAdd_toAdd]⟩

/-- The meridian of `T₄₅` has infinite order in the group of the complement. -/
theorem meridian_zpow_injective : Function.Injective fun n : ℤ => meridian ^ n := by
  intro m n h
  simpa [toInt_meridian_zpow] using congrArg toInt h

/-- The meridian of `T₄₅` generates the group of its complement in `X(-1, -1, ·)`. -/
def MeridianGenerates : Prop := Subgroup.closure {meridian} = ⊤

/-- If the meridian generates, every element is the power of the meridian given by its
degree. -/
theorem eq_meridian_zpow (h : MeridianGenerates) (g : G) :
    g = meridian ^ (toInt g).toAdd := by
  have hg : g ∈ Subgroup.zpowers meridian := by
    rw [Subgroup.zpowers_eq_closure, h]
    trivial
  obtain ⟨k, rfl⟩ := hg
  simp [toInt_meridian_zpow]

/-- If the meridian generates, the degree is injective, so the group of the complement of
`T₄₅` is infinite cyclic. -/
theorem toInt_injective (h : MeridianGenerates) : Function.Injective toInt := by
  intro g g' hgg
  rw [eq_meridian_zpow h g, eq_meridian_zpow h g', hgg]

/-- If the meridian generates, every generator of degree zero is trivial: all of them
except `l₄₅` and `t₆₇`. -/
theorem of_eq_one (h : MeridianGenerates) {x : CGen} (hx : deg x = 1) :
    (PresentedGroup.of x : G) = 1 :=
  toInt_injective h (by simp [hx])

/-- If the meridian generates, the cable letter is the meridian. -/
theorem of_t67 (h : MeridianGenerates) : (PresentedGroup.of t67 : G) = meridian :=
  toInt_injective h (by simp [meridian, deg])

/-- The meridian generates exactly when the sixteen generators of degree zero are trivial
and the cable letter is the meridian. This is the list of equations a certificate has to
derive. -/
theorem meridianGenerates_iff :
    MeridianGenerates ↔
      (∀ x : CGen, deg x = 1 → (PresentedGroup.of x : G) = 1) ∧
        (PresentedGroup.of t67 : G) = meridian := by
  refine ⟨fun h => ⟨fun x hx => of_eq_one h hx, of_t67 h⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  rw [MeridianGenerates, eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨x, rfl⟩
  have key {x : CGen} (hx : deg x = 1) :
      (PresentedGroup.of x : G) ∈ Subgroup.closure {meridian} := by
    rw [h₁ x hx]
    exact one_mem _
  cases x
  case l45 => exact Subgroup.subset_closure rfl
  case t67 =>
    rw [SetLike.mem_coe, h₂]
    exact Subgroup.subset_closure rfl
  all_goals exact key rfl

/-- The quotient map from the group of the complement of `T₄₅` to the group of
`X(-1, -1, w)`. -/
def toFilled (w : ℤ) : G →* Filled w :=
  PresentedGroup.toGroup (f := PresentedGroup.of) fun r hr => by
    have h : FreeGroup.lift (PresentedGroup.of (rels := filledRels w)) =
        PresentedGroup.mk (filledRels w) := by
      ext x
      simp [PresentedGroup.of]
    rw [h]
    exact PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure (Or.inl hr))

/-- The quotient map on generators. -/
@[simp]
theorem toFilled_of (w : ℤ) (x : CGen) :
    toFilled w (PresentedGroup.of x) = PresentedGroup.of x :=
  PresentedGroup.toGroup.of _

/-- The filling relation of the third torus. -/
theorem filled_l45 (w : ℤ) :
    (PresentedGroup.of l45 : Filled w) =
      (PresentedGroup.of a45 * PresentedGroup.of e45) ^ w := by
  have h : PresentedGroup.mk (filledRels w) (fill a45 e45 l45 w) = 1 :=
    PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure (Or.inr rfl))
  simpa [fill, PresentedGroup.of, mul_inv_eq_one] using h

/-- If the meridian of `T₄₅` generates the group of its complement, then `X(-1, -1, w)` is
simply connected for every framing `w` of the third torus. -/
theorem subsingleton_filled (h : MeridianGenerates) (w : ℤ) : Subsingleton (Filled w) := by
  have hgen (x : CGen) : (PresentedGroup.of x : Filled w) = 1 := by
    have key {x : CGen} (hx : deg x = 1) : (PresentedGroup.of x : Filled w) = 1 := by
      rw [← toFilled_of, of_eq_one h hx, map_one]
    have hl : (PresentedGroup.of l45 : Filled w) = 1 := by
      rw [filled_l45, key (x := a45) rfl, key (x := e45) rfl, one_mul, one_zpow]
    cases x
    case l45 => exact hl
    case t67 => rw [← toFilled_of, of_t67 h, meridian, toFilled_of, hl]
    all_goals exact key rfl
  have hid : MonoidHom.id (Filled w) = 1 := PresentedGroup.ext fun x => by simp [hgen]
  exact ⟨fun g g' => by
    rw [← MonoidHom.id_apply (Filled w) g, ← MonoidHom.id_apply (Filled w) g', hid]
    rfl⟩

end ExoticS4.TorusTriple.Single
