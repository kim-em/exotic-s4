/-
Generator reduction under the rigidity hypothesis (node K.3 of `blueprint/blueprint-F.md`, in the
form available before the bar construction; paper F, l.1328-1330).
-/
module

public import ExoticS4.Lib.Strict.Hochschild
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Natural transformations are determined on split generators

"For exact functors out of perfect categories it suffices to calculate their space of natural
transformations on full split-generating subcategories" (F l.1328-1330).

Here `C` is a linear category with units, `ι : I → C.Obj` a family of objects (the generators,
spanning a full subcategory), and every object `a` of `C` is a retract of a finite direct sum of
generators. That is expressed without forming sums: a `Split ι a` is a finite family of arrows
`i_j : a → ι (g j)`, `p_j : ι (g j) → a` with `∑ p_j ∘ i_j = 1`. Shifts are covered by taking
`C = C₀.grLin`, cones are not: this is split generation of an additive idempotent-complete
category, which is the situation of a linear category of webs.

For a unital complex of bimodules `M` with no cohomology in negative degrees:

* `Coeff.exists_primitive_of_generators`: a degree-zero cocycle of the Hochschild tower over
  `C` whose components at the generators are coboundaries is a coboundary;
* `Coeff.exists_cocycle_of_generators`: a family of degree-zero cocycles `x i ∈ B (ι i) (ι i)`
  that is natural up to coboundaries for arrows between generators is, up to coboundaries, the
  family of components at the generators of a degree-zero cocycle of the tower over `C`.

With `Coeff.exists_primitive_of_neg` this says that restriction to the generators is an
isomorphism on cohomology in degrees `≤ 0`, under the rigidity hypothesis. The statement of
F for all degrees and for cones (Morita invariance of the transformation complex) needs the
bar construction and is not proved here.
-/

@[expose] public section

namespace ExoticS4.Strict

open Finset

variable {k : Type} [CommRing k]

/-- Units for a linear category. -/
structure LinCat.Units (C : LinCat k) where
  /-- The identity arrows. -/
  one : ∀ a, C.Hom a a
  one_comp : ∀ {a b} (f : C.Hom a b), C.comp a b b (one b) f = f
  comp_one : ∀ {a b} (f : C.Hom a b), C.comp a a b f (one a) = f

variable {C : LinCat k}

/-- The object `a` is a retract of a finite direct sum of the objects `ι (g j)`: arrows
`i_j : a → ι (g j)` and `p_j : ι (g j) → a` with `∑ p_j ∘ i_j = 1`. -/
structure Split (u : C.Units) {I : Type} (ι : I → C.Obj) (a : C.Obj) where
  /-- The index set of the summands. -/
  J : Type
  [fin : Fintype J]
  /-- The summands. -/
  g : J → I
  /-- The components of the inclusion. -/
  i : ∀ j, C.Hom a (ι (g j))
  /-- The components of the projection. -/
  p : ∀ j, C.Hom (ι (g j)) a
  sum : ∑ j, C.comp a (ι (g j)) a (p j) (i j) = u.one a

attribute [instance] Split.fin

namespace Coeff

variable (M : Coeff C)

/-- The bimodule is unital. -/
structure Unital (u : C.Units) : Prop where
  l_one : ∀ a b (x : (M.B a).X b), M.l a (u.one b) x = x
  r_one : ∀ a b (x : (M.B a).X b), M.r b (u.one a) x = x

variable {M} {u : C.Units} {I : Type} {ι : I → C.Obj}

/-- Resolution of the right action through a splitting of the source object. -/
theorem r_split {a : C.Obj} (S : Split u ι a) {a' b : C.Obj}
    (f : C.Hom a a') (z : (M.B a').X b) :
    M.r b f z = ∑ j, M.r b (S.i j) (M.r b (C.comp _ _ _ f (S.p j)) z) := by
  have h : ∀ j, M.r b (S.i j) (M.r b (C.comp _ _ _ f (S.p j)) z) =
      M.r b (C.comp _ _ _ f (C.comp _ _ _ (S.p j) (S.i j))) z := by
    intro j
    rw [M.r_r, C.assoc]
  simp only [h]
  rw [← LinearMap.sum_apply, ← map_sum, ← map_sum, S.sum, u.comp_one]

/-- Resolution of the left action through a splitting of the target object. -/
theorem l_split {a : C.Obj} (S : Split u ι a) {a₀ b : C.Obj}
    (f : C.Hom b a) (z : (M.B a₀).X b) :
    M.l a₀ f z = ∑ j, M.l a₀ (S.p j) (M.l a₀ (C.comp _ _ _ (S.i j) f) z) := by
  have h : ∀ j, M.l a₀ (S.p j) (M.l a₀ (C.comp _ _ _ (S.i j) f) z) =
      M.l a₀ (C.comp _ _ _ (C.comp _ _ _ (S.p j) (S.i j)) f) z := by
    intro j
    rw [M.l_l, C.assoc]
  simp only [h]
  rw [← LinearMap.sum_apply, ← map_sum, ← LinearMap.sum_apply, ← map_sum, S.sum, u.one_comp]

variable [∀ a b : C.Obj, Module.Projective k (C.Hom a b)]

/-- **Generator reduction, uniqueness.** Under the rigidity hypothesis, a degree-zero cocycle of
the Hochschild tower whose components at the generators are coboundaries is a coboundary. -/
theorem exists_primitive_of_generators (hu : M.Unital u) (hS : ∀ a, Nonempty (Split u ι a))
    (h : M.NegExact) {φ : M.tower.Tot} (hφ : φ ∈ M.tower.totDeg 0) (hD : M.tower.D φ = 0)
    (h0 : ∀ i, ∃ y ∈ M.deg (ι i) (ι i) (-1), M.d (ι i) (ι i) y = φ 0 (ι i)) :
    ∃ ψ ∈ M.tower.totDeg (-1), M.tower.D ψ = φ := by
  choose y hy hdy using h0
  refine M.exists_primitive_of_zeroth h hφ hD fun a => ?_
  obtain ⟨S⟩ := hS a
  let φ₁ : ∀ b b', C.Hom b b' →ₗ[k] (M.B b).X b' := φ 1
  have hφ1 : ∀ (b b' : C.Obj) (f : C.Hom b b'), φ₁ b b' f ∈ M.deg b b' (-1) := by
    intro b b' f
    have := hφ 1 b b' f
    have e : (0 : ℤ) - ((1 : ℕ) : ℤ) = -1 := by norm_num
    rw [e] at this
    exact this
  refine ⟨∑ j, M.r a (S.i j) (φ₁ (ι (S.g j)) a (S.p j) + M.l _ (S.p j) (y (S.g j))),
    sum_mem fun j _ => M.r_deg a (S.i j) _ _
      (add_mem (hφ1 _ _ _) (M.l_deg _ (S.p j) _ _ (hy _))), ?_⟩
  let φ₀ : (M.B a).X a := φ 0 a
  have e : ∀ j, M.d a a (M.r a (S.i j) (φ₁ (ι (S.g j)) a (S.p j) + M.l _ (S.p j) (y (S.g j)))) =
      M.r a (S.i j) (M.r a (C.comp _ _ _ (u.one a) (S.p j)) φ₀) := by
    intro j
    have hn : M.d _ _ (φ₁ (ι (S.g j)) a (S.p j)) =
        M.r a (S.p j) φ₀ - M.l _ (S.p j) (φ 0 (ι (S.g j))) :=
      (M.natural_of_cocycle hD _ _ (S.p j)).2
    rw [M.d_r, map_add, M.d_l, hdy, hn, sub_add_cancel, u.one_comp]
  rw [map_sum]
  simp only [e]
  rw [← M.r_split S (u.one a) φ₀, hu.r_one]

/-- **Generator reduction, existence.** Under the rigidity hypothesis, a family of degree-zero
cocycles at the generators that is natural up to coboundaries for arrows between generators
is, up to coboundaries, the restriction of a degree-zero cocycle of the tower over `C`:
`φ 0 (ι i) = x i + d y`. -/
theorem exists_cocycle_of_generators (hu : M.Unital u) (hS : ∀ a, Nonempty (Split u ι a))
    (h : M.NegExact) (x : ∀ i, (M.B (ι i)).X (ι i)) (hx : ∀ i, x i ∈ M.deg (ι i) (ι i) 0)
    (hdx : ∀ i, M.d (ι i) (ι i) (x i) = 0)
    (hnat : ∀ i i' (f : C.Hom (ι i) (ι i')),
      ∃ y ∈ M.deg (ι i) (ι i') (-1),
        M.d (ι i) (ι i') y = M.r (ι i') f (x i') - M.l (ι i) f (x i)) :
    ∃ φ ∈ M.tower.totDeg 0, M.tower.D φ = 0 ∧
      ∀ i, ∃ y ∈ M.deg (ι i) (ι i) (-1), x i + M.d (ι i) (ι i) y = φ 0 (ι i) := by
  classical
  choose y hy hdy using hnat
  let S : ∀ a, Split u ι a := fun a => (hS a).some
  let X : ∀ a, (M.B a).X a := fun a =>
    ∑ j, M.l a ((S a).p j) (M.r _ ((S a).i j) (x ((S a).g j)))
  have hX : ∀ a, X a ∈ M.deg a a 0 := fun a =>
    sum_mem fun j _ => M.l_deg a _ _ _ (M.r_deg _ _ _ _ (hx _))
  have hdX : ∀ a, M.d a a (X a) = 0 := by
    intro a
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [M.d_l, M.d_r, hdx, map_zero, map_zero]
  -- the component at `f : ι i → a'` or `a → ι i'` of the naturality homotopy
  have key : ∀ a a' (f : C.Hom a a'),
      M.r a' f (X a') - M.l a f (X a) =
        M.d a a' (∑ j', ∑ j, M.l a ((S a').p j') (M.r _ ((S a).i j)
          (y _ _ (C.comp _ _ _ (C.comp _ _ _ ((S a').i j') f) ((S a).p j))))) := by
    intro a a' f
    have e1 : M.r a' f (X a') = ∑ j', ∑ j, M.l a ((S a').p j') (M.r _ ((S a).i j)
        (M.r _ (C.comp _ _ _ (C.comp _ _ _ ((S a').i j') f) ((S a).p j)) (x ((S a').g j')))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [← M.l_r, M.r_r, M.r_split (S a), map_sum]
    have e2 : M.l a f (X a) = ∑ j', ∑ j, M.l a ((S a').p j') (M.r _ ((S a).i j)
        (M.l _ (C.comp _ _ _ (C.comp _ _ _ ((S a').i j') f) ((S a).p j)) (x ((S a).g j)))) := by
      rw [map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [M.l_l, M.l_split (S a')]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [← C.assoc, M.l_r]
    rw [e1, e2, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [M.d_l, M.d_r, hdy, map_sub, map_sub]
  obtain ⟨φ, hφ, hD, h0⟩ := M.exists_cocycle_of_natural h X hX hdX fun a a' f =>
    ⟨_, sum_mem fun j' _ => sum_mem fun j _ =>
      M.l_deg a _ _ _ (M.r_deg _ _ _ _ (hy _ _ _)), (key a a' f).symm⟩
  refine ⟨φ, hφ, hD, fun i => ?_⟩
  refine ⟨∑ j, M.l (ι i) ((S (ι i)).p j) (y _ _ ((S (ι i)).i j)),
    sum_mem fun j _ => M.l_deg _ _ _ _ (hy _ _ _), ?_⟩
  have e : ∀ j, M.d (ι i) (ι i) (M.l (ι i) ((S (ι i)).p j) (y _ _ ((S (ι i)).i j))) =
      M.l (ι i) ((S (ι i)).p j) (M.r _ ((S (ι i)).i j) (x ((S (ι i)).g j))) -
        M.l (ι i) ((S (ι i)).p j)
          (M.l (ι i) (C.comp _ _ _ ((S (ι i)).i j) (u.one (ι i))) (x i)) := by
    intro j
    rw [M.d_l, hdy, map_sub, u.comp_one]
  rw [map_sum]
  simp only [e]
  rw [Finset.sum_sub_distrib, ← M.l_split (S (ι i)) (u.one (ι i)) (x i), hu.l_one, h0]
  exact add_sub_cancel _ _

end Coeff

end ExoticS4.Strict
