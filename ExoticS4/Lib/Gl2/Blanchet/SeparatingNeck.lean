module

public import ExoticS4.Lib.Gl2.Blanchet.WebFacetRelations
public import ExoticS4.Lib.Gl2.Blanchet.FiberCounting

/-!
# Separating neck cutting with arbitrary boundary attachments

The two cut facets are indexed by `none` and `some v`. Joining their
interiors adds their genera and dots and retains every old boundary
circle. The formulas below check BHPW (2.7), l.496–498, in the independent
Frobenius states used by (2.23), l.730–747. These are abstract cut surfaces;
no embedded compressing disk or ambient isotopy is asserted.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra
open scoped QuadraticAlgebra

namespace SeparatingNeck

variable {B C : Type} [Fintype B] [Fintype C]

/-- Attach the distinguished cut facet to facet `v`, retaining every
original boundary attachment (BHPW (2.7), l.496–498). -/
abbrev join (v : C) : Option C → C := fun c => c.elim v id

open Classical in
/-- Add the decorations on the two joined facets; all other
components retain their original decorations (BHPW l.496–498, 730–747). -/
def joinNat (v : C) (n : Option C → ℕ) (c : C) : ℕ :=
  if c = v then n none + n (some c) else n (some c)

/-- The disconnected cut surface, including both new capping disks
and all original boundary circles (BHPW (2.7), l.496–498). -/
def cutSurface (g : Option C → ℕ) (b : B → Option C) : FacetSurface B where
  Component := Option C
  genus := g
  boundary := b

/-- The surface before a separating neck is cut. Joining the two
interiors adds genera and preserves the external boundary circles
(BHPW (2.7), l.496–498, l.775–779). -/
def joinedSurface (v : C) (g : Option C → ℕ) (b : B → Option C) : FacetSurface B where
  Component := C
  genus := joinNat v g
  boundary := join v ∘ b

open Classical in
/-- The boundary factors over the joined facet are the product of the
factors over its two original facets (BHPW l.496–498, 730–747). -/
@[to_additive
/-- Boundary counts add over the two joined facets (BHPW l.496–498, 730–747). -/]
theorem prod_join_fiber {M : Type*} [CommMonoid M]
    (v c : C) (f : Option C → M) :
    (∏ u : {u // join v u = c}, f u.val) =
      (if c = v then f none else 1) * f (some c) := by
  rw [← Finset.prod_subtype (Finset.univ.filter (fun u => join v u = c)) (by simp)]
  rw [Finset.prod_filter]
  simp [Fintype.prod_option, eq_comm]

omit [Fintype C] in
open Classical in
/-- Add one dot at the indicated cut facet (BHPW (2.7), l.496–498). -/
def addDot (d : Option C → ℕ) (u w : Option C) : ℕ :=
  d w + if w = u then 1 else 0

variable (R : Type*) [CommRing R]

/-- Separating blue neck cutting in the rank-two Frobenius algebra,
with arbitrary decorations on both sides and the equivariant `h` term
(BHPW (2.7), l.496–498, proof of Theorem 2.13, l.775–779). -/
theorem blueTrace_neck (a b : Blue R) :
    blueTrace R (a * b) =
      blueTrace R (a * RankTwo.x R) * blueTrace R b +
      blueTrace R a * blueTrace R (b * RankTwo.x R) -
      (MvPolynomial.X 0 : Coeff R) * blueTrace R a * blueTrace R b := by
  simp [blueTrace, RankTwo.sphereTrace_apply, QuadraticAlgebra.im_mul]
  ring

omit [Fintype C] in
open Classical in
/-- Decorations multiply when the interiors of two distinct facets
are joined. This retains every individual external boundary factor
(BHPW (2.7), l.496–498, (2.23), l.730–747). -/
theorem joined_decoration [Finite C] (v c : C) (g d : Option C → ℕ)
    (b : B → Option C) (i : B → Fin 2) :
    blueHandle R ^ joinNat v g c * RankTwo.x R ^ joinNat v d c *
        (∏ t : {t // join v (b t) = c}, blueDual R (i t.val)) =
      (if c = v then
        blueHandle R ^ g none * RankTwo.x R ^ d none *
          ∏ t : {t // b t = none}, blueDual R (i t.val)
       else 1) *
        (blueHandle R ^ g (some c) * RankTwo.x R ^ d (some c) *
          ∏ t : {t // b t = some c}, blueDual R (i t.val)) := by
  let : Fintype C := Fintype.ofFinite C
  rw [← FiberCounting.prod_comp b (join v) (fun t => blueDual R (i t)) c,
    prod_join_fiber v c (fun u => ∏ t : {t // b t = u}, blueDual R (i t.val))]
  by_cases h : c = v <;> simp only [joinNat, h, ite_true, ite_false, pow_add]
  all_goals ring

open Classical in
/-- The blue state of the joined surface retains all unaffected
facet traces (BHPW (2.7), l.496–498, (2.23), l.730–747). -/
theorem blueState_joinedSurface (v : C) (g d : Option C → ℕ)
    (b : B → Option C) (i : B → Fin 2) :
    (joinedSurface v g b).blueState R (joinNat v d) i =
      ∏ c : C, blueTrace R
        ((if c = v then
          blueHandle R ^ g none * RankTwo.x R ^ d none *
            ∏ t : {t // b t = none}, blueDual R (i t.val)
         else 1) *
          (blueHandle R ^ g (some c) * RankTwo.x R ^ d (some c) *
            ∏ t : {t // b t = some c}, blueDual R (i t.val))) := by
  simp only [FacetSurface.blueState, joinedSurface, blueStateCoefficient,
    Function.comp_apply, joined_decoration]

open Classical in
/-- Isolate the two facets at the neck in an arbitrary family of blue
facet traces (BHPW l.496–498, 730–747). -/
theorem blueTrace_join (v : C) (a : Option C → Blue R) :
    (∏ c : C, blueTrace R ((if c = v then a none else 1) * a (some c))) =
      (∏ u : Option C, blueTrace R
        (Function.update a none (a none * RankTwo.x R) u)) +
      (∏ u : Option C, blueTrace R
        (Function.update a (some v) (a (some v) * RankTwo.x R) u)) -
      (MvPolynomial.X 0 : Coeff R) * ∏ u : Option C, blueTrace R (a u) := by
  simp only [Fintype.prod_option]
  simp_rw [Fintype.prod_eq_mul_prod_subtype_ne (α := C) _ v]
  simp only [Function.update_apply, ↓reduceIte, ite_mul, one_mul, reduceCtorEq,
    Option.some.injEq]
  simp only [show ∀ x : {c : C // c ≠ v}, ¬(x.val = v) from fun x => x.property,
    ite_false]
  rw [blueTrace_neck]
  ring

open Classical in
/-- The full decoration at each cut facet includes genus, dots and
all boundary factors (BHPW (2.23), l.730–747). -/
def decoration (g d : Option C → ℕ) (b : B → Option C)
    (i : B → Fin 2) (u : Option C) : Blue R :=
  blueHandle R ^ g u * RankTwo.x R ^ d u *
    ∏ t : {t // b t = u}, blueDual R (i t.val)

omit [Fintype C] in
open Classical in
/-- Adding one dot multiplies exactly the chosen facet decoration
by `x` (BHPW (2.7)–(2.8), l.496–502, (2.23), l.730–747). -/
theorem decoration_dot (g d : Option C → ℕ) (b : B → Option C)
    (i : B → Fin 2) (u : Option C) :
    decoration R g (addDot d u) b i =
      Function.update (decoration R g d b i) u
        (decoration R g d b i u * RankTwo.x R) := by
  ext w
  by_cases h : w = u
  · subst w
    simp [decoration, addDot, pow_succ]
    ring
  · simp [decoration, addDot, Function.update, h]

open Classical in
/-- Separating blue neck cutting, including both possible dot placements
and the equivariant correction, for arbitrary genera, dots and boundary
attachments (BHPW (2.7), l.496–498, l.775–779). -/
theorem blueState_neck (v : C) (g d : Option C → ℕ)
    (b : B → Option C) (i : B → Fin 2) :
    (joinedSurface v g b).blueState R (joinNat v d) i =
      (cutSurface g b).blueState R (addDot d none) i +
      (cutSurface g b).blueState R
        (addDot d (some v)) i -
      (MvPolynomial.X 0 : Coeff R) * (cutSurface g b).blueState R d i := by
  rw [blueState_joinedSurface]
  have h := blueTrace_join R v (decoration R g d b i)
  rw [← decoration_dot R g d b i none, ← decoration_dot R g d b i (some v)] at h
  convert h using 1 <;> dsimp only [FacetSurface.blueState, cutSurface,
    blueStateCoefficient, decoration]
  congr!

open Classical in
/-- Every boundary circle remains attached after joining the two
interiors (BHPW (2.7), l.496–498, (2.23), l.730–747). -/
theorem boundaryCount_joined (v c : C) (g : Option C → ℕ) (b : B → Option C) :
    (joinedSurface v g b).boundaryCount c =
      (if c = v then Nat.card {t // b t = none} else 0) +
        Nat.card {t // b t = some c} := by
  exact (FiberCounting.sum_card_comp b (join v) c).symm.trans
    (sum_join_fiber v c (fun u => Nat.card {t // b t = u}))

open Classical in
/-- Joining the two interiors subtracts two from the sum of the cut
Euler characteristics. This checks the separating genus rule against
all original boundary circles (BHPW l.458–487, 496–498, 525–530). -/
theorem joined_eulerChar (v : C) (g : Option C → ℕ) (b : B → Option C) :
    (joinedSurface v g b).toNilPreFoam.eulerChar v =
      (cutSurface g b).toNilPreFoam.eulerChar none +
        (cutSurface g b).toNilPreFoam.eulerChar (some v) - 2 := by
  rw [FacetSurface.toNilPreFoam_eulerChar, FacetSurface.toNilPreFoam_eulerChar,
    FacetSurface.toNilPreFoam_eulerChar, boundaryCount_joined]
  simp only [joinedSurface, cutSurface, joinNat, FacetSurface.boundaryCount,
    ↓reduceIte, Nat.cast_add]
  ring

/-- Joining two red facet interiors gives the negative product of
their connected coefficients (BHPW (2.7), l.496–498, §2.5, l.710–714). -/
theorem redCoefficient_neck (g h b c : ℕ) :
    redStateCoefficient R (g + h) (b + c) =
      -(redStateCoefficient R g b * redStateCoefficient R h c) := by
  simp [redStateCoefficient, pow_add]
  ring

open Classical in
/-- The joined red facet has the negative product coefficient; every
other red component retains its coefficient (BHPW l.496–498, 730–747). -/
theorem redCoefficient_joined (v c : C) (g : Option C → ℕ) (b : B → Option C) :
    redStateCoefficient R (joinNat v g c) ((joinedSurface v g b).boundaryCount c) =
      (if c = v then -redStateCoefficient R (g none) (Nat.card {t // b t = none}) else 1) *
        redStateCoefficient R (g (some c)) (Nat.card {t // b t = some c}) := by
  rw [boundaryCount_joined]
  by_cases h : c = v <;> simp [joinNat, h, redCoefficient_neck]

open Classical in
/-- Separating red neck cutting with arbitrary genera and all original
boundary circles (BHPW (2.7), l.496–498, (2.23), l.730–747). -/
theorem redState_neck (v : C) (g : Option C → ℕ) (b : B → Option C) :
    (joinedSurface v g b).redState R = -(cutSurface g b).redState R := by
  change (∏ c : C, redStateCoefficient R (joinNat v g c)
    ((joinedSurface v g b).boundaryCount c)) =
      -(∏ u : Option C, redStateCoefficient R (g u) (Nat.card {t // b t = u}))
  simp only [redCoefficient_joined, Finset.prod_mul_distrib, Fintype.prod_option]
  simp

end SeparatingNeck

end ExoticS4.Gl2.Blanchet
