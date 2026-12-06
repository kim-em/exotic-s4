module

public import ExoticS4.Lib.ArcGroup.ArcTranslation

/-!
# The scalar ring of the polygon matches

In one color the two framed bars have two signed traces and one invertible framing
coordinate each. The irreducible free-pair chart in bar 45 has three trace coordinates.
We impose the nine squared matches against four independent polygon coordinates. The
two free cable coordinates are eliminated by their matches, so both of their readings
come from the corresponding polygon, at every order (X l.6076–6101, 6124–6163).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open MvPolynomial
open scoped PowerSeries

/-- Coordinates for the signed affine handle charts of Lemma 10.1 (X l.6124–6139). -/
inductive HandleCoordinate
  | a03 | b03 | a12 | b12 | a45 | b45 | ab45 | frame03 | frame12
  deriving DecidableEq

/-- The ordinary ambient coordinates after eliminating the free cable variables. -/
abbrev Coordinate := HandleCoordinate ⊕ Fin 4

/-- The two prescribed meridian traces and longitude coefficients (X l.6102–6104). -/
structure ActiveData (k : Type*) where
  /-- Meridian trace of the fixed holonomy on bar 03. -/
  c03 : k
  /-- Meridian trace of the fixed holonomy on bar 12. -/
  c12 : k
  /-- Squared meridian coefficient of the longitude on bar 03. -/
  h03 : k
  /-- Squared meridian coefficient of the longitude on bar 12. -/
  h12 : k

variable {k : Type*} [CommRing k]

/-- The independent ordinary squared-trace variable of one polygon (X l.6076–6081). -/
def polygon (j : Fin 4) : MvPolynomial Coordinate k := X (.inr j)

/-- Each strip in Table 2 is assigned to its polygon in (2.3)
(X l.597–605, 665–669, 1131–1136). -/
def matchPolygon (i : Fin 11) : Fin 4 := ![0, 1, 0, 2, 3, 1, 2, 0, 3, 0, 2] i

/-- The polygon of each torus slot in the order of `polygonSlotSeams`
(X l.665–670). -/
def slotPolygon (i : Fin 11) : Fin 4 := ![0, 0, 0, 1, 2, 2, 1, 3, 3, 2, 0] i

/-- The coordinate function of a handle trace or framing. -/
def handle (v : HandleCoordinate) : MvPolynomial Coordinate k := X (.inl v)

/-- The longitude commutator trace of a framed handle, X l.1117–1124. -/
def longitudeCommutator (a b : MvPolynomial Coordinate k) (c h : k) :
    MvPolynomial Coordinate k :=
  2 + C h * (a ^ 2 + b ^ 2 + C c ^ 2 - C c * a * b - 4)

/-- The commutator trace in the three free-pair coordinates, X l.1125–1145. -/
def freeCommutator (a b ab : MvPolynomial Coordinate k) :
    MvPolynomial Coordinate k := a ^ 2 + b ^ 2 + ab ^ 2 - a * b * ab - 2

/-- The nine handle readings in Table 2 order, with determinant-one lifts.
Squaring them gives the projective trace functions (X l.1117–1137, 6105–6112). -/
abbrev signedReading (a : ActiveData k) (i : Fin 9) : MvPolynomial Coordinate k :=
  let x := handle .a03
  let y := handle .b03
  let X₁ := handle .a12
  let Y := handle .b12
  let u := handle .a45
  let v := handle .b45
  let z := handle .ab45
  ![x, y, longitudeCommutator x y a.c03 a.h03,
     X₁, Y, longitudeCommutator X₁ Y a.c12 a.h12, u, v, freeCommutator u v z] i

/-- Squared match functions of the nine exposed handle strips (X l.1131–1137). -/
def squaredReading (a : ActiveData k) (i : Fin 9) : MvPolynomial Coordinate k :=
  signedReading a i ^ 2

/-- The nine ordinary squared matching equations of Lemma 10.1. Every coefficient
of these equations is imposed in `presentation` (X l.6147–6159). -/
def equation (a : ActiveData k) (i : Fin 9) : MvPolynomial Coordinate k :=
  squaredReading a i - polygon (matchPolygon (Fin.castLE (by decide : 9 ≤ 11) i))

/-- The ordinary tests include the two framing coordinates. The supplied set records the
joint slot, leg, and exterior tests pulled back to these affine coordinates
(X l.6042–6052, 6086–6087, 6132–6143). -/
def ordinary (tests : Set (MvPolynomial Coordinate k)) : Set (MvPolynomial Coordinate k) :=
  tests ∪ {handle .frame03, handle .frame12}

/-- The localized arc presentation, before or after inverting the four specified first
jets (X l.6042–6052, 6090–6101). -/
def presentation (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (final : Bool) :
    ArcPresentation k Coordinate where
  equations := Set.range (equation a)
  ordinary := ordinary tests
  first := if final then Set.range polygon else ∅

/-- The ordinary and first-jet localized matched scalar rings are defined from the
same equations (X l.6090–6101). -/
abbrev Ring (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (final : Bool) :=
  (presentation a tests final).Ring

/-- The order-`n` polygon reading, whose order-zero case is `t j` in C10
(X l.6095–6098, 6451–6453). -/
def polygonCoeff (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (final : Bool)
    (j : Fin 4) (n : ℕ) : Ring a tests final :=
  (presentation a tests final).read (polygon j) n

/-- A slot reads its polygon's series (X l.6076–6081, 6404–6416). -/
def slotCoeff (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (final : Bool)
    (i : Fin 11) (n : ℕ) : Ring a tests final :=
  polygonCoeff a tests final (slotPolygon i) n

/-- Elimination of the two free cable matches in their order in Table 2. This marks
exactly the leg scalars that can act on the cable in the outer relative bar
(X l.605, 6088–6089, 6138–6139, 6424–6429). -/
def cableCoeff (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (final : Bool)
    (i : Fin 2) (n : ℕ) : Ring a tests final :=
  polygonCoeff a tests final (![0, 2] i) n

/-- At every order the handle and polygon coefficient of a match agree
(X l.6088–6089, 6147–6163). -/
theorem handleCoeff_eq_polygon (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (final : Bool) (i : Fin 9) (n : ℕ) :
    (presentation a tests final).read (squaredReading a i) n =
      polygonCoeff a tests final (matchPolygon (Fin.castLE (by decide : 9 ≤ 11) i)) n := by
  apply sub_eq_zero.mp
  rw [polygonCoeff, ← ArcPresentation.read_sub]
  exact (presentation a tests final).read_eq_zero ⟨equation a i, ⟨i, rfl⟩⟩ n

/-- Final localization inverts the actual order-one coefficient at each polygon
(X l.6049–6052). -/
theorem firstJet_unit (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (j : Fin 4) :
    IsUnit (polygonCoeff a tests true j 1) :=
  (presentation a tests true).first_unit ⟨polygon j, by simp [presentation]⟩

/-- On the nonzero final chart the constant coefficient of each polygon series
is nonconstant: arc translation takes it to the invertible first jet
(X l.6095–6101, 6169–6177). -/
theorem polygonCoeff_zero_ne_scalar (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    [Nontrivial (Ring a tests true)] (j : Fin 4) (c : k) :
    polygonCoeff a tests true j 0 ≠ algebraMap k _ c := by
  intro h
  have hd := congrArg (presentation a tests true).derivative h
  apply (firstJet_unit a tests j).ne_zero
  simpa [polygonCoeff, ArcPresentation.derivative_read] using hd

/-- The joint match-jet map read on the polygon bank, before ordinary joint
localizations (X l.6076–6081). -/
def matchToPolygons (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (final : Bool) :
    MvPolynomial (Fin 11 × ℕ) k →ₐ[k] Ring a tests final :=
  aeval fun (i, n) => polygonCoeff a tests final (matchPolygon i) n

/-- The other match-jet map uses the three actual handle trace formulas and the
ordered pair of free cable readings (X l.6082–6089, 6138–6139). -/
def matchToHandlesAndCable (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (final : Bool) : MvPolynomial (Fin 11 × ℕ) k →ₐ[k] Ring a tests final :=
  aeval fun (i, n) =>
    if hi : i.val < 9 then (presentation a tests final).read (squaredReading a ⟨i.val, hi⟩) n
    else cableCoeff a tests final ⟨i.val - 9, by omega⟩ n

/-- The two joint scalar readings coincide on the constructed ring
(X l.6088–6089, 6426–6432). -/
theorem matchToHandlesAndCable_eq (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (final : Bool) : matchToHandlesAndCable a tests final = matchToPolygons a tests final := by
  ext p : 1
  obtain ⟨i, n⟩ := p
  simp only [matchToHandlesAndCable, matchToPolygons, aeval_X]
  split
  · exact handleCoeff_eq_polygon a tests final _ n
  · have hi : i.val = 9 ∨ i.val = 10 := by omega
    rcases hi with hi | hi
    · have h : i = 9 := Fin.ext hi
      subst i
      rfl
    · have h : i = 10 := Fin.ext hi
      subst i
      rfl

/-- The actual map from the ordinary localization to the final ring
(X l.6042–6052, 6169–6177). -/
def toFinal (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    Ring a tests false →ₐ[k] Ring a tests true :=
  let universal := ArcPresentation.Point.ofHom (presentation a tests true) (AlgHom.id k _)
  ArcPresentation.Point.eval (presentation a tests false)
    { val := universal.val
      satisfies := universal.satisfies
      ordinaryInv := universal.ordinaryInv
      ordinary_inv := universal.ordinary_inv
      firstInv := fun d => False.elim d.property
      first_inv := fun d => False.elim d.property }

/-- Final localization preserves the marked polygon coefficients, including `t`
and the first-jet denominators (X l.6049–6052, 6095–6098). -/
theorem toFinal_polygonCoeff (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (j : Fin 4) (n : ℕ) :
    toFinal a tests (polygonCoeff a tests false j n) = polygonCoeff a tests true j n := by
  rw [toFinal, polygonCoeff, ArcPresentation.Point.eval_read]
  simp only [polygon, aeval_X, ArcPresentation.Point.ofHom, PowerSeries.coeff_mk,
    AlgHom.comp_apply, AlgHom.id_apply, polygonCoeff, ArcPresentation.read,
    ArcPresentation.coeff, ArcPresentation.series]

/-- The first ordered cable bank and its adjacent slot 0–6 have the identical reading,
at arbitrary jet order (X l.605, 665–666, 6404–6416). -/
theorem first_cable_eq_slot (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (final : Bool) (n : ℕ) : cableCoeff a tests final 0 n = slotCoeff a tests final 2 n := rfl

/-- The first cable reading in order zero is the squared coordinate of polygon 0
(X l.605, 665–666, 6095–6098). -/
theorem first_cable_eq_polygon_zero (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (final : Bool) : cableCoeff a tests final 0 0 = polygonCoeff a tests final 0 0 := rfl

end ExoticS4.Handles.MatchedArcs
