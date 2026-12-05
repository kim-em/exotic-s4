/-
The crossing complexes in the grading and framing conventions of paper F, l.1272-1283.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Planar
public import ExoticS4.Lib.Gl2.Tangle.CxTensor

/-!
# Crossing complexes

`Cx.twoTerm f n` is the complex with `X` in degree `n`, `Y` in degree `n + 1` and differential
`f : X ⟶ Y`.

For a web `X` and two arcs `a ≠ a'`, the saddle is a morphism `X ⟶ X.surgery a a'` of `FoamCat`,
where the surgered web has shift one more. Recall that shift `n` in `FoamCat` is `q⁻ⁿ` in the
convention of F l.1200. The conventions of F l.1272-1283 are:

* for a positive crossing "the oriented smoothing is the term at `h = 0` and the other term is
  at `h = -1`" (F l.1281), and "a positive framing curl shifts by `q⁻¹` in the uncentered
  convention, with no shift in `h`" (F l.1282). These two sentences determine the shifts: the
  positive crossing is the other smoothing with shift `-1` in degree `-1`, mapping by the saddle
  to the oriented smoothing with shift `0` in degree `0` (`FoamCat.posCrossing`, where `X` is the
  other smoothing). In F's notation it is `q (other) ⟶ (oriented)`. Indeed, closing it to a curl
  on a strand `S` gives `S ⊗ (circle)` at `h = 0`, which is `S` with shift `1` (undotted birth,
  degree `-1`) plus `S` with shift `-1` (dotted birth, degree `1`). The saddle from shift `-1`
  is an isomorphism onto the second summand, leaving `S` with shift `1`, that is `q⁻¹ S`.
* the negative crossing is the dual complex: the oriented smoothing with shift `0` in degree
  `0`, mapping to the other smoothing with shift `1` in degree `1` (`FoamCat.negCrossing`, where
  `X` is the oriented smoothing). In F's notation it is `(oriented) ⟶ q⁻¹ (other)`.

The curl computation above is not yet a theorem (Reidemeister I is not formalized).

Which smoothing of a crossing is oriented depends on the orientation of the tangle, which is not
part of a web: the orientation of a web is that of its shading. Both complexes are therefore
defined for an arbitrary web and pair of arcs.

The saddle carries no sign. In the model of Ehrig-Tubbenhauer-Wedrich (arXiv:1703.06691) the
signs of gl₂ foams are absorbed by the orientation of the label-2 edges; here the same
role is played by the shading, which makes the saddle `next ↦ swap a a' * next` canonical.
That the resulting cobordism maps are functorial is not proved here.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open Equiv CategoryTheory

namespace Cx

variable {A : Type*} [Category A] [Preadditive A]

/-- The members of a two-term complex. -/
def twoTermX (X Y : A) : Mat_ A := ⟨Bool, fun b => bif b then Y else X⟩

/-- The differential of a two-term complex. -/
def twoTermD {X Y : A} (f : X ⟶ Y) : twoTermX X Y ⟶ twoTermX X Y :=
  fun i j => match i, j with
    | false, true => f
    | _, _ => 0

/-- The complex `X ⟶ Y` in degrees `n`, `n + 1`. -/
def twoTerm {X Y : A} (f : X ⟶ Y) (n : ℤ) : Cx A where
  X := twoTermX X Y
  deg b := bif b then n + 1 else n
  d := twoTermD f
  d_deg := by
    rintro (_ | _) (_ | _) h
    · exact (h rfl).elim
    · rfl
    · exact (h rfl).elim
    · exact (h rfl).elim
  d_comp_d := by
    refine Mat_.hom_ext _ _ fun (i : Bool) (j : Bool) => ?_
    change ∑ l : Bool, twoTermD f i l ≫ twoTermD f l j = 0
    refine Finset.sum_eq_zero fun (l : Bool) _ => ?_
    cases i <;> cases l <;> cases j <;>
      first | exact Limits.zero_comp | exact Limits.comp_zero

end Cx

variable {C : Type} {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

namespace FoamCat

/-- Change the quantum shift. -/
def shiftBy (X : FoamCat P k C) (n : ℤ) : FoamCat P k C := ⟨X.E, X.web, X.shift + n⟩

/-- The surgered web, with one more quantum shift. -/
def surgery (X : FoamCat P k C) (a a' : X.E) : FoamCat P k C :=
  ⟨X.E, X.web.surgery a a', X.shift + 1⟩

/-- The saddle, a morphism of degree zero to the shifted surgered web. -/
def saddle (X : FoamCat P k C) {a a' : X.E} (h : a ≠ a') : X ⟶ X.surgery a a' :=
  homMk (X.web.saddleMat P a a') ((IsFoam.saddle X.web a a' h).of_eq (by
    change (1 : ℤ) = X.shift + 1 - X.shift
    ring))

/-- The complex of a positive crossing (F l.1281-1282): `X` with shift lowered by one in degree
`-1`, mapping by the saddle to `X.surgery` in degree `0`, where `X` is the smoothing that is not
oriented. -/
def posCrossing (X : FoamCat P k C) {a a' : X.E} (h : a ≠ a') : Cx (FoamCat P k C) :=
  Cx.twoTerm ((X.shiftBy (-1)).saddle (a := a) (a' := a') h) (-1)

/-- The complex of a negative crossing: `X` in degree `0`, mapping by the saddle to `X.surgery`
(with shift one more) in degree `1`, where `X` is the oriented smoothing. -/
def negCrossing (X : FoamCat P k C) {a a' : X.E} (h : a ≠ a') : Cx (FoamCat P k C) :=
  Cx.twoTerm (X.saddle (a := a) (a' := a') h) 0

/-- The web of two arcs, the arc `c` running from the incoming end `c` to the outgoing end
`c`. Its surgery at `false`, `true` is the other smoothing of a crossing. -/
def twoArcs : FoamCat P k Bool := ⟨Bool, ⟨1, Function.Embedding.refl Bool⟩, 0⟩

/-- The positive crossing whose oriented smoothing exchanges the ends. -/
def posCrossing₀ : Cx (FoamCat P k Bool) :=
  (twoArcs (P := P) (k := k)).posCrossing Bool.false_ne_true

/-- The negative crossing whose oriented smoothing is `twoArcs`. -/
def negCrossing₀ : Cx (FoamCat P k Bool) :=
  (twoArcs (P := P) (k := k)).negCrossing Bool.false_ne_true

/-! ### Planar composition of complexes -/

variable {C' C₁ C₂ : Type}

/-- Planar composition of two complexes of webs: take the disjoint union (with the Koszul sign
of F l.1283), permute the incoming ends by `θ`, and glue the ends outside the range of `f`.
Every planar arc diagram with two inputs is of this form. -/
def compose (θ : Perm (C₁ ⊕ C₂)) (f : C' ↪ C₁ ⊕ C₂) (K : Cx (FoamCat P k C₁))
    (L : Cx (FoamCat P k C₂)) : Cx (FoamCat P k C') :=
  (Cx.map (reindex f)).obj ((Cx.map (reglue θ)).obj
    ((tensor (P := P) (k := k) (C₁ := C₁) (C₂ := C₂)).tensor K L))

/-- Planar composition preserves homotopy equivalences in each input. This is the locality of
Reidemeister invariance. -/
def composeHEquiv (θ : Perm (C₁ ⊕ C₂)) (f : C' ↪ C₁ ⊕ C₂) {K K' : Cx (FoamCat P k C₁)}
    {L L' : Cx (FoamCat P k C₂)} (e : Cx.HEquiv K K') (e' : Cx.HEquiv L L') :
    Cx.HEquiv (compose θ f K L) (compose θ f K' L') :=
  ((tensor.tensorHEquiv e e').map (reglue θ)).map (reindex f)

end FoamCat

end ExoticS4.Gl2.Tangle
