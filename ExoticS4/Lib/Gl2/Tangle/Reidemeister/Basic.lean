/-
The local tangle diagrams of the Reidemeister moves I and II, as complexes of webs.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Crossing

/-!
# Local diagrams for the Reidemeister moves

The ends of a crossing in the shaded model alternate around its boundary: `in false`,
`out false`, `in true`, `out true`. Its two smoothings are

* `FoamCat.twoArcs`: `in c ⟶ out c`;
* `FoamCat.swapArcs`: `in c ⟶ out (!c)`.

**Curl.** Gluing `out true` to `in true` (`FoamCat.curlEmb`) closes a crossing to a curl.
`twoArcs` becomes a strand and a circle, `swapArcs` a strand. The oriented smoothing of a curl is
the one with the circle, so `swapArcs` is the other smoothing.

**Bigon.** Two crossings `K`, `L` bound a bigon when `K.out false` is glued to `L.in false` and
`L.out false` to `K.in true` (`FoamCat.bigon`). The remaining ends are `K.in false`,
`K.out true` (the new cut `false`) and `L.in true`, `L.out true` (the new cut `true`). The four
resolutions are: `(twoArcs, twoArcs)` and `(swapArcs, swapArcs)` give `twoArcs`;
`(swapArcs, twoArcs)` gives `twoArcs` and a circle; `(twoArcs, swapArcs)` gives `swapArcs`,
the diagram after the move.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open Equiv CategoryTheory

namespace Cx

variable {A : Type*} [Category A] [Preadditive A]

/-- The complex with the single member `X` in degree `n`. -/
def single (X : A) (n : ℤ) : Cx A where
  X := ⟨Unit, fun _ => X⟩
  deg _ := n
  d := 0
  d_deg := IsHomog.zero
  d_comp_d := Limits.comp_zero

end Cx

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

namespace FoamCat

/-- The web of two arcs, the arc `!c` running from the incoming end `c` to the outgoing end
`!c`: the other smoothing of the crossing of `twoArcs`. -/
def swapArcs : FoamCat P k Bool := ⟨Bool, ⟨swap false true, Function.Embedding.refl Bool⟩, 0⟩

/-- Keep the cut `false` and glue the ends of the cut `true`. -/
def curlEmb : Unit ↪ Bool := ⟨fun _ => false, fun _ _ _ => rfl⟩

/-- The strand of a curl: `swapArcs` with the ends of the cut `true` glued. -/
def curlStrand : FoamCat P k Unit := (reindex curlEmb).obj swapArcs

/-- The positive curl: the positive crossing whose oriented smoothing is `twoArcs`, closed. -/
def posCurl : Cx (FoamCat P k Unit) :=
  (Cx.map (reindex curlEmb)).obj ((swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true)

/-- The negative curl: the negative crossing whose oriented smoothing is `twoArcs`, closed. -/
def negCurl : Cx (FoamCat P k Unit) :=
  (Cx.map (reindex curlEmb)).obj ((twoArcs (P := P) (k := k)).negCrossing Bool.false_ne_true)

/-- The permutation of the incoming ends for a bigon: the new incoming end `inl false` is the
old `inr false`, the new `inr false` is the old `inl true`, the new `inl true` is the old
`inl false`. -/
def bigonPerm : Perm (Bool ⊕ Bool) :=
  swap (Sum.inl false) (Sum.inr false) * swap (Sum.inr false) (Sum.inl true)

/-- The cuts that remain after gluing a bigon. -/
def bigonEmb : Bool ↪ Bool ⊕ Bool :=
  ⟨fun b => bif b then Sum.inr true else Sum.inl true, by
    rintro (_ | _) (_ | _) h <;> simp_all⟩

/-- The diagram of two crossings bounding a bigon. -/
def bigon (K L : Cx (FoamCat P k Bool)) : Cx (FoamCat P k Bool) := compose bigonPerm bigonEmb K L

end FoamCat

end ExoticS4.Gl2.Tangle
