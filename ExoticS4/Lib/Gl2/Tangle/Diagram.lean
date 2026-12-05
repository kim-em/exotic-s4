/-
Planar expressions for tangle complexes (paper F, l.1190–1200 and l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Basic

/-!
# Diagram expressions and their complexes

`Diagram` is the expression language of the existing shaded web model. Its leaves are flat
webs (including cups, caps and closed circles) and signed crossings. Its operations are disjoint
union, permutation of incoming ends, and closure of selected cuts. In particular a binary planar
composition is expressible, and evaluation uses the signed tensor differential of F l.1283.

This is a syntax of *presented* diagrams, not a quotient by planar isotopy. As for `Web`, a
permutation presentation alone does not certify planarity or encode the orientation of a blue
tangle. A crossing leaf specifies its smoothing explicitly. Geometric realization, cyclic boundary
orders and isotopy relations remain separate obligations; arbitrary gluings are allowed here.
No Reidemeister invariance is used to define `Diagram.complex`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open Equiv CategoryTheory

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*}

/-- A formal diagram in the shaded web presentation. `positive` takes the other smoothing;
`negative` takes the oriented smoothing. Shift `n` is F's `q⁻ⁿ` (F l.1200, 1281–1282). -/
inductive Diagram (P : Pigments R) (k : Type*) : Type → Type _
  | flat {C : Type} (X : FoamCat P k C) : Diagram P k C
  | positive {C : Type} (X : FoamCat P k C) (a b : X.E) (h : a ≠ b) : Diagram P k C
  | negative {C : Type} (X : FoamCat P k C) (a b : X.E) (h : a ≠ b) : Diagram P k C
  | tensor {C D : Type} : Diagram P k C → Diagram P k D → Diagram P k (C ⊕ D)
  | reglue {C : Type} (θ : Perm C) : Diagram P k C → Diagram P k C
  | close {C D : Type} (f : D ↪ C) : Diagram P k C → Diagram P k D

namespace Diagram

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The complex of a diagram, defined recursively, with the Koszul tensor differential.
This construction contains no choice of a Reidemeister equivalence or movie map. -/
def complex {C : Type} : Diagram P k C → Cx (FoamCat P k C)
  | .flat X => Cx.single X 0
  | .positive X _ _ h => X.posCrossing h
  | .negative X _ _ h => X.negCrossing h
  | .tensor D E => FoamCat.tensor.tensor D.complex E.complex
  | .reglue θ D => (Cx.map (FoamCat.reglue θ)).obj D.complex
  | .close f D => (Cx.map (FoamCat.reindex f)).obj D.complex

/-- Binary planar substitution as in `FoamCat.compose` (F l.1195–1196). -/
def compose {C C₁ C₂ : Type} (θ : Perm (C₁ ⊕ C₂)) (f : C ↪ C₁ ⊕ C₂)
    (D : Diagram P k C₁) (E : Diagram P k C₂) : Diagram P k C :=
  .close f (.reglue θ (.tensor D E))

/-- Evaluation is exactly the existing signed planar composition. -/
theorem complex_compose {C C₁ C₂ : Type} (θ : Perm (C₁ ⊕ C₂)) (f : C ↪ C₁ ⊕ C₂)
    (D : Diagram P k C₁) (E : Diagram P k C₂) :
    (compose θ f D E).complex = FoamCat.compose θ f D.complex E.complex := rfl

/-- The number of crossing leaves. -/
def crossings {C : Type} : Diagram P k C → ℕ
  | .flat _ => 0
  | .positive _ _ _ _ => 1
  | .negative _ _ _ _ => 1
  | .tensor D E => D.crossings + E.crossings
  | .reglue _ D => D.crossings
  | .close _ D => D.crossings

end Diagram

/-- A one-hole context. This makes insertion of a local map into any presented exterior an
explicit recursion, rather than an assumed locality property (F l.1274–1275). -/
inductive DiagramContext (P : Pigments R) (k : Type*) (C : Type) : Type → Type _
  | hole : DiagramContext P k C C
  | left {D E : Type} : DiagramContext P k C D → Diagram P k E →
      DiagramContext P k C (D ⊕ E)
  | right {D E : Type} : Diagram P k D → DiagramContext P k C E →
      DiagramContext P k C (D ⊕ E)
  | reglue {D : Type} (θ : Perm D) : DiagramContext P k C D → DiagramContext P k C D
  | close {D E : Type} (f : E ↪ D) : DiagramContext P k C D → DiagramContext P k C E

namespace DiagramContext

variable {C D : Type}

/-- Insert a diagram in the hole. -/
def plug {D : Type} : DiagramContext P k C D → Diagram P k C → Diagram P k D
  | .hole, X => X
  | .left H E, X => .tensor (H.plug X) E
  | .right E H, X => .tensor E (H.plug X)
  | .reglue θ H, X => .reglue θ (H.plug X)
  | .close f H, X => .close f (H.plug X)

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Extend a local chain map to the entire diagram. -/
def map {D : Type} (H : DiagramContext P k C D) {X Y : Diagram P k C}
    (φ : X.complex ⟶ Y.complex) : (H.plug X).complex ⟶ (H.plug Y).complex :=
  match H with
  | .hole => φ
  | .left H E => FoamCat.tensor.tensorMap (H.map φ) (𝟙 E.complex)
  | .right E H => FoamCat.tensor.tensorMap (𝟙 E.complex) (H.map φ)
  | .reglue θ H => (Cx.map (FoamCat.reglue θ)).map (H.map φ)
  | .close f H => (Cx.map (FoamCat.reindex f)).map (H.map φ)

/-- A sign-normalized local homotopy remains a homotopy in every presented exterior.
This is the extension step in Bar-Natan's local method, Section 8.3, used in Astra 3.E. -/
theorem map_homotopic {D : Type} (H : DiagramContext P k C D) {X Y : Diagram P k C}
    {φ ψ : X.complex ⟶ Y.complex} (h : Cx.Homotopic φ ψ) :
    Cx.Homotopic (H.map φ) (H.map ψ) :=
  match H with
  | .hole => h
  | .left H E => FoamCat.tensor.tensorMap_homotopic_left (H.map_homotopic h) (𝟙 E.complex)
  | .right E H => FoamCat.tensor.tensorMap_homotopic_right (𝟙 E.complex) (H.map_homotopic h)
  | .reglue θ H => (H.map_homotopic h).map (FoamCat.reglue θ)
  | .close f H => (H.map_homotopic h).map (FoamCat.reindex f)

end DiagramContext

end ExoticS4.Gl2.Tangle
