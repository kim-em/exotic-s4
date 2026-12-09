module

public import ExoticS4.Spikes.AlternatingR3Coefficient
public import ExoticS4.Lib.Gl2.Tangle.MirrorStates

/-!
# The mirror image of the alternating R3 in ETW (3-6)

ETW lines 1571–1584. Exchanging over- and underpasses in (3-6) reverses the three crossing signs
of the triangle. The resulting map is the dual of the inverse of the composite, so it has the
same coefficient.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Spikes.AlternatingCuts.Boxes

open Gl2.Tangle

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R}

/-- The alternating R3 move with the opposite crossing signs. -/
def mirrorAlternatingEquiv : Cx.HEquiv (endpoint (P := P) (k := k) 0 false).mirror.complex
    (endpoint 4 true).mirror.complex :=
  Diagram.mirrorEquiv alternatingEquiv

/-- The oriented resolution of the mirror image of an endpoint. -/
def mirrorOrientedVertex (e : Fin 5) (after : Bool) :
    (endpoint (P := P) (k := k) e after).mirror.complex.X.ι :=
  (endpoint (P := P) (k := k) e after).mirrorVertex (orientedVertex e after)

/-- The canonical state on the arcs of the mirror image. -/
def mirrorCanonicalState (s : Bool) (e : Fin 5) (after : Bool) :
    (endpoint (P := P) (k := k) e after).mirror.smoothing.E → Bool :=
  canonicalState s e after ∘ (endpoint (P := P) (k := k) e after).mirrorArc.symm

theorem mirror_entry (s : Bool) {e e' : Fin 5} {a a' : Bool}
    (φ : Cx.HEquiv (endpoint (P := P) (k := k) e a).complex (endpoint e' a').complex) :
    Diagram.entry (Diagram.mirrorEquiv φ).hom.f (mirrorOrientedVertex e a)
      (mirrorCanonicalState s e a) (mirrorOrientedVertex e' a') (mirrorCanonicalState s e' a') =
    Diagram.entry φ.inv.f (orientedVertex e' a') (canonicalState s e' a') (orientedVertex e a)
      (canonicalState s e a) :=
  Diagram.mirrorEquiv_entry φ (canonicalState_isState s e a) (orientedVertex e' a')
    (canonicalState s e' a')

/-- The mirror image has coefficient −1 at the states with all ends of one colour. -/
theorem mirrorAlternating_entry (s : Bool) :
    Diagram.entry (D := (endpoint (P := P) (k := k) 0 false).mirror)
      (E := (endpoint 4 true).mirror) mirrorAlternatingEquiv.hom.f (mirrorOrientedVertex 0 false)
      (mirrorCanonicalState s 0 false) (mirrorOrientedVertex 4 true)
      (mirrorCanonicalState s 4 true) = -1 := by
  unfold mirrorAlternatingEquiv
  rw [mirror_entry, alternating_inv_entry]

end ExoticS4.Spikes.AlternatingCuts.Boxes
