module

public import ExoticS4.Lib.Homological.DGCat.BarBalance
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# A labeled cylinder across a cut

The two end faces of one marked cylinder give the two length-zero positions of its
label (F l.692–701). At a product cap a boundary band appends a functor, and bending
is its right adjunction (F l.537–539, 646–651, 702–706). The geometric example
in `blueprint/spikes/R14.md` supplies the cylinder and identifies its mate.
-/

@[expose] public section

namespace ExoticS4.Spikes.BallCut

open DGCat TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

@[inherit_doc DGCat.crossingWord]
noncomputable abbrev crossingWord {a b : C.Obj} (m : (M.obj b).V) (f : (C.Hom a b).V)
    (x : (L.obj a).V) := DGCat.crossingWord M L m f x

@[inherit_doc DGCat.crossingWord_boundary]
alias crossingWord_boundary := DGCat.crossingWord_boundary

open CategoryTheory

/-- After product-kernel contraction, bending the appended cylinder sends the
four-ended representative to the cylinder followed by the cup unit (F l.646–651,
702–706). Apply to the dot on the through strand of the example. -/
theorem mate_appended {P Q : Type*} [Category P] [Category Q] {F : P ⥤ Q} {G : Q ⥤ P}
    (adj : F ⊣ G) {u v : P} (f : u ⟶ v) :
    adj.homEquiv u (F.obj v) (F.map f) = f ≫ adj.unit.app v := by
  simp [Adjunction.homEquiv_apply]

end ExoticS4.Spikes.BallCut
