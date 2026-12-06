/-
The inclusion of a single face bank at the identity joining band
(F l.254–266, 578–586).
-/
module

public import ExoticS4.Lib.Strict.RelativeCategory

/-!
# Placing an arrow supported on one bank

Fixing the positive tangle and keeping the joining band stationary places
arrows of the negative bank in the relative dg category.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}
  (R : A.RightFamily) (L : A.LeftFamily) {p : A.Conf}

/-- Read a negative-bank arrow as a coefficient at the identity band. -/
def RightFamily.atUnit (x y : (R.Cat p).Obj) :
    GComplex.Hom ((R.Cat p).Hom x y) ((R.homModule x y).obj (A.idObj p)) :=
  (R.Cat p).castHom (R.act_id x).symm rfl

/-- Insert the one moving coefficient and the stationary spectator identity
at length zero (F l.254–266, 578–586). -/
def negativeBankMap (b : (L.Cat p).Obj) (x y : (R.Cat p).Obj) :
    GComplex.Hom ((R.Cat p).Hom x y)
      (relTensorHom R L ⟨p, x, b⟩ ⟨p, y, b⟩) :=
  (relTensorInsert R L ⟨p, x, b⟩ ⟨p, y, b⟩ (A.idObj p)).comp
    (((R.atUnit x y).tensorMap ((L.Cat p).castHom rfl (L.id_act b).symm)).comp
      (inrIdHom (R.Cat p) (L.Cat p) x y b))

/-- The relative insertion uses the bank arrow and only the spectator identity. -/
theorem negativeBankMap_apply (b : (L.Cat p).Obj) {x y : (R.Cat p).Obj}
    (f : ((R.Cat p).Hom x y).V) :
    (negativeBankMap R L b x y).f f =
      (relTensorInsert R L ⟨p, x, b⟩ ⟨p, y, b⟩ (A.idObj p)).f
        ((R.atUnit x y).f f ⊗ₜ[k] L.coefficientUnit b) :=
  congrArg (relTensorInsert R L ⟨p, x, b⟩ ⟨p, y, b⟩ (A.idObj p)).f
    (TensorProduct.map_tmul _ _ _ _)

end ExoticS4.Strict.DGBicat
