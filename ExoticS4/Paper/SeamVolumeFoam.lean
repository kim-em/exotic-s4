import ExoticS4.Paper.SeamVolumeGeometry
import ExoticS4.Lib.Annular.MeridionalCollarReduction
import ExoticS4.Lib.Annular.LiftedBandCorner

/-!
# Signed coefficient of the framed sheet exchange

X 8106–8120, F 245–250, 354–355. Apply the represented-collar foam
interchange to the path of ordered slot charts on the attached page. This is
a test on an actual singular family with coefficients at the two vertices.
-/

noncomputable section

namespace ExoticS4.SeamVolume

open DGCat GComplex CategoryTheory
open scoped TensorProduct

private abbrev vertex {X : ClosedSmooth4} {cut : Cut X} (v : Circle × Displacement cut) :
    TopCat.of Unit ⟶ TopCat.of (Circle × Displacement cut) :=
  TopCat.ofHom (ContinuousMap.const _ v)

private def pageHomotopy {X : ClosedSmooth4} (cut : Cut X) :
    TopCat.Homotopy (vertex ((1 : Circle), liftReading cut cores))
      (vertex ((-1 : Circle), liftReading cut negCollars)) where
  toFun st := framedPath cut st.1
  continuous_toFun := (framedPath cut).continuous.comp continuous_fst
  map_zero_left _ := (framedPath cut).source
  map_one_left _ := (framedPath cut).target

/-- Place the two degree-zero sheet operations in independently marked disk
slots. Following the framed path of the eleven slot charts gives a singular
chain homotopy with the full routed coefficient at the two vertices. The
coefficient comparison uses the actual contraction of the two time orders.
A common readout of these foam vectors can take values in a coefficient
category such as cochain complexes (X 8108–8113, F 354–355, 427–435). -/
theorem signed_page_exchange {k : Type} [CommRing k] {X : ClosedSmooth4} (cut : Cut X)
    (C E : DGCat k) {a b : C.Obj} {c d : E.Obj} {Z : GComplex k}
    (bend : ChainIso ((C.tensor E).Hom (a, c) (b, d)) Z)
    {f : (C.Hom a b).V} {g : (E.Hom c d).V} {q v : ℤ}
    (hf : f ∈ (C.Hom a b).deg 0 q) (hg : g ∈ (E.Hom c d).deg 0 v)
    {D : Type*} [Category D] [Preadditive D] [Limits.HasCoproducts.{0} D]
    {A B : D} (coefficient : Z.V → (A ⟶ B)) :
    let J := C.tensor E
    let pair := barPair (J.coyoneda (b, d)) (J.yoneda (a, c))
    let read := (Annular.MeridionalCut.readCollar bend).f
    let n := read ((pair (b, c)).f ((C.id b ⊗ₜ g) ⊗ₜ[k] (f ⊗ₜ E.id c)))
    let t := read ((pair (a, d)).f ((f ⊗ₜ E.id d) ⊗ₜ[k] (C.id a ⊗ₜ g)))
    Nonempty (Homotopy
      (Annular.LiftedBandCorner.placed (vertex ((1 : Circle), liftReading cut cores))
        (coefficient n))
      (Annular.LiftedBandCorner.placed (vertex ((-1 : Circle), liftReading cut negCollars))
        (coefficient t))) :=
  (Annular.LiftedBandCorner.placed_homotopy_iff (pageHomotopy cut) () _ _).2
    (congrArg coefficient (by simpa only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      using Annular.MeridionalCut.switchSlots C E bend hf hg))

end ExoticS4.SeamVolume
