module

public import ExoticS4.Lib.Strict.BarPushforward
public import ExoticS4.Spikes.RelativeBar

/-!
# Sector bars on two objects

The two objects have an arrow in each direction in each sector. Both sector bar
maps preserve the given object and act on the coefficients and each arrow by
the corresponding projection, as in X 8080–8085 and 8153–8154.
-/

@[expose] public section
noncomputable section

namespace ExoticS4.Spikes.U15

open DGCat TensorProduct

variable {k : Type} [Field k]

/-- The linear category of the two-object pair groupoid with coefficients in `A`,
concentrated in bidegree `(0, 0)` (X 8080–8085, 8153–8154). -/
def twoObjects (A : Type) [Ring A] [Algebra k A] : DGCat k where
  Obj := Bool
  Hom _ _ := (DGCat.ofAlgebra (k := k) A).Hom () ()
  comp _ _ _ := (DGCat.ofAlgebra (k := k) A).comp () () ()
  id _ := (DGCat.ofAlgebra (k := k) A).id ()
  id_deg _ := (DGCat.ofAlgebra (k := k) A).id_deg ()
  id_closed _ := (DGCat.ofAlgebra (k := k) A).id_closed ()
  id_comp _ _ := (DGCat.ofAlgebra (k := k) A).id_comp () ()
  comp_id _ _ := (DGCat.ofAlgebra (k := k) A).comp_id () ()
  assoc _ _ _ _ := (DGCat.ofAlgebra (k := k) A).assoc () () () ()

/-- A linear map between coefficient modules concentrated at `(0,0)` (X 8080–8085). -/
def degreeZeroMap {A B : Type} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (f : A →ₗ[k] B) :
    GComplex.Hom (GComplex.ofModule (k := k) A) (GComplex.ofModule B) where
  f := f
  comm := LinearMap.ext fun _ => map_zero f
  deg_le h q x hx := by
    change f x ∈ (GComplex.ofModule (k := k) B).deg h q
    by_cases hh : h = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := hh
      exact GComplex.mem_ofModule_deg_zero B (f x)
    · rw [GComplex.eq_zero_of_mem_ofModule_deg A hh hx, map_zero]
      exact zero_mem _

/-- Projection of the ordinary Hom coefficient onto the chosen sector (X 8080–8085). -/
def coefficientMap (χ : Bool) : (k × k) →ₗ[k] k :=
  if χ then LinearMap.fst k k k else LinearMap.snd k k k

/-- Projection onto either of the sectors, with the same two objects
(X 8081–8085). -/
def project (χ : Bool) : DGFunctor (twoObjects (k := k) (k × k)) (twoObjects k) where
  obj := id
  map _ _ := degreeZeroMap (coefficientMap χ)
  map_id _ := by cases χ <;> rfl
  map_comp _ _ _ f g := by cases χ <;> rfl

/-- Actual bar pushforward with representables at two independently chosen
objects (X 8153–8154). -/
def sectorMap (χ : Bool) (r l : Bool) :
    GComplex.Hom (barTensor ((twoObjects (k := k) (k × k)).coyoneda r)
      ((twoObjects (k × k)).yoneda l))
      (barTensor ((twoObjects (k := k) k).coyoneda r) ((twoObjects k).yoneda l)) :=
  let F := project (k := k) χ
  F.pushBarTensor (F.coyonedaMap r) (F.yonedaMap l)

set_option backward.isDefEq.respectTransparency false in
/-- Pushforward evaluates both module maps on a length-zero simplex (X 8153–8154). -/
theorem pushBarTensor_pair {C D : DGCat k} (F : DGFunctor C D)
    {M : C.RightModule} {N : D.RightModule} (φM : M.Hom (F.restrictRight N))
    {L : C.LeftModule} {K : D.LeftModule} (φL : L.Hom (F.restrictLeft K))
    (c : C.Obj) (m : (M.obj c).V) (x : (L.obj c).V) :
    (F.pushBarTensor φM φL).f ((barPair M L c).f (m ⊗ₜ x)) =
      (barPair N K (F.obj c)).f ((φM.app c).f m ⊗ₜ (φL.app c).f x) :=
  (F.pushBarTensor_incl φM φL 0 (layerGen M L.obj c m x)).trans
    (congrArg (barLayerIncl N K 0) (F.pushBarLayer_gen φM φL 0 c m x))

/-- Both maps on the length-zero pairing, at either object (X 8153–8154). -/
theorem sectorMap_empty (χ : Bool) (r l c : Bool) (m x : k × k) :
    (sectorMap (k := k) χ r l).f
        ((barPair ((twoObjects (k × k)).coyoneda r) ((twoObjects (k × k)).yoneda l) c).f (m ⊗ₜ x)) =
      (barPair ((twoObjects k).coyoneda r) ((twoObjects k).yoneda l) c).f
        (coefficientMap (k := k) χ m ⊗ₜ coefficientMap (k := k) χ x) :=
  let F := project (k := k) χ
  pushBarTensor_pair F (F.coyonedaMap r) (F.yonedaMap l) c m x

set_option backward.isDefEq.respectTransparency false in
/-- A mixed empty word at either object is the boundary of a word with the
positive identity inserted between the two colors (X 252–258, 8153–8154). -/
theorem mixed_empty_boundary (r l c : Bool) :
    let R := twoObjects (k := k) (k × k)
    let M := R.coyoneda r
    let L := R.yoneda l
    (barTensor M L).d (-RelativeBar.word M L c c (1, 0) (1, 0) (0, 1)) =
      RelativeBar.empty M L c (1, 0) (0, 1) := by
  let R := twoObjects (k := k) (k × k)
  let M := R.coyoneda r
  let L := R.yoneda l
  let e : k × k := (1, 0)
  let f : k × k := (0, 1)
  change (barTensor M L).d (-RelativeBar.word M L c c e e f) = RelativeBar.empty M L c e f
  have hdM : (M.obj c).d e = 0 := rfl
  have hdL : (L.obj c).d f = 0 := rfl
  have hdR : (R.Hom c c).d e = 0 := rfl
  have hsM : (M.obj c).sgn e = e := rfl
  have hsR : (R.Hom c c).sgn e = e := rfl
  have hleft : L.actL c c e f = 0 := by
    change e * f = 0
    simp [e, f]
  have hright : M.actR c c e e = e := by
    change e * e = e
    simp [e]
  rw [map_neg, RelativeBar.d_word, hdM, hdL, hdR, hsM, hsR, hleft, hright]
  simp [RelativeBar.word, RelativeBar.empty]

/-- In the acyclic part of the negative sector, the unit component can be a
nonzero boundary. Here the primitive is the suspended identity (X 8143–8145). -/
theorem negative_boundary :
    let A := GComplex.ofModule (k := k) k
    let B := GComplex.cone (GComplex.Hom.id A)
    B.d ((1 : k), 0) = (0, (1 : k)) ∧ (0, (1 : k)) ≠ (0 : B.V) := by
  constructor
  · exact (GComplex.cone_d_apply (GComplex.Hom.id (GComplex.ofModule (k := k) k))
      (1 : k) 0).trans (Prod.ext (neg_zero (G := k)) (add_zero (1 : k)))
  · exact fun h => (show (1 : k) ≠ 0 from one_ne_zero) (congrArg (fun p : k × k => p.2) h)

set_option backward.isDefEq.respectTransparency false in
/-- The primitive in the length-zero target of an actual bar pairing with a
boundary, including the parity on the closed right coefficient (X 8143–8154). -/
theorem boundary_pair {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
    (c : C.Obj) (m : (M.obj c).V) (hm : (M.obj c).d m = 0) (y : (L.obj c).V) :
    (barTensor M L).d ((barPair M L c).f ((M.obj c).sgn m ⊗ₜ y)) =
      (barPair M L c).f (m ⊗ₜ (L.obj c).d y) := by
  rw [← (barPair M L c).comm_apply, GComplex.tensor_d_tmul, GComplex.d_sgn, hm,
    map_zero, neg_zero, zero_tmul, zero_add, GComplex.sgn_sgn]

end ExoticS4.Spikes.U15
