module

public import ExoticS4.Lib.Homological.DGCat.BankReading
public import ExoticS4.Lib.Gluing.MarkedExcision

/-!
# Marked excision from signed readings on bar strings

F 561–576 gives a comparison with a representable on the glued face. The
construction below takes the values of placed strings in that face. The
composition test has two single-word arguments. The quasi-isomorphism test
uses finite cancellation on the strings and on independent face generators.
-/

@[expose] public noncomputable section

namespace ExoticS4.MarkedBanks

open DGCat Strict TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {S : cut.Seam}
  {C : S.ProductCollar} (B : MarkedBanks k T C) (F : FaceTheory k o cut T)

local notation "A" => B.bands.relTensor B.negative B.positive
local notation "M(" x "," y ")" => B.negative.homModule (x).2.1 (y).2.1
local notation "L(" x "," y ")" => B.positive.homModule (x).2.2 (y).2.2

/-- Local chain data on the two banks of the collar (F 561–574). The target
and its composition are those of the supplied face theory. -/
structure Reading where
  /-- The link object assigned to a pair of cut tangles (F 254–259). -/
  obj : (A).Obj → F.C.Obj
  atEnds : ∀ t p x y, C.Reading t (B.profile p) x y →
    obj ⟨p, B.negObj p x, B.posObj p y⟩ = F.obj t
  /-- Placement of the two bank coefficients and their intervening band arrows (F 561–574). -/
  place : ∀ x y : (A).Obj, BankEvaluation M(x,y) L(x,y) (F.C.Hom (obj x) (obj y))
  differential : ∀ x y, (place x y).Compatible
  unit : ∀ x, (place x x).total ((A).id x) = F.C.id (obj x)
  stack : ∀ (x y z : (A).Obj) (u : BankWord M(x,y) L(x,y)) (v : BankWord M(y,z) L(y,z)),
    (place x z).total ((A).compL x y z v.chain u.chain) =
      F.C.compL _ _ _ ((place y z).total v.chain) ((place x y).total u.chain)

variable {B F}

/-- Extend the geometric stacking test bilinearly over all signed relative
chains, prior to taking fractions (F 561–574). -/
def Reading.functor (r : B.Reading F) : DGFunctor A F.C where
  obj := r.obj
  map x y := (r.place x y).chainMap (r.differential x y)
  map_id := r.unit
  map_comp x y z u v :=
    let f := ((A).compL x y z).compr₂ (r.place x z).total
    let g := (F.C.compL (r.obj x) (r.obj y) (r.obj z)).compl₁₂
      (r.place y z).total (r.place x y).total
    have ext : f = g := BankWord.ext_linear fun w =>
      BankWord.ext_linear (f := f w.chain) (g := g w.chain) fun t => r.stack x y z t w
    LinearMap.congr_fun (LinearMap.congr_fun ext v) u

/-- Local cancellation data in the cone of one placed Hom comparison.
The target arrows span the independently specified face Hom. Iteration
counts may depend on the whole string or the target generator (F 567–576). -/
structure Reading.Reduction (r : B.Reading F) (x y : (A).Obj) where
  /-- One step of the cut homotopy on the cone. -/
  step : (GComplex.cone (r.functor.map x y)).V →ₗ[k] (GComplex.cone (r.functor.map x y)).V
  /-- Generators supplied by the target presentation. -/
  generators : Set (F.C.Hom (r.obj x) (r.obj y)).V
  span : Submodule.span k generators = ⊤
  source : ∀ w : BankWord M(x,y) L(x,y), ∃ n : ℕ,
    ((GComplex.cone (r.functor.map x y)).cutRemainder step ^ n) (w.chain, 0) = 0
  target : ∀ v ∈ generators, ∃ n : ℕ,
    ((GComplex.cone (r.functor.map x y)).cutRemainder step ^ n) (0, v) = 0

/-- The local read and finite cancellation tests construct the comparison
and prove its quasi-full faithfulness (F 561–576). -/
def Reading.excision (r : B.Reading F) (reduce : ∀ x y, r.Reduction x y) : MarkedExcision F C where
  toMarkedBanks := B
  compare := r.functor
  compare_obj := r.atEnds
  compare_ff x y := (r.place x y).quasiIso_of_reductions (r.differential x y)
    (reduce x y).step (reduce x y).generators (reduce x y).span
    (reduce x y).source (reduce x y).target

/-- At the actual collared band, inserting the two independently chosen
coefficients into the constructed excision evaluates the geometric
length-zero placement at that very band (F 561–565, 603–605). -/
theorem Reading.excision_insert (r : B.Reading F) (reduce : ∀ x y, r.Reduction x y)
    {x y : (A).Obj} (band : C.BandTangle (B.profile x.1) (B.profile y.1))
    (m : ((M(x,y)).obj (B.bandObj _ _ band)).V) (l : ((L(x,y)).obj (B.bandObj _ _ band)).V) :
    ((r.excision reduce).insert (x := x) (y := y) band).f (m ⊗ₜ[k] l) =
      r.place x y 0 (B.bandObj _ _ band) m l :=
  (r.place x y).total_pair _ m l

end ExoticS4.MarkedBanks
