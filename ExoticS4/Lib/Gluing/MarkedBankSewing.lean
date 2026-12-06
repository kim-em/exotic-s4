module

public import ExoticS4.Lib.Gluing.MarkedExcision
public import ExoticS4.Lib.Gluing.OmittedDiskSigns
public import ExoticS4.Lib.Strict.RelativeBankSewing

/-!
# Marked product-band sewing

At a fixed lifted seam the arrows on both banks are inserted at the product
band of the relative bar. The marked excision comparison then takes this
joint map to the face (F l.254–266, 2712–2717, 2770–2772).
-/

@[expose] public noncomputable section

namespace ExoticS4.MarkedExcision

open DGCat Strict Cut.Seam
open scoped TensorProduct

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {S : cut.Seam}
  {F : FaceTheory k o cut T} {C : S.ProductCollar} (E : MarkedExcision F C)

/-- The joint dg sewing functor at a fixed lifted seam profile
(F l.254–266, 2712–2717). -/
def bankSewing (p : E.bands.Conf) :
    DGFunctor ((E.negative.Cat p).tensor (E.positive.Cat p)) F.C :=
  (E.bands.bankSewing E.negative E.positive p).comp E.compare

/-- The object of the two geometric banks reads their marked tangle in the
original face (F l.254–266). -/
theorem bankSewing_obj (t : F.Link) (p : E.bands.Conf)
    (x : S.PieceTangle .neg (E.profile p)) (y : S.PieceTangle .pos (E.profile p))
    (h : C.Reading t (E.profile p) x y) :
    (E.bankSewing p).obj (E.negObj p x, E.posObj p y) = F.obj t :=
  E.compare_obj t p x y h

/-- The joint map reads the actual product band and both bank coefficients
(F l.254–266, 2712–2717). -/
theorem bankSewing_onProduct (p : E.bands.Conf)
    {x y : (E.negative.Cat p).Obj × (E.positive.Cat p).Obj}
    (b : C.BandTangle (E.profile p) (E.profile p)) (h : b.IsProduct)
    (f : ((E.negative.Cat p).Hom x.1 y.1).V) (g : ((E.positive.Cat p).Hom x.2 y.2).V) :
    let e := (E.band_unit p b h).symm
    (E.bankSewing p).onTensor (a := x.1) (b := y.1) (c := x.2) (d := y.2) f g =
      (E.insert (x := ⟨p, x.1, x.2⟩) (y := ⟨p, y.1, y.2⟩) b).f
        ((E.negative.castCoefficient x.1 y.1 e).f
            ((E.negative.bankCoefficient x.1 y.1).f f) ⊗ₜ[k]
          (E.positive.castCoefficient x.2 y.2 e).f
            ((E.positive.bankCoefficient x.2 y.2).f g)) :=
  congrArg (E.compare.map ⟨p, x.1, x.2⟩ ⟨p, y.1, y.2⟩).f
    (E.bands.bankSewing_onTensor E.negative E.positive p (E.band_unit p b h).symm f g)

/-- The actual empty band, including its constant Thom path, at the lifted
vacuum seam profile (F l.943–953, 2712–2717). -/
def vacuumBand : C.BandTangle (E.profile E.vacuumProfile) (E.profile E.vacuumProfile) :=
  E.vacuumProfile_eq.symm ▸ C.emptyBand T

/-- The vacuum band is the product of the empty profile (F l.2712–2717). -/
theorem vacuumBand_isProduct : E.vacuumBand.IsProduct :=
  (fun (p : S.LiftedEndpoints T) (e : LiftedEndpoints.empty S T = p) =>
    show (e ▸ C.emptyBand T : C.BandTangle p p).IsProduct from
      match e with
      | rfl => ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩) _ E.vacuumProfile_eq.symm

/-- Restore the negative bank while holding the positive bank fixed at the
same lifted vacuum collar (F l.2712–2717). -/
def sewNegative (y : (E.positive.Cat E.vacuumProfile).Obj) :
    DGFunctor (E.negative.Cat E.vacuumProfile) F.C :=
  (inrFunctor _ _ y).comp (E.bankSewing E.vacuumProfile)

/-- Restore the positive bank while holding the negative bank fixed at the
same lifted vacuum collar (F l.2712–2717). -/
def sewPositive (x : (E.negative.Cat E.vacuumProfile).Obj) :
    DGFunctor (E.positive.Cat E.vacuumProfile) F.C :=
  (inlFunctor _ _ x).comp (E.bankSewing E.vacuumProfile)

/-- The two sequential readings at one fixed vacuum collar agree after Koszul
reordering (F l.205–206, 2712–2717). Each single-bank map uses the identity on the
fixed bank. The summand is the actual empty band by `bankSewing_onProduct`
and `vacuumBand_isProduct`. -/
theorem sewBankOrders_agree
    {x x' : (E.negative.Cat E.vacuumProfile).Obj}
    {y y' : (E.positive.Cat E.vacuumProfile).Obj}
    {f : ((E.negative.Cat E.vacuumProfile).Hom x x').V}
    {g : ((E.positive.Cat E.vacuumProfile).Hom y y').V}
    {hf qf hg qg : ℤ}
    (hf_mem : f ∈ ((E.negative.Cat E.vacuumProfile).Hom x x').deg hf qf)
    (hg_mem : g ∈ ((E.positive.Cat E.vacuumProfile).Hom y y').deg hg qg) :
    let obj := (E.bankSewing E.vacuumProfile).obj
    (Int.negOnePow (hg * hf) : ℤ) • (F.C.comp (obj (x, y)) (obj (x', y)) (obj (x', y'))).f
        (((E.sewPositive x').map y y').f g ⊗ₜ[k] ((E.sewNegative y).map x x').f f) =
      (F.C.comp (obj (x, y)) (obj (x, y')) (obj (x', y'))).f
        (((E.sewNegative y').map x x').f f ⊗ₜ[k] ((E.sewPositive x).map y y').f g) :=
  fill_orders_agree (E.bankSewing E.vacuumProfile) hf_mem hg_mem

end ExoticS4.MarkedExcision
