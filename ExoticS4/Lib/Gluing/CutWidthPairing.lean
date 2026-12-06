module

public import ExoticS4.Lib.Gluing.CutBaseChange
public import ExoticS4.Lib.Gluing.MarkedExcisionReading
public import ExoticS4.Lib.Homological.DGCat.WidthPairing
public import ExoticS4.Lib.Homological.DGCat.InducedCone

/-!
# Two signed cut readings after coefficient extension

For the Hom coefficients of a signed collared cut, form the positive and
negative readings at independently placed endpoints. Derived change of
coefficients retains their comparison after inserting the width diagonal
cofiber (X l.2224–2228, 2238–2242, F l.561–576, 3554–3559).
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.CutBaseChange

open Strict

variable {k : Type} [Field k] {C D R A : DGCat k}
    (compare : DGFunctor C D) (coeff : DGFunctor R C) (a : C.Obj) (σ : DGFunctor R A)

/-- The outgoing Hom coefficient on the chosen cut endpoint, extended
with its left action over the new coefficients (X l.2240–2242). -/
def extendLeft :
    (σ.induceLeft (coeff.restrictLeft (C.yoneda a))).Hom
      (σ.induceLeft (coeff.restrictLeft (compare.restrictLeft (D.yoneda (compare.obj a))))) :=
  (Bimodule.ofFunctor σ).mapTensorLeft (coeff.restrictLeftMap (compare.yonedaMap a))

/-- The positive and negative ends may use separate coefficient placements.
At the outgoing end quasi-full faithfulness suffices after any coefficient
extension, including localization (F l.3554–3559, X l.2240–2242). -/
theorem extendLeft_quasiIso (ff : compare.IsQuasiFullyFaithful) (d : A.Obj) :
    ((extendLeft compare coeff a σ).app d).QuasiIso :=
  barMap_quasiIso ((Bimodule.ofFunctor σ).right d) (coeff.restrictLeftMap (compare.yonedaMap a))
    (fun r => ff a (coeff.obj r))

end ExoticS4.DGCat.CutBaseChange

namespace ExoticS4.Strict.Bimodule

open DGCat GComplex

variable {k : Type} [Field k] {A B : DGCat k} (W : Bimodule A B)
    {M N : B.RightModule} {X Y : A.LeftModule} (m : M.Hom N) (l : X.Hom Y)

/-- Replace both cap coefficients on the same intervening bimodule. The
bar map acts separately on each end (X l.2224–2228, 2240–2242). -/
def mapCaps : GComplex.Hom (barTensor M (W.tensorLeft X)) (barTensor N (W.tensorLeft Y)) :=
  (barMap N (W.mapTensorLeft l)).comp (barMapRight m (W.tensorLeft X))

/-- A pair of objectwise quasi-isomorphisms on the two caps preserves their
sewing with any width bimodule over a field (X l.2224–2228, 2240–2242). -/
theorem mapCaps_quasiIso (hm : ∀ b, (m.app b).QuasiIso) (hl : ∀ a, (l.app a).QuasiIso) :
    (W.mapCaps m l).QuasiIso :=
  let u := barMapRight m (W.tensorLeft X)
  let v := barMap N (W.mapTensorLeft l)
  have hu := barMapRight_quasiIso m (W.tensorLeft X) hm
  have hv := barMap_quasiIso N (W.mapTensorLeft l) fun b => barMap_quasiIso (W.right b) l hl
  show Function.Bijective (v.comp u).mapH from
    (show (v.comp u).mapH = v.mapH.comp u.mapH from
      LinearMap.ext fun x => GComplex.Hom.mapH_comp v u x) ▸ hv.comp hu

end ExoticS4.Strict.Bimodule

namespace ExoticS4.MarkedBanks

open DGCat Strict

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation} {T : ThomModel}
    {cutP cutN : Cut X} {seamP : cutP.Seam} {seamN : cutN.Seam}
    {collarP : seamP.ProductCollar} {collarN : seamN.ProductCollar}
    {P : MarkedBanks k T collarP} {N : MarkedBanks k T collarN}
    {FP : FaceTheory k o cutP T} {FN : FaceTheory k o cutN T}
    (pos : P.Reading FP) (neg : N.Reading FN)
    {Rpos Rneg A Old : DGCat k}

/-- With signed placements and finite cut reductions on the two faces, the
derived Hom-cap readings compute the same pairing with the width diagonal
cofiber as their glued-face Hom coefficients (X l.2224–2228, 2238–2242).
Both coefficient maps land in the category of the new width stage. -/
theorem Reading.widthCofiber_caps
    (redP : ∀ x y, pos.Reduction x y) (redN : ∀ x y, neg.Reduction x y)
    (cP : DGFunctor Rpos (P.bands.relTensor P.negative P.positive))
    (cN : DGFunctor Rneg (N.bands.relTensor N.negative N.positive))
    (b : (P.bands.relTensor P.negative P.positive).Obj)
    (a : (N.bands.relTensor N.negative N.positive).Obj)
    (σP : DGFunctor Rpos A) (σN : DGFunctor Rneg A) (J : DGFunctor Old A) :
    ((J.widthCofiber (Bimodule.diagonal A)).mapCaps
      (CutBaseChange.extend pos.functor cP b σP)
      (CutBaseChange.extendLeft neg.functor cN a σN)).QuasiIso :=
  (J.widthCofiber (Bimodule.diagonal A)).mapCaps_quasiIso _ _
    (CutBaseChange.extend_quasiIso pos.functor cP b σP (pos.excision redP).compare_ff)
    (CutBaseChange.extendLeft_quasiIso neg.functor cN a σN (neg.excision redN).compare_ff)

end ExoticS4.MarkedBanks
