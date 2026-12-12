module

public import ExoticS4.Lib.Annular.DerivedAdjunction
public import ExoticS4.Lib.Gluing.CutBaseChange
public import ExoticS4.Lib.Homological.DGCat.DualNumbers

/-!
# Derived residue of the mixed annular Hom

The parameter in X 4406 has degree (δ,q) = (0,−2), hence degree
(h,q) = (2,−2) in the boundary Hom complexes. Its residue is taken by the bar,
with the actual specialized Hom as the codomain of the augmentation.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.CutBaseChange

open CategoryTheory Strict TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {R S : DGCat k}

/-- The augmentation from derived scalar extension to an independently
presented specialized module, induced by its restriction map
(F 3554–3559, X 4430–4435). -/
def residueAug (σ : DGFunctor R S) {M : R.RightModule} {N : S.RightModule}
    (v : M ⟶ σ.restrictRight N) : σ.induceRightFunctor.obj M ⟶ N :=
  σ.induceRightFunctor.map v ≫ σ.induceRightCounitNatTrans.app N

/-- With unit scalar tail the augmentation evaluates to precisely the
specified residue of the original coefficient (X 4430–4435). -/
theorem residueAug_unit_pair (σ : DGFunctor R S) {M : R.RightModule} {N : S.RightModule}
    (v : M ⟶ σ.restrictRight N) (a : R.Obj) (x : (M.obj a).V) :
    let L := σ.restrictLeft (S.yoneda (σ.obj a))
    ((residueAug σ v).app (σ.obj a)).f
      ((barPair M L a).f (x ⊗ₜ[k] S.id (σ.obj a))) = (v.app a).f x := by
  let L := σ.restrictLeft (S.yoneda (σ.obj a))
  let tail : (L.obj a).V := S.id (σ.obj a)
  let evaluate := (σ.induceRightCounitApp N (σ.obj a)).f
  change evaluate ((barMapRight v L).f ((barPair M L a).f (x ⊗ₜ[k] tail))) = _
  exact (congrArg evaluate (barMapRight_pair v L a x tail)).trans
    ((σ.induceRightCounitApp_pair N (σ.obj a) a ((v.app a).f x) (S.id (σ.obj a))).trans
      (N.actR_id (σ.obj a) ((v.app a).f x)))

/-- A scalar-linear square before changing coefficients commutes on the
two derived bar models after augmenting to the independent residue models
(F 3554–3559, X 4430–4435). -/
theorem residueAug_naturality (σ : DGFunctor R S)
    {M M' : R.RightModule} {N N' : S.RightModule} (f : M ⟶ M') (g : N ⟶ N')
    (v : M ⟶ σ.restrictRight N) (v' : M' ⟶ σ.restrictRight N')
    (comm : f ≫ v' = v ≫ σ.restrictRightFunctor.map g) :
    σ.induceRightFunctor.map f ≫ residueAug σ v' = residueAug σ v ≫ g := by
  let I := σ.induceRightFunctor
  let ε := σ.induceRightCounitNatTrans
  have h : I.map (σ.restrictRightFunctor.map g) ≫ ε.app N' = ε.app N ≫ g :=
    ε.naturality g
  change I.map f ≫ I.map v' ≫ ε.app N' = (I.map v ≫ ε.app N) ≫ g
  rw [← Category.assoc, ← Functor.map_comp, comm, Functor.map_comp,
    Category.assoc, h, Category.assoc]

end ExoticS4.DGCat.CutBaseChange

namespace ExoticS4.MarkedExcision

open CategoryTheory DGCat Strict

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation}
  {T : ThomModel} {S : cut.Seam} {F : FaceTheory k o cut T} {C : S.ProductCollar}

local notation "K" => DGCat.ofAlgebra (k := k) k
local notation "Aη" => DGCat.dualNumbers K
local notation "ρ" => DGCat.dualNumbersReduce K

/-- In the mixed Hom the coefficient category has η in the bidegree from
X 4406. The geometric cut induces a quasi-isomorphism after derived
specialization to η = 0, via the canonical comparison of bar models. -/
theorem mixedResidue_quasiIso (E : MarkedExcision F C)
    (coeff : DGFunctor Aη (E.bands.relTensor E.negative E.positive))
    (moving : (E.bands.relTensor E.negative E.positive).Obj) :
    (K).rightModuleQuasiIso (CutBaseChange.extend E.compare coeff moving ρ) :=
  CutBaseChange.extend_quasiIso E.compare coeff moving ρ E.compare_ff

/-- When the independent reductions on the two Homs intertwine the original
cut map, their induced augmentations form the derived residue square.
The marked length-zero maps are computed by residueAug_unit_pair
(X 4406–4408, 4430–4435). -/
theorem mixedResidue_square (E : MarkedExcision F C)
    (coeff : DGFunctor Aη (E.bands.relTensor E.negative E.positive))
    (moving : (E.bands.relTensor E.negative E.positive).Obj)
    {disk face : (K).RightModule} (reduced : disk ⟶ face)
    (diskResidue : coeff.restrictRight ((E.bands.relTensor E.negative E.positive).coyoneda moving) ⟶
      (ρ).restrictRight disk)
    (faceResidue :
      coeff.restrictRight (E.compare.restrictRight (F.C.coyoneda (E.compare.obj moving))) ⟶
        (ρ).restrictRight face)
    (comm : CutBaseChange.homMap E.compare coeff moving ≫ faceResidue =
      diskResidue ≫ (ρ).restrictRightFunctor.map reduced) :
    CutBaseChange.extend E.compare coeff moving ρ ≫ CutBaseChange.residueAug ρ faceResidue =
      CutBaseChange.residueAug ρ diskResidue ≫ reduced :=
  CutBaseChange.residueAug_naturality ρ _ _ _ _ comm

end ExoticS4.MarkedExcision
