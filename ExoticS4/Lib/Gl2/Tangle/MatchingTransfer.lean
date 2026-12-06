/-
Matching Hom models for the quantum-graded end (F l.1201–1212, 1334–1354).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.HomRetraction
public import ExoticS4.Lib.Strict.QTransfer

/-! # Matching models for the quantum-graded end -/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open DGCat

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
variable {E : Type} {P : Pigments R} {C : DGCat k} {I : Type}
variable {F : I → Cx (FoamCat P k E)}

namespace FoamCat

/-- The equivariant Hom retracts furnish the coefficient data for a slide whose
endpoints have degree-zero models (F l.1347–1354). -/
def qTransferData {U V : DGFunctor C (dgCatOn F)}
    {M N : C.Obj → Cx (FoamCat P k E)}
    (e : ∀ a, Cx.HEquiv (F (U.obj a)) (M a)) (f : ∀ b, Cx.HEquiv (F (V.obj b)) (N b))
    (hM : ∀ a i, (M a).deg i = 0) (hN : ∀ b j, (N b).deg j = 0) :
    Strict.QTransferData U V where
  model a b := homComplex (M a) (N b)
  retract a b := homDeformationRetract (e a) (f b) (hM a) (hN b)
  concentrated a b _ _ hh := hom_deg_eq_bot (hM a) (hN b) hh

end FoamCat

namespace MatchingModel

variable [Fintype E] [DecidableEq E]

/-- After reduction the coefficient models can be taken to be the existing arc Homs,
via the all-quantum matching comparison (F l.1201–1212, 1334–1350, 1383). -/
def qTransferData (hT : Transcendental k P.teeVal)
    {U V : DGFunctor C (FoamCat.Reduced.dgCatOn F)}
    {a b : C.Obj → Arc P k E}
    (e : ∀ x, Cx.HEquiv (F (U.obj x)) (matchingCx P (a x)))
    (f : ∀ y, Cx.HEquiv (F (V.obj y)) (matchingCx P (b y))) :
    Strict.QTransferData U V where
  model x y := Arc₀.homComplex hT (a x) (b y)
  retract x y := homDeformationRetract hT (e x) (f y)
  concentrated x y h q hh := by
    change (if h = 0 then Arc₀.homDeg hT (a x) (b y) q else ⊥) = ⊥
    rw [ite_eq_right hh]

end MatchingModel
end ExoticS4.Gl2.Tangle
