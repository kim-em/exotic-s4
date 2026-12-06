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

namespace ExoticS4.Gl2.Arc₀

variable {k R E : Type} [CommRing k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
variable [Fintype E] {P : Pigments R}

set_option backward.isDefEq.respectTransparency.types false in
/-- The reduced matching generators form a source for the weighted end:
all their arrows are closed and have homological degree zero, in every
quantum degree (F l.1191–1200, 1334–1340). -/
theorem dgCat_isLinear (hT : Transcendental k P.teeVal) : (dgCat (O := E) hT).IsLinear where
  d_eq_zero _ _ _ := rfl
  mem_hPart a b x := by
    change Arc P k E at a b
    change x ∈ (homComplex hT a b).hPart 0
    refine (homComplex hT a b).mem_of_deg_le _ (fun h q y hy => ?_) x
    by_cases hh : h = 0
    · subst h
      exact Submodule.mem_iSup_of_mem q hy
    · change y ∈ (if h = 0 then homDeg hT a b q else ⊥) at hy
      rw [ite_eq_right hh] at hy
      have he : y = 0 := (Submodule.mem_bot k).1 hy
      rw [he]
      exact zero_mem _

end ExoticS4.Gl2.Arc₀
