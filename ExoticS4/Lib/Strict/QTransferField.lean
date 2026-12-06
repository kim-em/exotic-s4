/-
Bigraded Hom comparisons as input to the end transfer (F l.1334–1354).
-/
module

public import ExoticS4.Lib.Homological.FieldFormality
public import ExoticS4.Lib.Strict.QTransfer

/-! # Using a cohomology comparison in the quantum-graded end -/

public noncomputable section

namespace ExoticS4.Strict.QTransferData

open DGCat

variable {k : Type} [Field k] {C D : DGCat k} {U V : DGFunctor C D}

private theorem differential_eq_zero (A : GComplex k)
    (hA : ∀ h q : ℤ, h ≠ 0 → A.deg h q = ⊥) : A.d = 0 := by
  refine A.hom_ext fun h q x hx => ?_
  rw [LinearMap.zero_apply]
  by_cases hh : h = 0
  · subst h
    have hm := A.d_deg 0 q x hx
    rwa [hA (0 + 1) q (by omega), Submodule.mem_bot] at hm
  · have hx' := hx
    rw [hA h q hh, Submodule.mem_bot] at hx'
    rw [hx', map_zero]

/-- A quasi-isomorphism from each coefficient Hom to a model in homological
degree zero supplies the contractions for higher transfer over the base field
(F l.1334–1354). -/
def ofQuasiIso (M : C.Obj → C.Obj → GComplex k)
    (hM : ∀ a b h q, h ≠ 0 → (M a b).deg h q = ⊥)
    (p : ∀ a b, GComplex.Hom (D.Hom (U.obj a) (V.obj b)) (M a b))
    (hp : ∀ a b, (p a b).QuasiIso) : QTransferData U V where
  model := M
  retract a b :=
    GComplex.DeformationRetract.ofQuasiIso (p a b) (hp a b) (differential_eq_zero _ (hM a b))
  concentrated := hM

/-- A comparison oriented from the model to each coefficient Hom also supplies
the contractions for higher transfer (F l.1334–1354). -/
def ofQuasiIsoFromModel (M : C.Obj → C.Obj → GComplex k)
    (hM : ∀ a b h q, h ≠ 0 → (M a b).deg h q = ⊥)
    (i : ∀ a b, GComplex.Hom (M a b) (D.Hom (U.obj a) (V.obj b)))
    (hi : ∀ a b, (i a b).QuasiIso) : QTransferData U V where
  model := M
  retract a b :=
    GComplex.DeformationRetract.ofQuasiIsoFromZero (i a b) (hi a b)
      (differential_eq_zero _ (hM a b))
  concentrated := hM

end ExoticS4.Strict.QTransferData
