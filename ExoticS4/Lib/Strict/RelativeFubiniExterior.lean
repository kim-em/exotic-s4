/-
Exterior composition of arrows under relative Fubini.
Route S K.9; F l.254–266, 549–576 and 661–662.
-/
module

public import ExoticS4.Lib.Strict.RelativeFubini

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.DGBicat

open DGCat

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- Keep the target variable of `Hom(x · a, -)` as a dg category, so its arrows
act by postcomposition (F l.255–261). -/
def RightFamily.exteriorCoefficient (R : A.RightFamily) {p q : A.Conf}
    (x : (R.Cat p).Obj) : Bimodule (A.Cat p q) (R.Cat q) :=
  Bimodule.ofFunctor ((R.act p q).compFunctor (inlFunctor (R.Cat p) (A.Cat p q) x))

/-- Keep the source variable of `Hom(-, a · y)` as a dg category, so its arrows
act by precomposition (F l.255–261). -/
def LeftFamily.exteriorCoefficient (L : A.LeftFamily) {p q : A.Conf}
    (y : (L.Cat q).Obj) : Bimodule (L.Cat p) (A.Cat p q) :=
  (Bimodule.diagonal (L.Cat p)).restrictTarget
    ((L.act p q).compFunctor (inrFunctor (A.Cat p q) (L.Cat q) y))

@[simp] theorem RightFamily.exteriorCoefficient_right (R : A.RightFamily) {p q : A.Conf}
    (x : (R.Cat p).Obj) (x' : (R.Cat q).Obj) :
    (R.exteriorCoefficient x).right x' = R.homModule x x' := rfl

@[simp] theorem LeftFamily.exteriorCoefficient_left (L : A.LeftFamily) {p q : A.Conf}
    (y : (L.Cat q).Obj) (y' : (L.Cat p).Obj) :
    (L.exteriorCoefficient y).left y' = L.homModule y' y := rfl

variable (L : A.LeftFamily) (R : A.RightFamily) {p₁ q₁ p₂ q₂ : A.Conf}
variable (y : (L.Cat q₁).Obj) (x : (R.Cat p₂).Obj)
variable (P : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂))

/-- Relative Fubini with both exterior dg categories retained. The bimodule map laws
are the compatibility with precomposition and postcomposition by exterior arrows
in every bidegree (F l.549–576 and 661–662). -/
def exteriorFubini : Bimodule.Hom
    (((L.exteriorCoefficient y).tensor P).tensor (R.exteriorCoefficient x))
    ((L.exteriorCoefficient y).tensor (P.tensor (R.exteriorCoefficient x))) :=
  Bimodule.associatorHom (L.exteriorCoefficient y) P (R.exteriorCoefficient x)

set_option maxHeartbeats 900000 in
-- Unfolding the nested bar complexes compares their endpoint modules definitionally.
/-- The Fubini component at exterior objects is the relative Hom comparison. -/
theorem exteriorFubini_app (y' : (L.Cat p₁).Obj) (x' : (R.Cat q₂).Obj) :
    (exteriorFubini L R y x P).app y' x' =
      Bimodule.relativeFubini (R.homModule x x') P (L.homModule y' y) := rfl

end ExoticS4.Strict.DGBicat
