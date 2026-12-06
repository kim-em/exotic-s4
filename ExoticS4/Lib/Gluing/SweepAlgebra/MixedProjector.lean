module

public import ExoticS4.Lib.Gl2.Tangle.CircleFactor
public import ExoticS4.Lib.Gl2.Tangle.Planar

/-!
# The two summands of the shaded split–merge digon

In the bare disk of F l.2273–2281, 2314–2335 the doubled red interval
carries a blue circle. The two dotted sphere pairings choose the two
summands of its delooping. Changing dot and Morse phases subject to the
normalized sphere pairing preserves both projectors.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {C D : Type}

/-- The two signed projectors on the actual bare circle agree with the
original projectors for every normalization of the dotted sphere
(F l.2275–2281, 2319–2329). The dot can sit on either half. -/
theorem circle_projectors_of_sphere (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    ((dot * cap) • X.circleDotCap) ≫ (cup • X.circleCup) =
      X.circleDotCap ≫ X.circleCup ∧
    (cap • X.circleCap) ≫ ((cup * dot) • X.circleDotCup) =
      X.circleCap ≫ X.circleDotCup := by
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul,
    ← mul_assoc, sphere, one_smul, and_self]

/-- A cleared foam entry in another disk survives compression to either
shifted summand with its original coefficient. The three normalizations
refer to the same marked digon (F l.2319–2342, 2818–2827). -/
theorem passage_beside_projected_circle {A B : FoamCat P k D} (f : A ⟶ B)
    (X : FoamCat P k C) (cup dot cap : k) (sphere : cup * dot * cap = 1) :
    tensor.map (𝟙 A) (cup • X.circleCup) ≫ tensor.map f (𝟙 X.circleObject) ≫
        tensor.map (𝟙 B) ((dot * cap) • X.circleDotCap) =
      tensor.map f (𝟙 (X.shiftBy 1)) ∧
    tensor.map (𝟙 A) ((cup * dot) • X.circleDotCup) ≫ tensor.map f (𝟙 X.circleObject) ≫
        tensor.map (𝟙 B) (cap • X.circleCap) =
      tensor.map f (𝟙 (X.shiftBy (-1))) := by
  simp only [← Pairing.map_comp, Category.id_comp, Category.comp_id, Linear.smul_comp,
    Linear.comp_smul, smul_smul, circleCup_dotCap, circleDotCup_cap,
    mul_comm (dot * cap) cup, mul_comm cap (cup * dot), ← mul_assoc, sphere, one_smul, and_self]

end ExoticS4.Gl2.Tangle.FoamCat
