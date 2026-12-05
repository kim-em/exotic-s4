/-
Local neck cutting, delooping and cancellation for the foam complexes of F, Section 2.2.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Relations
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Basic

/-!
# Local foam calculus

Neck cutting splits the identity on a web with a bare circle into the two complementary
dotted cup-cap composites (F lines 1211–1212, 1233–1247). All equalities hold over the
equivariant lattice, before specialization.

`Cx.twoTermRetraction` constructs the explicit projection, inclusion, and negative contracting
homotopy for a split two-term complex. This is the elementary cancellation needed for the
Reidemeister I normalization of F lines 1281–1282.

`FoamCat.delooping` realizes a bare circle as the direct sum of the shifts `1` and `-1`,
using the four explicit cup/cap maps. Its inverse equations use neck cutting and the
equivariant sphere relations.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open Equiv CategoryTheory

namespace Web

variable {C E : Type} {R : Type*} [CommRing R] [Fintype E] [DecidableEq E]
  (P : Pigments R) (W : Web C E)

/-- The undotted death-birth composite, evaluated on two colourings. -/
theorem deathMat_mul_birthMat_apply (σ τ : Option E → Bool) :
    (W.deathMat P ⬝ W.birthMat P) σ τ =
      chi (W.Adm (σ ∘ some) ∧ τ ∘ some = σ ∘ some) *
        (((P.r (σ none))⁻¹ : Rˣ) : R) * (((P.r (τ none))⁻¹ : Rˣ) : R) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ some)]
  · by_cases h : W.Adm (σ ∘ some) <;>
      simp [deathMat, birthMat, h, chi_pos, chi_neg, mul_comm, mul_left_comm]
  · intro b _ hb
    simp [deathMat, Ne.symm hb, chi_neg]
  · simp

/-- Neck cutting: the two complementary dotted cap-cup composites sum to the cylinder.
This is the bare-circle splitting used in F lines 1211–1212 and 1233–1247. -/
theorem neck_cutting [Invertible (2 : R)] :
    (W.deathMat P ⬝ W.birthMat P) ⬝ W.addCircle.dotMat P none +
      W.addCircle.dotMat P none ⬝ (W.deathMat P ⬝ W.birthMat P) = W.addCircle.proj := by
  ext σ τ
  simp only [Matrix.add_apply, dotMat, Matrix.mul_diagonal, Matrix.diagonal_mul,
    deathMat_mul_birthMat_apply]
  by_cases hs : τ ∘ some = σ ∘ some
  · by_cases hA : W.Adm (σ ∘ some)
    · simp only [hs, hA, and_self, chi_pos, addCircle_adm, one_mul]
      by_cases hn : σ none = τ none
      · have heq : σ = τ := funext fun | none => hn | some p => congrFun hs.symm p
        subst τ
        rw [proj_apply_self, chi_pos (addCircle_adm.mpr hA)]
        calc
          _ = (2 * P.dot none σ) * ((((P.r (σ none))⁻¹ : Rˣ) : R) ^ 2) := by ring
          _ = 1 := by rw [P.two_mul_dot_apply, ← mul_pow, Units.mul_inv, one_pow]
      · have hz : P.dot none τ + P.dot none σ = 0 :=
          P.dot_add_dot_apply_of_ne (p := false) (q := true)
            (σ := fun b : Bool => bif b then σ none else τ none) (Ne.symm hn)
        rw [proj_apply_ne _ (fun h => hn (congrFun h none))]
        linear_combination (((P.r (σ none))⁻¹ : Rˣ) : R) * (((P.r (τ none))⁻¹ : Rˣ) : R) * hz
    · simp [hA, chi, proj, Matrix.diagonal_apply, addCircle_adm]
  · have hne : σ ≠ τ := fun h => hs (congrArg (· ∘ some) h.symm)
    simp [hs, chi, proj_apply_ne _ hne]

end Web

namespace Cx

section Cancellation

-- The finite-family indices of `twoTerm` and `single` must unfold during matrix matching.
set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Category A] [Preadditive A] {X Y Z : A}

/-- Projection from a two-term complex onto a summand of its last term. -/
def twoTermProjection {f : X ⟶ Y} (p : Y ⟶ Z) (hp : f ≫ p = 0) :
    twoTerm f (-1) ⟶ single Z 0 where
  f := fun b _ => match b with | false => 0 | true => p
  deg := by
    rintro (_ | _) _ h
    · exact (h rfl).elim
    · rfl
  comm := by
    rw [show (single Z 0).d = 0 from rfl, Limits.comp_zero]
    refine Mat_.hom_ext _ _ fun (b : Bool) (_ : Unit) => ?_
    change (∑ l : Bool, twoTermD f b l ≫ (match l with | false => 0 | true => p)) = 0
    rw [Fintype.sum_bool]
    cases b
    · change f ≫ p + (0 : X ⟶ X) ≫ (0 : X ⟶ Z) = 0
      simp only [hp, Limits.zero_comp, add_zero]
    · change (0 : Y ⟶ Y) ≫ p + (0 : Y ⟶ X) ≫ (0 : X ⟶ Z) = 0
      simp only [Limits.zero_comp, add_zero]

/-- Inclusion into the last term of a two-term complex. -/
def twoTermInclusion {f : X ⟶ Y} (i : Z ⟶ Y) : single Z 0 ⟶ twoTerm f (-1) where
  f := fun _ b => match b with | false => 0 | true => i
  deg := by
    rintro _ (_ | _) h
    · exact (h rfl).elim
    · rfl
  comm := by
    rw [show (single Z 0).d = 0 from rfl, Limits.zero_comp]
    refine Mat_.hom_ext _ _ fun (_ : Unit) (b : Bool) => ?_
    change (0 : Z ⟶ (twoTermX X Y).X b) =
      ∑ l : Bool, (show Z ⟶ (twoTermX X Y).X l from match l with
        | false => 0 | true => i) ≫ twoTermD f l b
    rw [Fintype.sum_bool]
    cases b
    · change (0 : Z ⟶ X) = i ≫ (0 : Y ⟶ X) + (0 : Z ⟶ X) ≫ (0 : X ⟶ X)
      simp only [Limits.comp_zero, add_zero]
    · change (0 : Z ⟶ Y) = i ≫ (0 : Y ⟶ Y) + (0 : Z ⟶ X) ≫ f
      simp only [Limits.comp_zero, Limits.zero_comp, add_zero]

/-- Cancel a split first term; the surviving summand is in degree zero. -/
def twoTermRetraction (f : X ⟶ Y) (g : Y ⟶ X) (p : Y ⟶ Z) (i : Z ⟶ Y)
    (hfp : f ≫ p = 0) (hfg : f ≫ g = 𝟙 X)
    (hpi : p ≫ i + g ≫ f = 𝟙 Y) (hip : i ≫ p = 𝟙 Z) :
    HEquiv (twoTerm f (-1)) (single Z 0) where
  hom := twoTermProjection p hfp
  inv := twoTermInclusion i
  hom_inv := by
    refine ⟨⟨fun a b => match a, b with | true, false => -g | _, _ => 0, ?_, ?_⟩⟩
    · rintro (_ | _) (_ | _) h <;> first | exact (h rfl).elim | rfl
    · refine Mat_.hom_ext _ _ fun (a b : Bool) => ?_
      simp only [comp_f, id_f, Mat_.comp_apply, Mat_.add_apply]
      cases a <;> cases b
      all_goals dsimp only [twoTermProjection, twoTermInclusion, twoTerm, twoTermX, single]
      all_goals rw [Fintype.sum_bool, Fintype.sum_bool]
      all_goals dsimp only [twoTermD]
      all_goals simp [Preadditive.comp_neg,
        Preadditive.neg_comp, hfg]
      · change (0 : X ⟶ X) = -𝟙 X + 𝟙 X
        simp
      · change p ≫ i = -(g ≫ f) + 𝟙 Y
        simpa only [sub_eq_add_neg, add_comm] using (eq_sub_iff_add_eq.mpr hpi)
  inv_hom := by
    refine Homotopic.of_eq (hom_ext ?_)
    refine Mat_.hom_ext _ _ fun (a b : Unit) => ?_
    cases a; cases b
    change (∑ j : Bool,
      (show Z ⟶ (twoTermX X Y).X j from match j with | false => 0 | true => i) ≫
      (show (twoTermX X Y).X j ⟶ Z from match j with | false => 0 | true => p)) = _
    rw [Fintype.sum_bool]
    dsimp only
    rw [id_f, Mat_.id_apply_self]
    change i ≫ p + (0 : Z ⟶ X) ≫ (0 : X ⟶ Z) = 𝟙 Z
    simp only [Limits.zero_comp, add_zero, hip]

end Cancellation

end Cx

section Delooping

set_option backward.isDefEq.respectTransparency false

namespace Web
variable {C E : Type} {R : Type*} [CommRing R] [Fintype E] [DecidableEq E]
  (P : Pigments R) (W : Web C E) [Invertible (2 : R)]
/-- Two dots on an arc act by the equivariant parameter. -/
private theorem dotMat_mul_dotMat (p : E) :
    W.dotMat P p ⬝ W.dotMat P p = P.tee (fun _ : E => false) • W.proj := by
  ext σ τ
  by_cases h : σ = τ <;> simp [dotMat, proj, h]
  by_cases hA : W.Adm τ <;> simp [chi, hA]
  exact congrFun (P.dot_mul_dot p) τ
/-- A sphere with two dots vanishes also over the equivariant lattice. -/
theorem birthMat_mul_dotMat_mul_dotMat_mul_deathMat :
    ((W.birthMat P ⬝ W.addCircle.dotMat P none) ⬝ W.addCircle.dotMat P none) ⬝
      W.deathMat P = 0 := by
  rw [Matrix.mul_assoc (W.birthMat P), dotMat_mul_dotMat]
  rw [Matrix.mul_smul, Matrix.smul_mul, (supported_birthMat P W).mul_proj,
    birthMat_mul_deathMat, smul_zero]
end Web
open Web
namespace FoamCat
variable {C : Type} {R : Type*} [CommRing R] {P : Pigments R} {k : Type*}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]
/-- Adjoin a bare circle, without changing the quantum shift. -/
def circleObject (X : FoamCat P k C) : FoamCat P k C :=
  ⟨Option X.E, X.web.addCircle, X.shift⟩
/-- Undotted cup, landing in the bare-circle object. -/
def circleCup (X : FoamCat P k C) : X.shiftBy 1 ⟶ X.circleObject :=
  homMk (X.web.birthMat P) ((IsFoam.birth X.web).of_eq (by
    change (-1 : ℤ) = X.shift - (X.shift + 1)
    omega))
/-- Dotted cup, landing in the bare-circle object. -/
def circleDotCup (X : FoamCat P k C) : X.shiftBy (-1) ⟶ X.circleObject :=
  homMk (X.web.birthMat P ⬝ X.web.addCircle.dotMat P none)
    (((IsFoam.birth X.web).comp (IsFoam.dot X.web.addCircle none)).of_eq (by
      change (-1 + 2 : ℤ) = X.shift - (X.shift + (-1))
      omega))
/-- Undotted cap from the bare-circle object. -/
def circleCap (X : FoamCat P k C) : X.circleObject ⟶ X.shiftBy (-1) :=
  homMk (X.web.deathMat P) ((IsFoam.death X.web).of_eq (by
    change (-1 : ℤ) = X.shift + (-1) - X.shift
    omega))
/-- Dotted cap from the bare-circle object. -/
def circleDotCap (X : FoamCat P k C) : X.circleObject ⟶ X.shiftBy 1 :=
  homMk (X.web.addCircle.dotMat P none ⬝ X.web.deathMat P)
    (((IsFoam.dot X.web.addCircle none).comp (IsFoam.death X.web)).of_eq (by
      change (2 + (-1) : ℤ) = X.shift + 1 - X.shift
      omega))
/-- Complementary undotted cup and dotted cap compose to the identity. -/
theorem circleCup_dotCap (X : FoamCat P k C) :
    X.circleCup ≫ X.circleDotCap = 𝟙 (X.shiftBy 1) :=
  hom_ext ((Matrix.mul_assoc _ _ _).symm.trans
    (Web.birthMat_mul_dotMat_mul_deathMat P X.web))
/-- Complementary dotted cup and undotted cap compose to the identity. -/
theorem circleDotCup_cap (X : FoamCat P k C) :
    X.circleDotCup ≫ X.circleCap = 𝟙 (X.shiftBy (-1)) :=
  hom_ext (Web.birthMat_mul_dotMat_mul_deathMat P X.web)
/-- The undotted off-diagonal component vanishes. -/
theorem circleCup_cap (X : FoamCat P k C) : X.circleCup ≫ X.circleCap = 0 :=
  hom_ext (Web.birthMat_mul_deathMat P X.web)
/-- The twice-dotted off-diagonal component vanishes equivariantly. -/
theorem circleDotCup_dotCap (X : FoamCat P k C) : X.circleDotCup ≫ X.circleDotCap = 0 :=
  hom_ext ((Matrix.mul_assoc _ _ _).symm.trans
    (Web.birthMat_mul_dotMat_mul_dotMat_mul_deathMat P X.web))
/-- The two circle summands account for the whole identity (F lines 1233–1247). -/
theorem circle_resolution (X : FoamCat P k C) :
    X.circleDotCap ≫ X.circleCup + X.circleCap ≫ X.circleDotCup = 𝟙 X.circleObject := by
  apply hom_ext
  change (X.web.addCircle.dotMat P none ⬝ X.web.deathMat P) ⬝ X.web.birthMat P +
    X.web.deathMat P ⬝ (X.web.birthMat P ⬝ X.web.addCircle.dotMat P none) = X.web.addCircle.proj
  rw [Matrix.mul_assoc (X.web.addCircle.dotMat P none),
    ← Matrix.mul_assoc (X.web.deathMat P), add_comm, Web.neck_cutting]
/-- The two shifted summands in the bare-circle decomposition. -/
def circlePair (X : FoamCat P k C) : Mat_ (FoamCat P k C) :=
  ⟨Bool, fun b => bif b then X.shiftBy (-1) else X.shiftBy 1⟩
/-- Delooping in the equivariant foam category (F lines 1211–1212, 1233–1247). -/
def delooping (X : FoamCat P k C) :
    (Mat_.embedding (FoamCat P k C)).obj X.circleObject ≅ X.circlePair where
  hom := fun _ b => match b with | false => X.circleDotCap | true => X.circleCap
  inv := fun b _ => match b with | false => X.circleCup | true => X.circleDotCup
  hom_inv_id := by
    refine Mat_.hom_ext _ _ fun (a b : PUnit) => ?_
    cases a; cases b
    simp [Mat_.comp_apply, circlePair, add_comm]
    change X.circleDotCap ≫ X.circleCup + X.circleCap ≫ X.circleDotCup = 𝟙 X.circleObject
    exact circle_resolution X
  inv_hom_id := by
    refine Mat_.hom_ext _ _ fun (a b : Bool) => ?_
    cases a <;> cases b
    all_goals simp [Mat_.comp_apply, circlePair, circleCup_dotCap,
      circleDotCup_cap, circleCup_cap, circleDotCup_dotCap]
    all_goals rfl
end FoamCat

end Delooping

end ExoticS4.Gl2.Tangle
