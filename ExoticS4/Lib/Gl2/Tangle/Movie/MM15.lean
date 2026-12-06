/- The local MM15 homotopy foams (Bar-Natan l.1940–1945; F l.1346–1354). -/
module

public import ExoticS4.Spikes.T2BarTwo
public import ExoticS4.Lib.Gl2.Tangle.Local
public import ExoticS4.Lib.Gl2.Tangle.Morse
public import ExoticS4.Lib.Gl2.Tangle.Subdivision

/-!
# The two nonzero blocks of the T2 MM15 homotopy

The first block is the interval-turnback cylinder. The other is the existing
signed saddle primitive, followed by an undotted birth. These are foams in
the original lattice, in the degree conventions of the T2 slide. The
coordinate calculation in `T2.mm15` checks their homotopy equation on the
one-wire matrices. The identification of the entire placed movie cubes
with those matrices remains an independent step.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM15
open CategoryTheory Web
open ExoticS4.Spikes
variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- The first homotopy block is the identity on the common turnback. Its
source is in cube degree zero and its target is in degree minus one. -/
theorem first_block (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    let X : FoamCat P k (Fin 3) := ⟨Fin 3, T2.turnback, 0⟩
    (𝟙 X : X ⟶ X).val σ σ =
      T2.saddleH P (σ 1) (σ 2) (if negativeFirst then 1 else -1) 0 1 := by
  simp only [FoamCat.id_val, proj_apply_self,
    chi_pos (show (T2.turnback : Web (Fin 3) (Fin 3)).Adm σ from
      fun c hc => (hc ⟨c, rfl⟩).elim)]
  rfl

/-- The other homotopy block joins the two outgoing arcs and creates the
undotted circle. The intermediate shift is +2, followed by a cup of degree −1. -/
def lastBlock (negativeFirst : Bool) :
    T2.lastResolution P k ⟶ ((T2.lastResolution P k).surgery 1 2).withCircle (-1) :=
  T2.primitiveFoam P k negativeFirst ≫ ((T2.lastResolution P k).surgery 1 2).birth

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- The second block lands in the turnback with a new circle and stored shift +1. -/
theorem lastBlock_target :
    ((T2.lastResolution P k).surgery 1 2).withCircle (-1) =
      (⟨Option (Fin 3), T2.turnback.addCircle, 1⟩ : FoamCat P k (Fin 3)) :=
  congrArg (fun X : FoamCat P k (Fin 3) => X.withCircle (-1)) (T2.primitiveFoam_target P k)

/-- The whole colouring matrix of the second block is the T2 coefficient
times the actual undotted circle birth. This works for both crossing orders. -/
theorem lastBlock_val (negativeFirst : Bool) (σ : Fin 3 → Bool)
    (τ : Option (Fin 3) → Bool) :
    (lastBlock (P := P) (k := k) negativeFirst).val σ τ =
      T2.saddleH P (σ 1) (σ 2) (if negativeFirst then 1 else -1) 1 3 *
        (T2.turnback.birthMat P σ τ) := by
  simp only [lastBlock, FoamCat.comp_val, T2.primitiveFoam_val,
    FoamCat.birth]
  exact (Matrix.diagonal_mul _ _ σ τ).trans
    (congrArg (fun W : Web (Fin 3) (Fin 3) =>
      T2.saddleH P (σ 1) (σ 2) (if negativeFirst then 1 else -1) 1 3 *
        W.birthMat P σ τ)
      (Web.surgery_surgery T2.turnback 1 2))

/-- The undotted-cup coordinate of the last block is the existing signed saddle. -/
theorem lastBlock_cup (negativeFirst : Bool) :
    let X := ((T2.lastResolution P k).surgery 1 2).shiftBy (-1)
    lastBlock (P := P) (k := k) negativeFirst ≫ X.circleDotCap =
      T2.primitiveFoam P k negativeFirst := by
  let X := ((T2.lastResolution P k).surgery 1 2).shiftBy (-1)
  exact (Category.assoc (T2.primitiveFoam P k negativeFirst) X.circleCup X.circleDotCap).trans
    ((congrArg (fun f => T2.primitiveFoam P k negativeFirst ≫ f)
      (FoamCat.circleCup_dotCap X)).trans (Category.comp_id _))

/-- The dotted-cup coordinate of the last block vanishes. -/
theorem lastBlock_dotCup (negativeFirst : Bool) :
    let X := ((T2.lastResolution P k).surgery 1 2).shiftBy (-1)
    lastBlock (P := P) (k := k) negativeFirst ≫ X.circleCap = 0 := by
  let X := ((T2.lastResolution P k).surgery 1 2).shiftBy (-1)
  exact (Category.assoc (T2.primitiveFoam P k negativeFirst) X.circleCup X.circleCap).trans
    ((congrArg (fun f => T2.primitiveFoam P k negativeFirst ≫ f)
      (FoamCat.circleCup_cap X)).trans Limits.comp_zero)

end ExoticS4.Gl2.Tangle.MovieMove.MM15
