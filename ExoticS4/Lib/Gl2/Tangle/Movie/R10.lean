/- R10 sign audit of the shaded curl/saddle components (F l.1272–1302). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.OneCoefficients
public import ExoticS4.Lib.Gl2.Tangle.Movie.MorseDual
public import ExoticS4.Lib.Gl2.Tangle.Movie.Coefficient

/-!
# The decorated MM13 component before an oriented template is chosen

The negative R1 formula is the dotted new cup minus the core-dot cup.
Saddling its new circle into a second arc and removing that subdivision gives
`dot(second) - dot(first)`. The exchanged placement has the opposite sign.
These are actual generated foams, not a guessed scalar or inverse test.
Blue-oriented geometric identification and the full placed movie remain separate.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.MovieMove.R10
open CategoryTheory Web FoamCat
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- A dot with the two shifts used by the decorated R1 component. -/
def dot (X : FoamCat P k C) (a : X.E) : X.shiftBy (-1) ⟶ X.shiftBy 1 :=
  homMk (X.web.dotMat P a) ((IsFoam.dot X.web a).of_eq (by simp [shiftBy]))

/-- The actual shaded negative R1 cup formula at the specified core arc. -/
def insert (X : FoamCat P k C) (a : X.E) : X.shiftBy (-1) ⟶ X.circleObject :=
  X.circleDotCup - dot X a ≫ X.circleCup

/-- The actual saddle joining the new circle to the second arc. -/
def join (X : FoamCat P k C) (b : X.E) :
    X.circleObject ⟶ (X.shiftBy 1).subdivide b :=
  homMk (X.web.addCircle.saddleMat P (some b) none)
    ((IsFoam.saddle X.web.addCircle (some b) none (Option.some_ne_none b)).of_eq
      (by simp [circleObject, shiftBy, FoamCat.subdivide]))

/-- Curl on the first arc, then saddle into the second, in common unsubdivided coordinates. -/
def down (X : FoamCat P k C) (a b : X.E) : X.shiftBy (-1) ⟶ X.shiftBy 1 :=
  insert X a ≫ join X b ≫ (subdivisionIso (X.shiftBy 1) b).inv

/-- The algebraic adjoint uses the actual reversed saddle and decorated cap, in reverse order. -/
def adjoint (X : FoamCat P k C) (a b : X.E) := dualMap (down X a b)

/-- This is exactly the standard negative R1 insertion formula on the one-strand core. -/
theorem insert_core : insert (curlCore (P := P) (k := k)) () = RI.negativeInsertion := by
  simpa only [insert, dot, curlCoreDot] using (RI.negativeInsertion_eq (P := P) (k := k)).symm

/-- Both states are retained in the actual decorated cup coefficient. -/
theorem insert_entry (X : FoamCat P k C) (a : X.E)
    (σ : X.E → Bool) (τ : Option X.E → Bool) :
    (insert X a).val σ τ = chi (X.web.Adm σ ∧ τ ∘ some = σ) *
      (((P.r (τ none))⁻¹ : Rˣ) : R) * (P.dot none τ - P.dot a σ) := by
  by_cases h : τ ∘ some = σ
  all_goals by_cases hA : X.web.Adm σ
  all_goals simp_all [insert, dot, circleDotCup, circleCup, comp_val, sub_eq_add_neg,
    homMk_val, dotMat, Matrix.mul_diagonal, Matrix.diagonal_mul, birthMat,
    addCircle_adm, chi, mul_add, add_mul, mul_comm]

/-- The saddle forces the new pigment to be the pigment of the second arc. -/
theorem insert_join_entry (X : FoamCat P k C) (a b : X.E)
    (σ : X.E → Bool) (τ : Option X.E → Bool) :
    (insert X a ≫ join X b).val σ τ =
      chi (X.web.Adm σ ∧ τ = extend (σ b) σ) * (P.dot b σ - P.dot a σ) := by
  simp only [comp_val, join, homMk_val, saddleMat, Matrix.mul_diagonal, insert_entry]
  rw [Web.addCircle_adm, eq_extend_iff]
  by_cases h : τ ∘ some = σ
  · subst σ
    by_cases hc : τ none = τ (some b)
    all_goals by_cases hA : X.web.Adm (τ ∘ some)
    all_goals simp_all [chi, Pigments.dot, Function.comp_def,
      mul_sub, sub_mul, mul_comm, mul_left_comm, mul_assoc]
    all_goals simp_all [eq_comm, ← mul_assoc]
    linear_combination -(⅟2 * (P.r (τ (some b)) : R) ^ 2) *
      (Units.mul_inv (P.r (τ (some b))))
  · simp [h, chi]

/-- The actual curl/saddle composite is the dot difference followed by its cylinder. -/
theorem insert_join_eq (X : FoamCat P k C) (a b : X.E) :
    insert X a ≫ join X b = (dot X b - dot X a) ≫
      (subdivisionIso (X.shiftBy 1) b).hom := by
  refine hom_ext (Matrix.ext fun σ τ => ?_)
  simp only [insert_join_entry, sub_eq_add_neg, add_val, neg_val,
    comp_val, dot, homMk_val, dotMat, subdivisionIso, shiftBy]
  simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.diagonal_mul,
    Matrix.add_apply, Matrix.neg_apply, insertMat]
  by_cases hA : X.web.Adm σ <;> by_cases ht : τ = extend (σ b) σ <;>
    simp_all [chi, mul_add, mul_comm]

/-- The common-coordinate result, in the integral generated lattice. -/
theorem down_eq (X : FoamCat P k C) (a b : X.E) :
    down X a b = dot X b - dot X a := by
  rw [down, ← Category.assoc, insert_join_eq, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Exchanging the curl placements reverses the raw sign. -/
theorem down_exchange (X : FoamCat P k C) (a b : X.E) :
    down X b a = -down X a b := by
  simp only [down_eq, neg_sub]

/-- A diagonal pigment coefficient on any admissible state. -/
theorem down_entry (X : FoamCat P k C) (a b : X.E) (σ : X.E → Bool)
    (hσ : X.web.Adm σ) :
    (down X a b).val σ σ = P.dot b σ - P.dot a σ := by
  simp [down_eq, dot, sub_eq_add_neg, dotMat, hσ, chi]

/-- Opposite pigments give a unit coefficient, retaining its actual sign. -/
theorem down_opposite (X : FoamCat P k C) (a b : X.E) (σ : X.E → Bool)
    (hσ : X.web.Adm σ) (h : σ a ≠ σ b) :
    (down X a b).val σ σ = (P.r (σ b) : R) ^ 2 := by
  rw [down_entry X a b σ hσ]
  linear_combination P.two_mul_dot_apply b σ - P.dot_add_dot_apply_of_ne h

/-- The diagnostic coefficient cannot vanish over a nontrivial coefficient ring. -/
theorem down_opposite_ne_zero [Nontrivial R] (X : FoamCat P k C) (a b : X.E)
    (σ : X.E → Bool) (hσ : X.web.Adm σ) (h : σ a ≠ σ b) :
    (down X a b).val σ σ ≠ 0 := by
  simpa only [down_opposite X a b σ hσ h, pow_two, Units.val_mul] using
    Units.ne_zero (P.r (σ b) * P.r (σ b))

/-- The actual reverse saddle; the quantum degree stays +1. -/
def unjoin (X : FoamCat P k C) (b : X.E) :
    X.subdivide b ⟶ (X.shiftBy 1).circleObject :=
  homMk ((X.web.subdivide b).saddleMat P (some b) none) (by
    simpa [FoamCat.subdivide, circleObject, shiftBy, Web.subdivide, Web.surgery_surgery]
      using (IsFoam.saddle (P := P) (k := k) (X.web.subdivide b)
        (some b) none (Option.some_ne_none b)))

/-- The undotted negative R1 removal, with the cancelling quantum shifts exposed. -/
def cap (X : FoamCat P k C) : (X.shiftBy 1).circleObject ⟶ X :=
  homMk (X.web.deathMat P)
    ((IsFoam.death X.web).of_eq (by simp [circleObject, shiftBy]))

/-- Upward undotted component: subdivision cylinder, reverse saddle, then the R1 cap. -/
def up (X : FoamCat P k C) (b : X.E) : X ⟶ X :=
  (subdivisionIso X b).hom ≫ unjoin X b ≫ cap X

/-- In the actual upward undotted component both placements give the identity. -/
theorem up_eq (X : FoamCat P k C) (b : X.E) : up X b = 𝟙 X := by
  refine hom_ext ?_
  change X.web.insertMat b ⬝
    ((X.web.subdivide b).saddleMat P (some b) none ⬝ X.web.deathMat P) = X.web.proj
  rw [saddle_death_eq_transpose_insertMat, insertMat_mul_transpose]

/-- The reverse of the exchanged decorated foam still has the same opposite sign. -/
theorem adjoint_entry (X : FoamCat P k C) (a b : X.E) (σ : X.E → Bool) :
    (adjoint X a b).val σ σ = (down X a b).val σ σ := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Every pigment assignment on the two cut arcs is admissible. -/
theorem twoArcs_adm (σ : Bool → Bool) :
    (twoArcs (P := P) (k := k)).web.Adm σ :=
  fun p hp => (hp ⟨p, rfl⟩).elim

/-- A concrete nonzero MM13 downward test: distinct pigments on the two arcs. -/
theorem twoArcs_down :
    (down (twoArcs (P := P) (k := k)) false true).val id id = (P.r true : R) ^ 2 :=
  down_opposite _ _ _ _ (twoArcs_adm id) Bool.false_ne_true

/-- The upward undotted test is +1 at the same distinct-pigment state. -/
theorem twoArcs_up (b : Bool) :
    (up (twoArcs (P := P) (k := k)) b).val id id = 1 := by
  simp only [up_eq, id_val, proj_apply_self, chi_pos (twoArcs_adm id)]

/-- Divide by the known unit: the first downward placement has scalar +1. -/
theorem twoArcs_normalized :
    ((((P.r true)⁻¹ : Rˣ) : R) ^ 2) *
      (down (twoArcs (P := P) (k := k)) false true).val id id = 1 := by
  rw [twoArcs_down, ← mul_pow, Units.inv_mul, one_pow]

/-- The exchanged placement has scalar -1 under that same coefficient test. -/
theorem twoArcs_normalized_exchange :
    ((((P.r true)⁻¹ : Rˣ) : R) ^ 2) *
      (down (twoArcs (P := P) (k := k)) true false).val id id = -1 := by
  simp only [down_exchange (twoArcs (P := P) (k := k)) false true,
    neg_val, Matrix.neg_apply, mul_neg, twoArcs_normalized]

/-- The raw difference is a real obstruction, including over rings with zero divisors. -/
theorem down_ne_exchange [Nontrivial R] (X : FoamCat P k C) (a b : X.E)
    (σ : X.E → Bool) (hσ : X.web.Adm σ) (h : σ a ≠ σ b) :
    down X a b ≠ down X b a := by
  intro he
  have hc : (P.r (σ b) : R) ^ 2 = -(P.r (σ b) : R) ^ 2 := by
    simpa only [down_exchange X a b, neg_val, Matrix.neg_apply,
      down_opposite X a b σ hσ h] using
      congrArg (fun f : X.shiftBy (-1) ⟶ X.shiftBy 1 => f.val σ σ) he
  have hz : (2 : R) * (P.r (σ b) : R) ^ 2 = 0 := by
    linear_combination hc
  exact Invertible.ne_zero (2 : R) (((P.r (σ b)).isUnit.pow 2).mul_left_eq_zero.mp hz)

/-- The computed component kills the actual remaining crossing differential. -/
theorem down_saddle (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) :
    down X a b ≫ (X.shiftBy 1).saddle hab = 0 := by
  refine hom_ext (Matrix.ext fun σ τ => ?_)
  simp only [down_eq, sub_eq_add_neg, add_val, neg_val,
    comp_val, dot, saddle, homMk_val, dotMat, saddleMat, shiftBy,
    Matrix.add_mul, Matrix.neg_mul, Matrix.diagonal_mul_diagonal,
    Matrix.add_apply, Matrix.neg_apply, zero_val]
  by_cases he : σ = τ <;> by_cases hc : σ a = σ b <;>
    simp_all [chi, Pigments.dot]

/-- Include a kernel component into the degree-zero term of a crossing. -/
def firstInclusion {A : Type*} [Category A] [Preadditive A] {X Y Z : A}
    (d : X ⟶ Y) (i : Z ⟶ X) (hi : i ≫ d = 0) :
    Cx.single Z 0 ⟶ Cx.twoTerm d 0 where
  f := fun _ j => match j with | false => i | true => 0
  deg := by rintro _ (_ | _) h <;> first | rfl | exact (h rfl).elim
  comm := by
    refine Mat_.hom_ext _ _ fun (_ : Unit) (j : Bool) => ?_
    dsimp only [Cx.single, Cx.twoTerm, Cx.twoTermX, Mat_.comp_apply]
    rw [Fintype.sum_unique, Fintype.sum_bool]
    cases j
    · change (0 : Z ⟶ Z) ≫ i = (0 : Z ⟶ Y) ≫ (0 : Y ⟶ X) + i ≫ (0 : X ⟶ X)
      simp only [Limits.zero_comp, Limits.comp_zero, zero_add]
    · change (0 : Z ⟶ Z) ≫ (0 : Z ⟶ Y) = (0 : Z ⟶ Y) ≫ (0 : Y ⟶ Y) + i ≫ d
      simp only [Limits.zero_comp, hi, zero_add]

/-- The audited component is a genuine map into the full two-term negative crossing. -/
def downChain (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b) :
    Cx.single (X.shiftBy (-1)) 0 ⟶ (X.shiftBy 1).negCrossing hab :=
  firstInclusion _ (down X a b) (down_saddle X hab)

/-- This degree-zero entry is unchanged by homotopy, because no differential enters it. -/
theorem crossing_entry_homotopic (X : FoamCat P k C) {a b : X.E} (hab : a ≠ b)
    {φ ψ : Cx.single (X.shiftBy (-1)) 0 ⟶ (X.shiftBy 1).negCrossing hab}
    (h : Cx.Homotopic φ ψ) (σ τ : X.E → Bool) :
    (φ.f () false).val σ τ = (ψ.f () false).val σ τ := by
  exact congrArg (fun f => f.val σ τ)
    (Cx.homotopic_entry h () false (fun _ => rfl) (fun j => by cases j <;> rfl))

/-- The nonzero two-arc test applies to the full crossing map, with both terms retained. -/
theorem twoArcs_downChain :
    ((downChain (twoArcs (P := P) (k := k)) Bool.false_ne_true).f () false).val id id =
      (P.r true : R) ^ 2 := twoArcs_down

end ExoticS4.Gl2.Tangle.MovieMove.R10
