/- Decorated MM12 clips (Bar-Natan l.1897–1908; F l.1282). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM12Transport
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.OneCoefficients

/-!
# The dot-difference MM12 formulas

The two choices of surviving circle have opposite raw decorated composites, as in
Bar-Natan l.1897–1908. This is a calculation in the integral generated foam lattice;
no rank-one Hom statement or ETW orientation comparison is inferred from it.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.MovieMove.MM12Decorated
open CategoryTheory Web
open MM12
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The closed core with shift zero, before inserting its second circle. -/
abbrev core : FoamCat P k Empty := MovieTool.BentMorse.bareCircle 0

/-- The core dot changes the survivor's shift from minus one to plus one. -/
def dot : circle (P := P) (k := k) ⟶ newborn :=
  FoamCat.homMk ((core (P := P) (k := k)).web.dotMat P none)
    ((IsFoam.dot (P := P) (k := k) (core (P := P) (k := k)).web none).of_eq (by
      norm_num [newborn, birthSource, circle, MM12.empty, FoamCat.withCircle]))

/-- Negative R1 insertion: dotted new cup minus the surviving-core dot correction. -/
def insertFoam : circle (P := P) (k := k) ⟶ pair :=
  (eqToHom (by rfl : circle (P := P) (k := k) = core.shiftBy (-1)) ≫
    core.circleDotCup) - dot ≫ core.circleCup

/-- The same negative insertion at the other circle of the common smoothing. -/
def oppositeInsertFoam : circle (P := P) (k := k) ⟶ pair := insertFoam ≫ exchangeFoam

/-- The coefficient of the corrected cup retains both pigment states. -/
theorem insertFoam_entry (σ : (circle (P := P) (k := k)).E → Bool)
    (τ : (pair (P := P) (k := k)).E → Bool) :
    (insertFoam (P := P) (k := k)).val σ τ =
      Web.chi (τ ∘ some = σ) * (((P.r (τ none))⁻¹ : Rˣ) : R) *
        (P.dot none τ - P.dot none σ) := by
  by_cases h : τ ∘ some = σ <;> simp [h, insertFoam, dot, FoamCat.circleDotCup, FoamCat.circleCup,
    FoamCat.comp_val, sub_eq_add_neg, FoamCat.homMk_val, Web.dotMat,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Web.birthMat,
    core, MovieTool.BentMorse.bareCircle, MovieTool.BentMorse.empty,
    FoamCat.withCircle, Web.addCircle, Equiv.optionCongr, FoamCat.shiftBy,
    Web.Adm, mul_comm, Web.chi, add_mul,
    circle, MM12.empty, mul_add]

/-- The dot correction kills the outgoing saddle on the entire two-term complex. -/
theorem insertFoam_saddle : insertFoam (P := P) (k := k) ≫
    pair.saddle (a := oldArc) (a' := none) (Option.some_ne_none none) = 0 := by
  refine FoamCat.hom_ext (Matrix.ext fun σ τ => ?_)
  simp only [FoamCat.comp_val, FoamCat.saddle, FoamCat.homMk_val,
    Web.saddleMat, Matrix.mul_diagonal, insertFoam_entry, FoamCat.zero_val,
    Matrix.zero_apply]
  by_cases h : τ ∘ some = σ
  · subst σ
    by_cases hc : τ oldArc = τ none <;>
      simp_all [Web.chi, Pigments.dot, Function.comp_def, oldArc]
  · simp [Web.chi, h]

/-- The other placement permutes the two actual output pigment coordinates. -/
theorem oppositeInsertFoam_entry (σ : (circle (P := P) (k := k)).E → Bool)
    (τ : (pair (P := P) (k := k)).E → Bool) :
    (oppositeInsertFoam (P := P) (k := k)).val σ τ =
      insertFoam.val σ (τ ∘ exchange) := by
  simpa only [oppositeInsertFoam, FoamCat.comp_val, exchangeFoam, FoamCat.homMk_val,
    pair_adm, Web.chi_pos trivial, mul_one] using
      Web.mul_relabelMat_apply pair.web exchange insertFoam.val σ τ

/-- The second placement is also a genuine chain-map component, on both terms. -/
theorem oppositeInsertFoam_saddle : oppositeInsertFoam (P := P) (k := k) ≫
    pair.saddle (a := oldArc) (a' := none) (Option.some_ne_none none) = 0 := by
  refine FoamCat.hom_ext (Matrix.ext fun σ τ => ?_)
  simp only [FoamCat.comp_val, FoamCat.saddle, FoamCat.homMk_val,
    Web.saddleMat, Matrix.mul_diagonal, oppositeInsertFoam_entry, insertFoam_entry,
    FoamCat.zero_val, Matrix.zero_apply]
  by_cases h : (τ ∘ exchange) ∘ some = σ
  · subst σ
    by_cases hc : τ oldArc = τ none <;>
      simp_all [Web.chi, Pigments.dot, Function.comp_def, exchange, oldArc]
  · simp [Web.chi, h]

/-- The empty source of the decorated MM12 variant has total quantum shift zero. -/
abbrev source : FoamCat P k Empty :=
  ⟨Empty, ⟨1, Function.Embedding.refl Empty⟩, 0⟩

/-- Include a kernel arrow into the first term in homological degree zero. -/
def firstInclusion {A : Type*} [Category A] [Preadditive A] {X Y Z : A}
    (d : X ⟶ Y) (i : Z ⟶ X) (hi : i ≫ d = 0) :
    Cx.single Z 0 ⟶ Cx.twoTerm d 0 where
  f := fun _ b => match b with | false => i | true => 0
  deg := by rintro _ (_ | _) h <;> first | exact (h rfl).elim | rfl
  comm := by
    refine Mat_.hom_ext _ _ fun (_ : Unit) (b : Bool) => ?_
    dsimp only [Cx.single, Cx.twoTerm, Cx.twoTermX, Mat_.comp_apply]
    rw [Fintype.sum_unique, Fintype.sum_bool]
    cases b
    · change (0 : Z ⟶ Z) ≫ i = (0 : Z ⟶ Y) ≫ (0 : Y ⟶ X) + i ≫ (0 : X ⟶ X)
      simp only [Limits.zero_comp, Limits.comp_zero, zero_add]
    · change (0 : Z ⟶ Z) ≫ (0 : Z ⟶ Y) =
        (0 : Z ⟶ Y) ≫ (0 : Y ⟶ Y) + i ≫ d
      simp only [Limits.zero_comp, hi, zero_add]

/-- Both actual decorated R1 insertions in the same bare-circle crossing complex. -/
inductive Event : {C : Type} → Diagram P k C → Diagram P k C → Type
  | insertLeft : Event (.flat circle) negativeCurl
  | insertRight : Event (.flat circle) negativeCurl

namespace Event
/-- The maps retain the outgoing differential; its kernel equations are proved above. -/
def map {C : Type} {D E : Diagram P k C} : Event D E → (D.complex ⟶ E.complex)
  | .insertLeft => firstInclusion _ insertFoam insertFoam_saddle
  | .insertRight => firstInclusion _ oppositeInsertFoam oppositeInsertFoam_saddle
end Event

/-- Birth followed by the decorated negative insertion at the first placement. -/
def left : Movie (Event (P := P) (k := k)) (.flat source) negativeCurl :=
  .then (.morse (.birth source)) (.event .insertLeft)

/-- Birth followed by the decorated negative insertion at the other placement. -/
def right : Movie (Event (P := P) (k := k)) (.flat source) negativeCurl :=
  .then (.morse (.birth source)) (.event .insertRight)

/-- The complete decorated left clip has the displayed corrected double-cup component. -/
theorem left_component : (((left (P := P) (k := k)).map Event.map).f () false) =
    source.birth ≫ insertFoam := by
  change (∑ _ : Unit, (source (P := P) (k := k)).birth ≫ insertFoam) = _
  exact Fintype.sum_unique _

/-- The actual birth followed by the decorated insertion is an antisymmetric
weighted dot difference on the two circles (Bar-Natan l.1902–1908). -/
theorem birth_insertFoam_entry (σ : Empty → Bool)
    (τ : (pair (P := P) (k := k)).E → Bool) :
    (((source (P := P) (k := k)).birth ≫ insertFoam).val σ τ) =
      (((P.r (τ oldArc))⁻¹ : Rˣ) : R) * (((P.r (τ none))⁻¹ : Rˣ) : R) *
        (P.dot none τ - P.dot oldArc τ) := by
  change ((source (P := P) (k := k)).web.birthMat P ⬝ (insertFoam (P := P) (k := k)).val) σ τ = _
  simp only [Matrix.mul_apply]
  change (∑ b : Option Empty → Bool,
    (source (P := P) (k := k)).web.birthMat P σ b * insertFoam.val b τ) = _
  erw [Finset.sum_eq_single (τ ∘ some)]
  · simp only [insertFoam_entry, one_mul,
      Web.birthMat, empty_adm (P := P) (k := k),
      Subsingleton.elim ((τ ∘ some) ∘ some) σ, and_self,
      Web.chi_pos trivial, Function.comp_apply]
    simp only [Pigments.dot, Function.comp_apply, oldArc, mul_assoc]
  · intro b _ hb
    rw [insertFoam_entry, Web.chi_neg (Ne.symm hb), zero_mul, zero_mul, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The two raw decorated birth clips have opposite signs, exactly as in
Bar-Natan l.1906–1908. The ETW sign correction is not inferred from this identity. -/
theorem birth_oppositeInsertFoam : (source (P := P) (k := k)).birth ≫
    oppositeInsertFoam = -(source.birth ≫ insertFoam) := by
  rw [oppositeInsertFoam, ← Category.assoc]
  refine FoamCat.hom_ext (Matrix.ext fun σ τ => ?_)
  change (((source (P := P) (k := k)).birth ≫ insertFoam).val ⬝
    pair.web.relabelMat exchange) σ τ = -((source.birth ≫ insertFoam).val σ τ)
  erw [Web.mul_relabelMat_apply, birth_insertFoam_entry, birth_insertFoam_entry,
    Web.chi_pos (pair_adm (τ ∘ exchange)), mul_one]
  simp only [Pigments.dot, Function.comp_apply, exchange,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- Both complete two-term decorated movies have the raw relative minus sign.
In particular this is stronger than Bar-Natan's up-to-sign homotopy assertion. -/
theorem map_right_eq_neg_left :
    (right (P := P) (k := k)).map Event.map =
      Cx.smulMap (-1 : k) (left.map Event.map) := by
  refine Cx.hom_ext (funext fun (_ : Unit) => funext fun b => ?_)
  cases b
  · change (∑ _ : Unit, (source (P := P) (k := k)).birth ≫ oppositeInsertFoam) =
      (-1 : k) • (∑ _ : Unit, source.birth ≫ insertFoam)
    simpa only [Fintype.sum_unique, neg_one_smul] using
      (birth_oppositeInsertFoam (P := P) (k := k))
  · change (∑ _ : Unit, (source (P := P) (k := k)).birth ≫
      (0 : circle ⟶ ((pair (P := P) (k := k)).surgery oldArc none))) =
      (-1 : k) • (∑ _ : Unit, source.birth ≫
        (0 : circle ⟶ (pair (P := P) (k := k)).surgery oldArc none))
    simp only [Limits.comp_zero, Finset.sum_const_zero, smul_zero]

/-- Correcting the second raw clip by minus one gives an exact positive comparison.
This specifies the algebraic correction; its geometric ETW identification remains open. -/
theorem map_left_eq_corrected_right :
    (left (P := P) (k := k)).map Event.map =
      Cx.smulMap (-1 : k) (right.map Event.map) := by
  rw [map_right_eq_neg_left]
  exact Cx.hom_ext (funext fun i => funext fun j => by
    simp only [Cx.smulMap, neg_one_smul, neg_neg])

/-- The explicitly sign-corrected decorated comparison extends through every exterior. -/
theorem corrected_inContext {C : Type} (H : DiagramContext P k Empty C) :
    Cx.Homotopic (H.map ((left (P := P) (k := k)).map Event.map))
      (H.map (Cx.smulMap (-1 : k) (right.map Event.map))) :=
  H.map_homotopic (.of_eq map_left_eq_corrected_right)

/-- The two circles receive opposite pigments, the surviving R1 summand. -/
def mixed : (pair (P := P) (k := k)).E → Bool := Web.extend true (fun _ => false)

/-- The decorated birth clip has a nonzero unit entry on the surviving mixed state. -/
theorem birth_insertFoam_mixed (σ : Empty → Bool) :
    (((source (P := P) (k := k)).birth ≫ insertFoam).val σ mixed) =
      (((P.r false)⁻¹ : Rˣ) : R) * (P.r true : R) := by
  rw [birth_insertFoam_entry]
  change (((P.r false)⁻¹ : Rˣ) : R) * (((P.r true)⁻¹ : Rˣ) : R) *
    P.singletonFactor true = _
  rw [P.singletonFactor_eq]
  rw [pow_two, mul_assoc, ← mul_assoc (((P.r true)⁻¹ : Rˣ) : R),
    Units.inv_mul, one_mul]

/-- Unit-normalized coefficient on the mixed-pigment degree-zero component.
It is an R-valued entry test and does not assert an integral rank-one Hom coordinate. -/
def coefficient (φ : (Diagram.flat (source (P := P) (k := k))).complex ⟶
    (negativeCurl (P := P) (k := k)).complex) : R :=
  (P.r false : R) * (φ.f () false).val (fun e => nomatch e) mixed *
    (((P.r true)⁻¹ : Rˣ) : R)

/-- The first raw decorated clip has normalized coefficient positive one. -/
theorem coefficient_left : coefficient ((left (P := P) (k := k)).map Event.map) = 1 := by
  simp only [coefficient, left_component, birth_insertFoam_mixed, ← mul_assoc,
    Units.mul_inv, one_mul, Units.mul_inv]

/-- The second raw clip has coefficient negative one, before the explicit correction. -/
theorem coefficient_right : coefficient ((right (P := P) (k := k)).map Event.map) = -1 := by
  rw [map_right_eq_neg_left]
  change (P.r false : R) * ((-1 : k) •
    (((left (P := P) (k := k)).map Event.map).f () false)).val
      (fun e => nomatch e) mixed * (((P.r true)⁻¹ : Rˣ) : R) = -1
  simpa only [coefficient, neg_one_smul, FoamCat.neg_val, Matrix.neg_apply,
    mul_neg, neg_mul] using
    congrArg Neg.neg (coefficient_left (P := P) (k := k))

end ExoticS4.Gl2.Tangle.MovieMove.MM12Decorated
