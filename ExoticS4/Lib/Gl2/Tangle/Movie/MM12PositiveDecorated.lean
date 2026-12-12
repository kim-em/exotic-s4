/- Decorated positive MM12 reverse clips (Bar-Natan l.1897–1908; F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM12Certificate
public import ExoticS4.Lib.Gl2.Tangle.Movie.Symmetry

/-!
# Decorated positive MM12 reverse clips

This file constructs the decorated positive Reidemeister I removal followed by Morse death
for the closed positive curl (Bar-Natan l.1897–1908; F l.1272–1283), dual to the negative
decorated birth clips of `MM12Decorated`.

The two choices of circle to cap in the degree-zero resolution have opposite raw composites
and cannot be equated by a chain homotopy over any nontrivial ring with `2` invertible.
As in `MM12Decorated`, this reproduces Bar-Natan's raw relative minus sign in the generated
foam lattice and does not assert an identification with ETW orientation normalization.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle.MovieMove.MM12PositiveDecorated

open CategoryTheory Equiv Web
open MM12
open MovieTool

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The empty target of the decorated positive reverse clip has quantum shift zero. -/
abbrev target : FoamCat P k Empty := MM12Decorated.source

/-- The surviving circle after decorated positive R1 removal has quantum shift one. -/
abbrev targetCircle : FoamCat P k Empty := (target (P := P) (k := k)).withCircle 1

/-- Decorated positive R1 removal: dotted new cap minus the surviving-core dot correction
(Bar-Natan l.1902–1908; F l.1282). -/
def removeFoam : pair (P := P) (k := k) ⟶ targetCircle :=
  (MM12Decorated.core.circleDotCap ≫
    eqToHom (by rfl : (MM12Decorated.core (P := P) (k := k)).shiftBy 1 = targetCircle)) -
  (MM12Decorated.core.circleCap ≫
    eqToHom (by rfl : (MM12Decorated.core (P := P) (k := k)).shiftBy (-1) = circle)) ≫
    MM12Decorated.dot ≫
    eqToHom (by rfl : newborn (P := P) (k := k) = targetCircle)

/-- The same decorated positive R1 removal at the other circle of the oriented smoothing. -/
def oppositeRemoveFoam : pair (P := P) (k := k) ⟶ targetCircle :=
  exchangeFoam ≫ removeFoam

/-- The decorated positive removal matrix retains both pigment states. -/
theorem removeFoam_entry (σ : (pair (P := P) (k := k)).E → Bool)
    (τ : (targetCircle (P := P) (k := k)).E → Bool) :
    (removeFoam (P := P) (k := k)).val σ τ =
      Web.chi (σ ∘ some = τ) * (((P.r (σ none))⁻¹ : Rˣ) : R) *
        (P.dot none σ - P.dot none τ) := by
  by_cases h : σ ∘ some = τ
  · simp [h, removeFoam, MM12Decorated.dot, FoamCat.circleDotCap, FoamCat.circleCap,
      FoamCat.comp_val, sub_eq_add_neg, FoamCat.homMk_val, Web.dotMat,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Web.deathMat, MM12Decorated.core,
      BentMorse.bareCircle, BentMorse.empty, FoamCat.withCircle, Web.addCircle,
      FoamCat.shiftBy, Web.Adm, Web.chi, circle, MM12.empty, target, MM12Decorated.source,
      newborn, birthSource]
    ring
  · simp [h, removeFoam, MM12Decorated.dot, FoamCat.circleDotCap, FoamCat.circleCap,
      FoamCat.comp_val, sub_eq_add_neg, FoamCat.homMk_val, Web.dotMat,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Web.deathMat, MM12Decorated.core,
      BentMorse.bareCircle, BentMorse.empty, FoamCat.withCircle, Web.addCircle,
      FoamCat.shiftBy, Web.chi, circle, MM12.empty, target, MM12Decorated.source,
      newborn, birthSource]

/-- Left composition with the exchange cylinder permutes the input pigment coordinates. -/
theorem oppositeRemoveFoam_entry (σ : (pair (P := P) (k := k)).E → Bool)
    (τ : (targetCircle (P := P) (k := k)).E → Bool) :
    (oppositeRemoveFoam (P := P) (k := k)).val σ τ =
      removeFoam.val (σ ∘ exchange) τ := by
  simpa only [oppositeRemoveFoam, FoamCat.comp_val, exchange, Equiv.symm_swap] using
    exchangeFoam_mul_apply (P := P) (k := k) removeFoam.val σ τ

/-- The incoming saddle of `positiveCurl`, landing in the bare two-circle presentation. -/
def saddle : (positiveOther (P := P) (k := k)).shiftBy (-1) ⟶ pair :=
  (positiveOther.shiftBy (-1)).saddle (a := oldArc) (a' := none) (Option.some_ne_none none) ≫
    eqToHom positive_last

private theorem comp_webEqHom_val {E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k Empty} {W V : Web Empty E} (n : ℤ)
    (h : (⟨E, W, n⟩ : FoamCat P k Empty) = ⟨E, V, n⟩)
    (f : X ⟶ (⟨E, W, n⟩ : FoamCat P k Empty)) : (f ≫ eqToHom h).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

private theorem webEqHom_comp_val {E : Type} [Fintype E] [DecidableEq E]
    {Y : FoamCat P k Empty} {W V : Web Empty E} (n : ℤ)
    (h : (⟨E, W, n⟩ : FoamCat P k Empty) = ⟨E, V, n⟩)
    (f : (⟨E, V, n⟩ : FoamCat P k Empty) ⟶ Y) : (eqToHom h ≫ f).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.id_comp f)

private theorem saddle_val :
    (saddle (P := P) (k := k)).val =
      (pair (P := P) (k := k)).web.saddleMat P oldArc none := by
  have h1 : (saddle (P := P) (k := k)).val =
      ((positiveOther (P := P) (k := k)).shiftBy (-1)).web.saddleMat P oldArc none :=
    comp_webEqHom_val (E := Option (Option Empty)) 0 positive_last
      ((positiveOther.shiftBy (-1)).saddle (a := oldArc) (a' := none) (Option.some_ne_none none))
  exact h1.trans (Web.surgery_saddleMat (P := P) pair.web oldArc none)

/-- The dot correction annihilates the incoming saddle on the entire positive curl complex. -/
theorem saddle_removeFoam : saddle (P := P) (k := k) ≫ removeFoam = 0 := by
  refine FoamCat.hom_ext (Matrix.ext fun σ τ => ?_)
  simp only [FoamCat.comp_val, saddle_val, Web.saddleMat, Matrix.diagonal_mul,
    removeFoam_entry, FoamCat.zero_val, Matrix.zero_apply]
  by_cases h : σ ∘ some = τ
  · subst τ
    by_cases hc : σ oldArc = σ none <;>
      simp_all [Web.chi, Pigments.dot, Function.comp_def, oldArc]
  · simp [Web.chi, h]

/-- The opposite placement also annihilates the incoming saddle. -/
theorem saddle_oppositeRemoveFoam :
    saddle (P := P) (k := k) ≫ oppositeRemoveFoam = 0 := by
  refine FoamCat.hom_ext (Matrix.ext fun σ τ => ?_)
  simp only [FoamCat.comp_val, saddle_val, Web.saddleMat, Matrix.diagonal_mul,
    oppositeRemoveFoam_entry, removeFoam_entry, FoamCat.zero_val, Matrix.zero_apply]
  by_cases h : (σ ∘ exchange) ∘ some = τ
  · subst τ
    by_cases hc : σ oldArc = σ none <;>
      simp_all [Web.chi, Pigments.dot, Function.comp_def, exchange, oldArc]
  · simp [Web.chi, h]

/-- The decorated positive removal out of the exact degree-zero vertex of `positiveCurl`. -/
def positiveRemove :
    (positiveCurl (P := P) (k := k)).complex.X.X true ⟶ targetCircle :=
  eqToHom positive_last ≫ removeFoam

/-- The opposite decorated positive removal out of the degree-zero vertex of `positiveCurl`. -/
def oppositePositiveRemove :
    (positiveCurl (P := P) (k := k)).complex.X.X true ⟶ targetCircle :=
  eqToHom positive_last ≫ oppositeRemoveFoam

/-- Chain-map equation for `positiveRemove` against the differential of `positiveCurl`. -/
theorem positiveSaddle_remove :
    ((positiveOther (P := P) (k := k)).shiftBy (-1)).saddle
      (a := oldArc) (a' := none) (Option.some_ne_none none) ≫ positiveRemove = 0 := by
  simpa only [positiveRemove, saddle, Category.assoc] using
    (saddle_removeFoam (P := P) (k := k))

/-- Chain-map equation for `oppositePositiveRemove` against the differential of `positiveCurl`. -/
theorem positiveSaddle_oppositeRemove :
    ((positiveOther (P := P) (k := k)).shiftBy (-1)).saddle
      (a := oldArc) (a' := none) (Option.some_ne_none none) ≫ oppositePositiveRemove = 0 := by
  simpa only [oppositePositiveRemove, saddle, Category.assoc] using
    (saddle_oppositeRemoveFoam (P := P) (k := k))

private theorem eqToIso_inv_comp_val {E : Type} [Fintype E] [DecidableEq E]
    {Y : FoamCat P k Empty} {W V : Web Empty E} (n : ℤ)
    (h : (⟨E, W, n⟩ : FoamCat P k Empty) = ⟨E, V, n⟩)
    (f : (⟨E, W, n⟩ : FoamCat P k Empty) ⟶ Y) : ((eqToIso h).inv ≫ f).val = f.val :=
  webEqHom_comp_val n h.symm f

private theorem comp_eqToIso_hom_val {E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k Empty} {W V : Web Empty E} (n : ℤ)
    (h : (⟨E, W, n⟩ : FoamCat P k Empty) = ⟨E, V, n⟩)
    (f : X ⟶ (⟨E, W, n⟩ : FoamCat P k Empty)) : (f ≫ (eqToIso h).hom).val = f.val :=
  comp_webEqHom_val n h f

omit [Invertible (2 : R)] in
private theorem transpose_relabelMat_mul_apply {E E' J : Type} [Fintype E] [DecidableEq E]
    (W : Web Empty E) (e : E ≃ E')
    (M : Matrix (E → Bool) J R) (σ : E' → Bool) (τ : J) :
    ((W.relabelMat e).transpose ⬝ M) σ τ = Web.chi (W.Adm (σ ∘ e)) * M (σ ∘ e) τ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ e)]
  · simp only [Matrix.transpose_apply, Web.relabelMat, and_true]
  · intro b _ hb
    rw [Matrix.transpose_apply, Web.relabelMat, Web.chi_neg (fun h => hb h.2.symm), zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Transporting the closed standard positive R1 projection through the explicit subdivision
and relabelling cylinders of `MM12Transport` reproduces `removeFoam` on the nose. -/
theorem transported_positiveProjection_eq_removeFoam :
    (BentMorse.barePairIso (P := P) (k := k) 0).inv ≫
      (FoamCat.reindex (BentMorse.noCuts Unit)).map (eqToHom FoamCat.posCurl_last.symm) ≫
      (FoamCat.reindex (BentMorse.noCuts Unit)).map FoamCat.positiveCurlProjectionFoam ≫
      (BentMorse.dividedCircleIso 1).inv ≫ (BentMorse.bareCircleIso 1).hom =
      removeFoam := by
  have hl :
      (BentMorse.barePairIso (P := P) (k := k) 0).inv ≫
        (FoamCat.reindex (BentMorse.noCuts Unit)).map (eqToHom FoamCat.posCurl_last.symm) ≫
        (FoamCat.reindex (BentMorse.noCuts Unit)).map FoamCat.positiveCurlProjectionFoam ≫
        (BentMorse.dividedCircleIso 1).inv ≫ (BentMorse.bareCircleIso 1).hom =
      ((BentMorse.barePairIso (P := P) (k := k) 0).inv ≫
        (BentMorse.circlePairIso 0).inv) ≫
        ((BentMorse.circlePairIso 0).hom ≫
          (FoamCat.reindex (BentMorse.noCuts Unit)).map (eqToHom FoamCat.posCurl_last.symm) ≫
          (FoamCat.reindex (BentMorse.noCuts Unit)).map FoamCat.positiveCurlProjectionFoam ≫
          (BentMorse.dividedCircleIso 1).inv) ≫
        (BentMorse.bareCircleIso 1).hom := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [hl, MM12Transport.positiveProjection_dotDifference, MM12Transport.dotCap_eq]
  dsimp only [BentMorse.barePairIso, BentMorse.bareCircleIso, Iso.trans_inv, Iso.trans_hom,
    Iso.symm_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  apply FoamCat.hom_ext
  rw [eqToIso_inv_comp_val (E := Option (Option Empty)) (0 + 0)]
  rw [← Category.assoc, ← Category.assoc, comp_eqToIso_hom_val (E := Option Empty) (0 + 1)]
  ext σ τ
  rw [removeFoam_entry]
  simp only [FoamCat.comp_val, sub_eq_add_neg, FoamCat.add_val, FoamCat.neg_val,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.add_apply,
    Matrix.neg_apply, FoamCat.relabelIso, FoamCat.homMk_val, FoamCat.circleDotCap,
    FoamCat.circleCap, MM12Transport.coreDot, FoamCat.reindex, FoamCat.curlCoreDot,
    FoamCat.curlCore, BentMorse.circle, FoamCat.shiftBy, FoamCat.circleObject]
  erw [Web.mul_relabelMat_apply, Web.mul_relabelMat_apply,
    transpose_relabelMat_mul_apply, transpose_relabelMat_mul_apply]
  simp only [Web.proj, Web.dotMat, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Web.deathMat]
  have heq : (σ ∘ ⇑BentMorse.circleArc.optionCongr) ∘ some =
      τ ∘ ⇑BentMorse.circleArc ↔ σ ∘ some = τ := by
    constructor
    · intro h
      funext x
      cases x with
      | none => exact congrFun h ()
      | some e => exact Empty.elim e
    · intro h
      funext x
      cases x
      exact congrFun h none
  have hadm1 : ({ next := 1, out := Function.Embedding.refl Unit } : Web Unit Unit).Adm
      (τ ∘ ⇑BentMorse.circleArc) := fun _ _ => rfl
  have hadm2 : (({ next := 1, out := Function.Embedding.refl Unit } : Web Unit Unit).reindex
      (BentMorse.noCuts Unit)).Adm (τ ∘ ⇑BentMorse.circleArc) := fun _ _ => rfl
  have hadm3 : (({ next := 1, out := Function.Embedding.refl Unit } : Web Unit Unit).reindex
      (BentMorse.noCuts Unit)).addCircle.Adm (σ ∘ ⇑BentMorse.circleArc.optionCongr) := by
    intro p _
    cases p <;> rfl
  erw [heq]
  by_cases h : σ ∘ some = τ
  · erw [Web.chi_pos hadm1, Web.chi_pos hadm2, Web.chi_pos hadm3,
      Web.chi_pos (And.intro hadm2 h), Web.chi_pos h]
    simp only [one_mul, mul_one, Pigments.dot, Function.comp_apply,
      Equiv.optionCongr_apply, Option.map_none]
    erw [show BentMorse.circleArc () = none from rfl]
    ring
  · simp only [h, and_false, Web.chi_neg (show ¬ False from id),
      zero_mul, mul_zero, neg_zero, add_zero]

/-- Project an arrow vanishing on the incoming differential from the second term of a
two-term complex in homological degrees minus one and zero. -/
def secondProjection {A : Type*} [Category A] [Preadditive A] {X Y Z : A}
    (d : X ⟶ Y) (p : Y ⟶ Z) (hp : d ≫ p = 0) :
    Cx.twoTerm d (-1) ⟶ Cx.single Z 0 :=
  Cx.twoTermProjection p hp

/-- Both decorated positive R1 removals out of the closed positive crossing complex. -/
inductive Event : {C : Type} → Diagram P k C → Diagram P k C → Type
  | removeLeft : Event positiveCurl (.flat targetCircle)
  | removeRight : Event positiveCurl (.flat targetCircle)

namespace Event

/-- The chain maps retain the incoming differential; its cokernel equations are proved above. -/
def map {C : Type} {D E : Diagram P k C} : Event D E → (D.complex ⟶ E.complex)
  | .removeLeft => secondProjection _ positiveRemove positiveSaddle_remove
  | .removeRight => secondProjection _ oppositePositiveRemove positiveSaddle_oppositeRemove

end Event

/-- Decorated positive removal at the first placement, followed by Morse death. -/
def left : Movie (Event (P := P) (k := k)) positiveCurl (.flat target) :=
  .then (.event .removeLeft) (.morse (.death target))

/-- Decorated positive removal at the other placement, followed by Morse death. -/
def right : Movie (Event (P := P) (k := k)) positiveCurl (.flat target) :=
  .then (.event .removeRight) (.morse (.death target))

/-- In the bare two-circle coordinates, the degree-zero component of the left clip is the
decorated removal followed by Morse death. -/
theorem left_component :
    eqToHom positive_last.symm ≫ (((left (P := P) (k := k)).map Event.map).f true ()) =
      removeFoam ≫ target.death := by
  change eqToHom positive_last.symm ≫
      (∑ _ : Unit, positiveRemove (P := P) (k := k) ≫ target.death) = _
  simp only [Fintype.sum_unique, positiveRemove, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The decorated positive removal followed by Morse death is an antisymmetric weighted
dot difference on the two circles (Bar-Natan l.1902–1908). -/
theorem removeFoam_death_entry (σ : (pair (P := P) (k := k)).E → Bool)
    (τ : Empty → Bool) :
    ((removeFoam (P := P) (k := k) ≫ target.death).val σ τ) =
      (((P.r (σ none))⁻¹ : Rˣ) : R) * (((P.r (σ oldArc))⁻¹ : Rˣ) : R) *
        (P.dot none σ - P.dot oldArc σ) := by
  change ((removeFoam (P := P) (k := k)).val ⬝ target.web.deathMat P) σ τ = _
  simp only [Matrix.mul_apply]
  change (∑ b : Option Empty → Bool,
    (removeFoam (P := P) (k := k)).val σ b * (target (P := P) (k := k)).web.deathMat P b τ) = _
  erw [Finset.sum_eq_single (σ ∘ some)]
  · simp only [removeFoam_entry, one_mul, Web.deathMat, empty_adm (P := P) (k := k),
      Subsingleton.elim ((σ ∘ some) ∘ some) τ, and_self, Web.chi_pos trivial,
      Function.comp_apply, Pigments.dot, oldArc]
    ring
  · intro b _ hb
    rw [removeFoam_entry, Web.chi_neg (Ne.symm hb), zero_mul, zero_mul, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The two raw decorated reverse clips have opposite signs (Bar-Natan l.1906–1908).
No identification with ETW orientation normalization is inferred from this identity. -/
theorem oppositeRemoveFoam_death :
    oppositeRemoveFoam (P := P) (k := k) ≫ target.death =
      -(removeFoam ≫ target.death) := by
  rw [oppositeRemoveFoam, Category.assoc]
  refine FoamCat.hom_ext (Matrix.ext fun σ τ => ?_)
  change ((exchangeFoam (P := P) (k := k)).val ⬝
    (removeFoam ≫ target.death).val) σ τ = -((removeFoam ≫ target.death).val σ τ)
  rw [exchangeFoam_mul_apply, removeFoam_death_entry, removeFoam_death_entry]
  simp only [Pigments.dot, Function.comp_apply, exchange, Equiv.symm_swap,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- Both complete two-term decorated reverse movies have the raw relative minus sign. -/
theorem map_right_eq_neg_left :
    (right (P := P) (k := k)).map Event.map =
      Cx.smulMap (-1 : k) (left.map Event.map) := by
  refine Cx.hom_ext (funext fun b => funext fun (_ : Unit) => ?_)
  cases b
  · change (∑ _ : Unit, (0 : (positiveOther.shiftBy (-1)) ⟶ targetCircle) ≫ target.death) =
      (-1 : k) • (∑ _ : Unit, (0 : (positiveOther.shiftBy (-1)) ⟶ targetCircle) ≫ target.death)
    simp only [Limits.zero_comp, Finset.sum_const_zero, smul_zero]
  · change (∑ _ : Unit, oppositePositiveRemove (P := P) (k := k) ≫ target.death) =
      (-1 : k) • (∑ _ : Unit, positiveRemove (P := P) (k := k) ≫ target.death)
    simp only [Fintype.sum_unique, oppositePositiveRemove, positiveRemove,
      Category.assoc, oppositeRemoveFoam_death, Preadditive.comp_neg, neg_one_smul]

/-- Correcting the second raw clip by minus one gives an exact positive chain-map equality.
This records the algebraic correction; its geometric ETW identification remains open. -/
theorem map_left_eq_corrected_right :
    (left (P := P) (k := k)).map Event.map =
      Cx.smulMap (-1 : k) (right.map Event.map) := by
  rw [map_right_eq_neg_left]
  exact Cx.hom_ext (funext fun i => funext fun j => by
    simp only [Cx.smulMap, neg_one_smul, neg_neg])

/-- The sign-corrected decorated reverse comparison extends identically through every
presented diagram context. -/
theorem corrected_inContext_eq {C : Type} (H : DiagramContext P k Empty C) :
    H.map ((left (P := P) (k := k)).map Event.map) =
      H.map (Cx.smulMap (-1 : k) (right.map Event.map)) :=
  congrArg H.map map_left_eq_corrected_right

/-- The sign-corrected decorated reverse comparison gives an honest homotopy in every exterior. -/
theorem corrected_inContext {C : Type} (H : DiagramContext P k Empty C) :
    Cx.Homotopic (H.map ((left (P := P) (k := k)).map Event.map))
      (H.map (Cx.smulMap (-1 : k) (right.map Event.map))) :=
  H.map_homotopic (.of_eq map_left_eq_corrected_right)

/-- On the surviving mixed-pigment state, the composite entry is a unit product. -/
theorem removeFoam_death_mixed (τ : Empty → Bool) :
    ((removeFoam (P := P) (k := k) ≫ target.death).val MM12Decorated.mixed τ) =
      (((P.r false)⁻¹ : Rˣ) : R) * (P.r true : R) := by
  rw [removeFoam_death_entry]
  change (((P.r true)⁻¹ : Rˣ) : R) * (((P.r false)⁻¹ : Rˣ) : R) *
    P.singletonFactor true = _
  rw [P.singletonFactor_eq, pow_two]
  calc
    (((P.r true)⁻¹ : Rˣ) : R) * (((P.r false)⁻¹ : Rˣ) : R) *
        ((P.r true : R) * (P.r true : R))
      = (((P.r false)⁻¹ : Rˣ) : R) *
          ((((P.r true)⁻¹ : Rˣ) : R) * (P.r true : R)) * (P.r true : R) := by ring
    _ = (((P.r false)⁻¹ : Rˣ) : R) * (P.r true : R) := by
        rw [Units.inv_mul, mul_one]

/-- Unit-normalized coefficient on the mixed-pigment degree-zero component. -/
def coefficient (φ : (positiveCurl (P := P) (k := k)).complex ⟶
    (Diagram.flat (target (P := P) (k := k))).complex) : R :=
  (P.r false : R) * (eqToHom positive_last.symm ≫ φ.f true ()).val
    MM12Decorated.mixed (fun e => nomatch e) * (((P.r true)⁻¹ : Rˣ) : R)

/-- The first raw decorated reverse clip has normalized coefficient positive one. -/
theorem coefficient_left :
    coefficient ((left (P := P) (k := k)).map Event.map) = 1 := by
  simp only [coefficient, left_component, removeFoam_death_mixed, ← mul_assoc,
    Units.mul_inv, one_mul, Units.mul_inv]

/-- The mixed-pigment entry of the left clip is nonzero before unit normalization. -/
theorem left_entry_ne_zero [Nontrivial R] :
    (eqToHom positive_last.symm ≫
      (((left (P := P) (k := k)).map Event.map).f true ())).val
        MM12Decorated.mixed (fun e => nomatch e) ≠ 0 :=
  fun h => one_ne_zero ((coefficient_left (P := P) (k := k)).symm.trans (by
    simp only [coefficient, h, mul_zero, zero_mul]))

/-- Scalar multiplication acts on the mixed-pigment coefficient through `algebraMap k R`. -/
theorem coefficient_smul
    (φ : (positiveCurl (P := P) (k := k)).complex ⟶ (Diagram.flat target).complex)
    (c : k) :
    coefficient (Cx.smulMap c φ) = algebraMap k R c * coefficient φ := by
  simp only [coefficient, Cx.smulMap, Linear.comp_smul, FoamCat.smul_val,
    Matrix.smul_apply, Algebra.smul_def, mul_left_comm, mul_assoc]

/-- The second raw decorated reverse clip has normalized coefficient negative one. -/
theorem coefficient_right :
    coefficient ((right (P := P) (k := k)).map Event.map) = -1 := by
  rw [map_right_eq_neg_left, coefficient_smul, coefficient_left, map_neg, map_one, mul_one]

/-- Every degree-minus-one homotopy from `positiveCurl` (degrees `-1, 0`) to `target`
(degree `0`) vanishes identically, so homotopic chain maps are equal on the nose. -/
theorem homotopic_iff_eq
    {φ ψ : (positiveCurl (P := P) (k := k)).complex ⟶ (Diagram.flat target).complex} :
    Cx.Homotopic φ ψ ↔ φ = ψ := by
  refine ⟨fun h => ?_, Cx.Homotopic.of_eq⟩
  obtain ⟨H⟩ := h
  have hzero : H.h = 0 := by
    refine Mat_.hom_ext _ _ fun (b : Bool) (_ : Unit) => ?_
    refine Classical.byContradiction fun hne => ?_
    have hd := H.deg b () hne
    cases b
    · change (0 : ℤ) = (-1 : ℤ) + (-1) at hd
      omega
    · change (0 : ℤ) = (0 : ℤ) + (-1) at hd
      omega
  exact Cx.hom_ext (by
    simpa only [hzero, Limits.comp_zero, Limits.zero_comp, zero_add] using H.eq)

/-- The mixed-pigment coefficient is invariant under chain homotopy. -/
theorem coefficient_homotopic
    {φ ψ : (positiveCurl (P := P) (k := k)).complex ⟶ (Diagram.flat target).complex}
    (h : Cx.Homotopic φ ψ) : coefficient φ = coefficient ψ :=
  congrArg coefficient (homotopic_iff_eq.mp h)

/-- The left decorated reverse clip is not nullhomotopic over any nontrivial ring. -/
theorem left_not_nullhomotopic [Nontrivial R] :
    ¬ Cx.Homotopic ((left (P := P) (k := k)).map Event.map)
      (Cx.smulMap (0 : k) (left.map Event.map)) :=
  fun h => one_ne_zero ((coefficient_left (P := P) (k := k)).symm.trans
    ((coefficient_homotopic h).trans (by
      simp only [coefficient_smul, map_zero, zero_mul])))

/-- The right decorated reverse clip is not nullhomotopic over any nontrivial ring. -/
theorem right_not_nullhomotopic [Nontrivial R] :
    ¬ Cx.Homotopic ((right (P := P) (k := k)).map Event.map)
      (Cx.smulMap (0 : k) (right.map Event.map)) :=
  fun h => neg_ne_zero.mpr (one_ne_zero (α := R))
    ((coefficient_right (P := P) (k := k)).symm.trans
      ((coefficient_homotopic h).trans (by
        simp only [coefficient_smul, map_zero, zero_mul])))

/-- A homotopy-class scalar comparing against the left clip is uniquely determined. -/
theorem scalar_of_homotopic [FaithfulSMul k R]
    {φ : (positiveCurl (P := P) (k := k)).complex ⟶ (Diagram.flat target).complex}
    {c : k} (h : Cx.Homotopic φ (Cx.smulMap c (left.map Event.map)))
    (hφ : coefficient φ = 1) : c = 1 :=
  FaithfulSMul.algebraMap_injective k R (by
    simpa only [coefficient_smul, coefficient_left, mul_one, hφ, map_one] using
      (coefficient_homotopic h).symm)

/-- Any homotopy scalar relating the raw right clip to the left clip must be `-1`. -/
theorem raw_scalar_neg_one [FaithfulSMul k R] {c : k}
    (h : Cx.Homotopic ((right (P := P) (k := k)).map Event.map)
      (Cx.smulMap c (left.map Event.map))) : c = -1 :=
  FaithfulSMul.algebraMap_injective k R (by
    simpa only [coefficient_smul, coefficient_left, coefficient_right, mul_one,
      map_neg, map_one] using (coefficient_homotopic h).symm)

/-- The raw relative minus sign cannot be absorbed by a chain homotopy (`2` is invertible). -/
theorem left_not_homotopic_right [Nontrivial R] :
    ¬ Cx.Homotopic ((left (P := P) (k := k)).map Event.map) (right.map Event.map) := by
  intro h
  have h1 : (1 : R) = -1 :=
    (coefficient_left (P := P) (k := k)).symm.trans
      ((coefficient_homotopic h).trans (coefficient_right (P := P) (k := k)))
  have h2 : (2 : R) = 0 := by
    calc
      (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1) := congrArg (1 + ·) h1
      _ = 0 := add_neg_cancel 1
  exact one_ne_zero (by
    calc
      (1 : R) = ⅟(2 : R) * (2 : R) := (invOf_mul_self (2 : R)).symm
      _ = ⅟(2 : R) * 0 := congrArg (⅟(2 : R) * ·) h2
      _ = 0 := mul_zero _)

/-- The integral cap Hom line for the decorated positive reverse clip (F l.1206–1211). -/
def decoratedReverseSimple [CharZero R] :
    Cx.SimpleLocalHom (k := ℤ)
      (Cx.single (BentMorse.bareCircle (P := P) (k := ℤ) 1) 0)
      (Cx.single target 0) := by
  simpa only [target, MM12Decorated.source, BentMorse.bareCircle, BentMorse.empty,
    FoamCat.withCircle, MatchingModel.obj, MatchingModel.web, FoamCat.circleObject,
    FoamCat.shiftBy, inv_one, Int.reduceAdd] using
    (Cx.singleSimpleLocalHom 0
      (FoamCat.matchingCircleCapHomEquiv (⟨1⟩ : Arc P ℤ Empty) 1 Int.cast_injective))

/-- The local Hom reduction of `positiveCurl` to its surviving bare-circle cap line. -/
def decoratedReverseReduction :
    Cx.LocalHomReduction (positiveCurl (P := P) (k := k)).complex
      (Diagram.flat target).complex
      (Cx.single (BentMorse.bareCircle 1) 0) (Cx.single target 0) :=
  .ofHEquivs MM12.positiveToBare (.refl _)

/-- The explicit relative minus sign is retained in the integral decorated reverse
comparison (Bar-Natan l.1897–1908; F l.1272–1283). -/
theorem decoratedReverse_integral_comparison [CharZero R] :
    (decoratedReverseSimple (P := P)).coefficient
        (decoratedReverseReduction.bend (left.map Event.map)) =
      (decoratedReverseSimple (P := P)).coefficient
        (decoratedReverseReduction.bend
          (Cx.smulMap (-1 : ℤ) (right.map Event.map))) :=
  congrArg (fun f => (decoratedReverseSimple (P := P)).coefficient
    (decoratedReverseReduction.bend f)) map_left_eq_corrected_right

/-- The sign-corrected decorated positive reverse comparison, packaged for `SymmetryOrbit`. -/
def mm12PositiveDecorated : Movie.ComparisonData (P := P) (k := k) :=
  .ofMaps ((left (P := P) (k := k)).map Event.map)
    (Cx.smulMap (-1 : k) (right.map Event.map))

/-- The raw decorated positive reverse comparison with its explicit `-1` scalar. -/
def mm12PositiveDecoratedRaw : Movie.ComparisonData (P := P) (k := k) :=
  .ofMaps ((right (P := P) (k := k)).map Event.map)
    (Cx.smulMap (-1 : k) (left.map Event.map))

/-- The sign-corrected decorated positive reverse comparison survives every finite
combination of duality, additive functors, endpoint cylinders, and exteriors. -/
theorem mm12PositiveDecorated_orbit {d : Movie.ComparisonData (P := P) (k := k)}
    (o : Movie.SymmetryOrbit (mm12PositiveDecorated (P := P) (k := k)) d) : d.Holds :=
  o.holds (.of_eq map_left_eq_corrected_right)

/-- The raw relative minus sign survives every finite combination of duality, additive
functors, endpoint cylinders, and exteriors. -/
theorem mm12PositiveDecoratedRaw_orbit {d : Movie.ComparisonData (P := P) (k := k)}
    (o : Movie.SymmetryOrbit (mm12PositiveDecoratedRaw (P := P) (k := k)) d) : d.Holds :=
  o.holds (.of_eq map_right_eq_neg_left)

/-- The raw decorated relative minus sign survives duality explicitly. -/
theorem decoratedReverse_dual_raw :
    FoamCat.dualChain ((right (P := P) (k := k)).map Event.map) =
      Cx.smulMap (-1 : k) (FoamCat.dualChain (left.map Event.map)) :=
  (congrArg FoamCat.dualChain map_right_eq_neg_left).trans (FoamCat.dualChain_smul _ _)

section Framed

variable {K L : Cx (FoamCat P ℤ Empty)} (evalLeft evalRight : K ⟶ L)

/-- Signed evaluator comparison for the decorated positive reverse clip over `ℤ`.
The right evaluated map is compared to the explicitly negated raw right-hand reference;
the evaluator must supply that phase before comparison. -/
theorem framed_decorated_reverse
    (s : K ≅ (positiveCurl (P := P) (k := ℤ)).complex)
    (t : L ≅ (Diagram.flat (target (P := P) (k := ℤ))).complex)
    (comparison : Movie.SignedEvaluatorComparison s t evalLeft evalRight
      (left.map Event.map)
      (Cx.smulMap (-1 : ℤ) (right.map Event.map)) Cx.Homotopic) :
    Cx.Homotopic evalLeft evalRight :=
  comparison.homotopic (.of_eq map_left_eq_corrected_right)

end Framed

end ExoticS4.Gl2.Tangle.MovieMove.MM12PositiveDecorated
