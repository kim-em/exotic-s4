/- The transported differential of the sweep RIII cubes, MWW lines 624–667. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientUnits
import all ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedCancellation
import all ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientMatching
import all ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientUnits

/-!
# The differential of the signed RIII cube in the matching basis

The delooped signed cube has nine summands, each isomorphic to a matching web on three arcs.
We compute the diagonal entries of its differential in this presentation. The inclusion and
projection of a summand at a resolution without a circle extend and restrict the boundary
colouring with coefficient one. At the circle resolution they are the cup and cap of the
delooping, weighted by the pigment of the circle. Summing over that pigment gives
`matchingDifferential_apply`, and `matchingDifferential_eq_coefficient` expresses the entries
through the Gaussian integer coefficients of `R3CoefficientData`.
-/

public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients

open CategoryTheory
open scoped Web

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The coefficient of the inclusion of a summand, at the circle pigment `t`. -/
private def inclusionFactor (P : Pigments R) : CircleShift → Bool → R
  | .ordinary, t => if t then 0 else 1
  | .high, t => circleFactor P t false
  | .low, t => circleFactor P t true

/-- The coefficient of the projection to a summand, at the circle pigment `t`. -/
private def projectionFactor (P : Pigments R) : CircleShift → Bool → R
  | .ordinary, t => if t then 0 else 1
  | .high, t => circleFactor P t true
  | .low, t => circleFactor P t false

private theorem comp_eqToHom_val {C E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k C} {W V : Web C E} {n m : ℤ}
    (h : (⟨E, W, n⟩ : FoamCat P k C) = ⟨E, V, m⟩)
    (f : X ⟶ (⟨E, W, n⟩ : FoamCat P k C)) : (f ≫ eqToHom h).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

private theorem eqToHom_comp_val {C E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k C} {W V : Web C E} {n m : ℤ}
    (h : (⟨E, V, m⟩ : FoamCat P k C) = ⟨E, W, n⟩)
    (f : (⟨E, W, n⟩ : FoamCat P k C) ⟶ X) : (eqToHom h ≫ f).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.id_comp f)

private theorem comp_comp_apply {A B X Y : FoamCat P k (Fin 3)} (f : A ⟶ X) (d : X ⟶ Y)
    (g : Y ⟶ B) (a : A.E → Bool) (b : B.E → Bool) :
    (f ≫ d ≫ g).val a b =
      ∑ σ : X.E → Bool, ∑ τ : Y.E → Bool, f.val a σ * (d.val σ τ * g.val τ b) := by
  rw [FoamCat.comp_val, FoamCat.comp_val, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]

/-- Evaluate a composite through two objects whose arcs are the standard nine. -/
private theorem comp_comp_val {A B X Y : FoamCat P k (Fin 3)} {W V : Web (Fin 3) Arcs} {n m : ℤ}
    (hx : X = ⟨Arcs, W, n⟩) (hy : Y = ⟨Arcs, V, m⟩) (f : A ⟶ X) (d : X ⟶ Y) (g : Y ⟶ B)
    (a : A.E → Bool) (b : B.E → Bool) :
    (f ≫ d ≫ g).val a b = ∑ σ : Arcs → Bool, ∑ τ : Arcs → Bool,
      (f ≫ eqToHom hx).val a σ *
        (d.val (σ ∘ Equiv.cast (congrArg FoamCat.E hx)) (τ ∘ Equiv.cast (congrArg FoamCat.E hy)) *
          (eqToHom hy.symm ≫ g).val τ b) := by
  subst hx
  subst hy
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact comp_comp_apply f d g a b

private theorem circleExpand_bit (w : Bool) (b : SweepResolution) (t : Bool) :
    circleExpand w (Web.extend t (bit b)) = colour w circleResolution b t := by
  obtain ⟨⟨a, c⟩, d⟩ := b
  decide +revert

omit [Invertible (2 : R)] in
/-- A matrix row supported on the extensions of one boundary colouring by a circle pigment. -/
private theorem sum_extend (f g : (Option (Fin 3) → Bool) → R) (c : Bool → R) (σ : Fin 3 → Bool)
    (hf : ∀ t ρ, f (Web.extend t ρ) = Web.chi (ρ = σ) * c t) :
    ∑ ρ : Option (Fin 3) → Bool, f ρ * g ρ = ∑ t : Bool, c t * g (Web.extend t σ) := by
  rw [← (Equiv.piOptionEquivProd (β := fun _ : Option (Fin 3) => Bool)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single σ]
  · change f (Web.extend t σ) * _ = _
    rw [hf, Web.chi_pos rfl, one_mul]
    rfl
  · intro ρ _ hρ
    change f (Web.extend t ρ) * _ = 0
    rw [hf, Web.chi_neg hρ, zero_mul, zero_mul]
  · simp

/-- The turnback web on three arcs, the circle resolution without its circle. -/
private abbrev turnback (P : Pigments R) (k : Type) (w : Bool) (n : ℤ) :
    FoamCat P k (Fin 3) := ⟨Fin 3, smoothing w true, n⟩

/-- The summand of the split circle with the given shift, on its three arcs. -/
private abbrev circleSummand (P : Pigments R) (k : Type)
    (w : Bool) (n : ℤ) (c : Bool) : FoamCat P k (Fin 3) :=
  ⟨Fin 3, smoothing w true, n + bif c then -1 else 1⟩

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem circlePair_obj (w : Bool) (n : ℤ) (c : Bool) :
    (turnback P k w n).circlePair.X c = circleSummand P k w n c := by
  cases c <;> rfl

/-- The cup including a summand: undotted for the higher shift, dotted for the lower. -/
private def cup (w : Bool) (n : ℤ) (c : Bool) :
    circleSummand P k w n c ⟶ circleBase w n :=
  match c with
  | false => (turnback P k w n).circleCup
  | true => (turnback P k w n).circleDotCup

/-- The cap projecting to a summand: dotted for the higher shift, undotted for the lower. -/
private def cap (w : Bool) (n : ℤ) (c : Bool) :
    circleBase w n ⟶ circleSummand P k w n c :=
  match c with
  | false => (turnback P k w n).circleDotCap
  | true => (turnback P k w n).circleCap

private theorem delooping_inv (w : Bool) (n : ℤ) (c : Bool) :
    (turnback P k w n).delooping.inv c PUnit.unit =
      eqToHom (circlePair_obj w n c) ≫ cup w n c := by
  cases c <;> exact (Category.id_comp _).symm

private theorem delooping_hom (w : Bool) (n : ℤ) (c : Bool) :
    (turnback P k w n).delooping.hom PUnit.unit c =
      cap w n c ≫ eqToHom (circlePair_obj w n c).symm := by
  cases c <;> exact (Category.comp_id _).symm

private theorem cup_apply (w : Bool) (n : ℤ) (c t : Bool) (σ ρ : Fin 3 → Bool) :
    (cup (P := P) (k := k) w n c).val σ (Web.extend t ρ) =
      Web.chi (ρ = σ) * circleFactor P t c := by
  by_cases h : ρ = σ
  · subst h
    rw [Web.chi_pos rfl, one_mul, ← circleCup_factor (P := P) (k := k) w n t c ρ]
    cases c <;> rfl
  · rw [Web.chi_neg h, zero_mul]
    have hb : (smoothing w true).birthMat P σ (Web.extend t ρ) = 0 := by
      rw [Web.birthMat, Web.chi_neg (fun hh => h hh.2), zero_mul]
    cases c
    · exact hb
    · change ((smoothing w true).birthMat P ⬝ (smoothing w true).addCircle.dotMat P none) σ
        (Web.extend t ρ) = 0
      rw [Web.dotMat, Matrix.mul_diagonal, hb, zero_mul]

private theorem cap_apply (w : Bool) (n : ℤ) (c t : Bool) (σ ρ : Fin 3 → Bool) :
    (cap (P := P) (k := k) w n c).val (Web.extend t ρ) σ =
      Web.chi (ρ = σ) * circleFactor P t (!c) := by
  by_cases h : ρ = σ
  · subst h
    rw [Web.chi_pos rfl, one_mul, ← circleCap_factor (P := P) (k := k) w n t (!c) ρ]
    cases c <;> rfl
  · rw [Web.chi_neg h, zero_mul]
    have hb : (smoothing w true).deathMat P (Web.extend t ρ) σ = 0 := by
      rw [Web.deathMat, Web.chi_neg (fun hh => h hh.2), zero_mul]
    cases c
    · change ((smoothing w true).addCircle.dotMat P none ⬝ (smoothing w true).deathMat P)
        (Web.extend t ρ) σ = 0
      rw [Web.dotMat, Matrix.diagonal_mul, hb, mul_zero]
    · exact hb

private theorem cup_cylinder_apply (w : Bool) (n : ℤ) (c : Bool) (b : SweepResolution)
    (τ : Arcs → Bool) :
    (cup (P := P) (k := k) w n c ≫ (circleCylinder w n).hom).val (bit b) τ =
      ∑ t : Bool, circleFactor P t c * Web.chi (τ = colour w circleResolution b t) := by
  rw [FoamCat.comp_val, Matrix.mul_apply]
  refine (sum_extend _ _ (fun t => circleFactor P t c) (bit b)
    fun t ρ => cup_apply w n c t (bit b) ρ).trans ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [circleCylinder_hom_apply, circleExpand_bit]

private theorem cylinder_cap_apply (w : Bool) (n : ℤ) (c : Bool) (b : SweepResolution)
    (τ : Arcs → Bool) :
    ((circleCylinder w n).inv ≫ cap (P := P) (k := k) w n c).val τ (bit b) =
      ∑ t : Bool, circleFactor P t (!c) * Web.chi (τ = colour w circleResolution b t) := by
  rw [FoamCat.comp_val, Matrix.mul_apply]
  refine (Finset.sum_congr rfl fun ρ _ => mul_comm _ _).trans ?_
  refine (sum_extend _ _ (fun t => circleFactor P t (!c)) (bit b)
    fun t ρ => cap_apply w n c t (bit b) ρ).trans ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [circleCylinder_inv_val, Matrix.transpose_apply, circleCylinder_hom_apply, circleExpand_bit]

set_option maxHeartbeats 800000 in
-- The index of the circle summand is transported along an equality of matrix families.
private theorem splitCircle_inv (w p q r c : Bool) :
    (signedDeloopVertexIso (P := P) (k := k) w p q r (signedCircleIndex w p q r)).inv
        (signedSplitCircleIndex w p q r c).2 PUnit.unit =
      eqToHom (object_cast (signedDeloopedVertex_circle w p q r) c) ≫
        ((turnback P k w (signedCircleShift p r)).delooping.inv c PUnit.unit ≫
          (circleCylinder w (signedCircleShift p r)).hom) ≫
            eqToHom (signedCircleIndex_obj w p q r).symm := by
  let e := (Mat_.embedding (FoamCat P k (Fin 3))).mapIso
    (eqToIso (signedCircleIndex_obj (P := P) (k := k) w p q r)) ≪≫
      circleDelooping w (signedCircleShift p r)
  have he : e.inv c PUnit.unit =
      ((turnback P k w (signedCircleShift p r)).delooping.inv c PUnit.unit ≫
        (circleCylinder w (signedCircleShift p r)).hom) ≫
          eqToHom (signedCircleIndex_obj w p q r).symm := by
    simp [e, circleDelooping, Iso.trans_inv, Mat_.comp_apply, Mat_.embedding]
  rw [← he]
  simp only [signedDeloopVertexIso, dite_true, signedSplitCircleIndex, Iso.trans_inv,
    eqToIso.inv, Category.assoc]
  exact signed_eqToHom_comp_apply (signedDeloopedVertex_circle w p q r) e.inv c PUnit.unit

set_option maxHeartbeats 800000 in
-- The index of the circle summand is transported along an equality of matrix families.
private theorem splitCircle_hom (w p q r c : Bool) :
    (signedDeloopVertexIso (P := P) (k := k) w p q r (signedCircleIndex w p q r)).hom
        PUnit.unit (signedSplitCircleIndex w p q r c).2 =
      eqToHom (signedCircleIndex_obj w p q r) ≫
        ((circleCylinder w (signedCircleShift p r)).inv ≫
          (turnback P k w (signedCircleShift p r)).delooping.hom PUnit.unit c) ≫
            eqToHom (object_cast (signedDeloopedVertex_circle w p q r) c).symm := by
  let e := (Mat_.embedding (FoamCat P k (Fin 3))).mapIso
    (eqToIso (signedCircleIndex_obj (P := P) (k := k) w p q r)) ≪≫
      circleDelooping w (signedCircleShift p r)
  have he : e.hom PUnit.unit c = eqToHom (signedCircleIndex_obj w p q r) ≫
      ((circleCylinder w (signedCircleShift p r)).inv ≫
        (turnback P k w (signedCircleShift p r)).delooping.hom PUnit.unit c) := by
    simp [e, circleDelooping, Iso.trans_hom, Mat_.comp_apply, Mat_.embedding]
  rw [← Category.assoc, ← he]
  simp only [signedDeloopVertexIso, dite_true, signedSplitCircleIndex, Iso.trans_hom,
    eqToIso.hom, ← Category.assoc]
  exact signed_comp_eqToHom_apply (signedDeloopedVertex_circle w p q r) e.hom PUnit.unit c

private theorem state_obj (w p q r : Bool) (i : ResolvedState) :
    (signedWord (P := P) (k := k) w p q r).complex.X.X (stateIndex w p q r i).1 =
      ⟨Arcs, resolution w i.val.resolution.1.1 i.val.resolution.1.2 i.val.resolution.2,
        degree ((p, q), r) i.val.resolution⟩ := by
  rw [stateIndex_first, sweepResolutionIndex_obj, resolved_degree]

private theorem circle_hom (w p q r c : Bool) {W : Web (Fin 3) (Fin 3)} {n m : ℤ}
    (h : (⟨Fin 3, W, n⟩ : FoamCat P k (Fin 3)) =
      (signedDeloopedComplex (P := P) (k := k) w p q r).X.X (signedSplitCircleIndex w p q r c))
    (h' : (signedWord (P := P) (k := k) w p q r).complex.X.X (signedCircleIndex w p q r) =
      ⟨Arcs, resolution w true false true, m⟩) (b : SweepResolution) (τ : Arcs → Bool) :
    ((eqToHom h ≫ (signedDeloopVertexIso w p q r (signedCircleIndex w p q r)).inv
      (signedSplitCircleIndex w p q r c).2 PUnit.unit) ≫ eqToHom h').val (bit b) τ =
      ∑ t : Bool, circleFactor P t c * Web.chi (τ = colour w circleResolution b t) := by
  rw [splitCircle_inv, delooping_inv]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [eqToHom_comp_val, ← Category.assoc, comp_eqToHom_val]
  exact cup_cylinder_apply w _ c b τ

private theorem circle_inv (w p q r c : Bool) {W : Web (Fin 3) (Fin 3)} {n m : ℤ}
    (h : (signedDeloopedComplex (P := P) (k := k) w p q r).X.X (signedSplitCircleIndex w p q r c) =
      ⟨Fin 3, W, n⟩)
    (h' : (⟨Arcs, resolution w true false true, m⟩ : FoamCat P k (Fin 3)) =
      (signedWord (P := P) (k := k) w p q r).complex.X.X (signedCircleIndex w p q r))
    (b : SweepResolution) (τ : Arcs → Bool) :
    (eqToHom h' ≫ (signedDeloopVertexIso w p q r (signedCircleIndex w p q r)).hom
      PUnit.unit (signedSplitCircleIndex w p q r c).2 ≫ eqToHom h).val τ (bit b) =
      ∑ t : Bool, circleFactor P t (!c) * Web.chi (τ = colour w circleResolution b t) := by
  rw [splitCircle_hom, delooping_hom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [eqToHom_comp_val, ← Category.assoc, comp_eqToHom_val]
  exact cylinder_cap_apply w _ c b τ

private theorem ordinary_hom (w p q r : Bool) (x : SweepResolution) (hx : x ≠ circleResolution)
    {W : Web (Fin 3) (Fin 3)} {n m l : ℤ}
    (h₁ : (⟨Fin 3, W, n⟩ : FoamCat P k (Fin 3)) = ⟨Fin 3, matchingWeb w x, l⟩)
    (h₂ : (⟨Arcs, resolution w x.1.1 x.1.2 x.2, l⟩ : FoamCat P k (Fin 3)) =
      (signedDeloopedComplex (P := P) (k := k) w p q r).X.X
        (signedPlainIndex w p q r (sweepResolutionIndex w p q r x) (ordinary_ne w p q r x hx)))
    (h₃ : (signedWord (P := P) (k := k) w p q r).complex.X.X (sweepResolutionIndex w p q r x) =
      ⟨Arcs, resolution w x.1.1 x.1.2 x.2, m⟩) (b : SweepResolution) (τ : Arcs → Bool) :
    (((eqToHom h₁ ≫ (matchingCylinder w x hx l).hom ≫ eqToHom h₂) ≫
      (signedDeloopVertexIso w p q r (sweepResolutionIndex w p q r x)).inv
        (signedPlainIndex w p q r _ (ordinary_ne w p q r x hx)).2 PUnit.unit) ≫
          eqToHom h₃).val (bit b) τ = Web.chi (τ = colour w x b false) := by
  rw [signedPlainIndex_inv]
  simp only [Category.assoc, eqToHom_trans]
  rw [eqToHom_comp_val, comp_eqToHom_val, matchingCylinder_hom_apply]

private theorem ordinary_inv (w p q r : Bool) (x : SweepResolution) (hx : x ≠ circleResolution)
    {W : Web (Fin 3) (Fin 3)} {n m l : ℤ}
    (h₁ : (⟨Fin 3, matchingWeb w x, l⟩ : FoamCat P k (Fin 3)) = ⟨Fin 3, W, n⟩)
    (h₂ : (signedDeloopedComplex (P := P) (k := k) w p q r).X.X
        (signedPlainIndex w p q r (sweepResolutionIndex w p q r x) (ordinary_ne w p q r x hx)) =
      ⟨Arcs, resolution w x.1.1 x.1.2 x.2, l⟩)
    (h₃ : (⟨Arcs, resolution w x.1.1 x.1.2 x.2, m⟩ : FoamCat P k (Fin 3)) =
      (signedWord (P := P) (k := k) w p q r).complex.X.X (sweepResolutionIndex w p q r x))
    (b : SweepResolution) (τ : Arcs → Bool) :
    (eqToHom h₃ ≫ (signedDeloopVertexIso w p q r (sweepResolutionIndex w p q r x)).hom
        PUnit.unit (signedPlainIndex w p q r _ (ordinary_ne w p q r x hx)).2 ≫
          (eqToHom h₂ ≫ (matchingCylinder w x hx l).inv) ≫ eqToHom h₁).val τ (bit b) =
      Web.chi (τ = colour w x b false) := by
  rw [signedPlainIndex_hom]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [eqToHom_comp_val, comp_eqToHom_val, matchingCylinder_inv_apply]

private theorem stateMatchingIso_ordinary (w p q r : Bool) (x : SweepResolution)
    (h : (⟨x, .ordinary⟩ : State) ∈ states) :
    ∃ h₁ h₂, stateMatchingIso (P := P) (k := k) w p q r ⟨⟨x, .ordinary⟩, h⟩ =
      eqToIso h₁ ≪≫ matchingCylinder w x (ordinary_mem x h) (degree ((p, q), r) x) ≪≫
        eqToIso h₂ :=
  ⟨_, _, rfl⟩

private theorem stateMatchingIso_high (w p q r : Bool)
    (h : (⟨circleResolution, .high⟩ : State) ∈ states) :
    ∃ h₁, stateMatchingIso (P := P) (k := k) w p q r ⟨⟨circleResolution, .high⟩, h⟩ =
      eqToIso h₁ :=
  ⟨_, eqToIso_trans _ _⟩

private theorem stateMatchingIso_low (w p q r : Bool)
    (h : (⟨circleResolution, .low⟩ : State) ∈ states) :
    ∃ h₁, stateMatchingIso (P := P) (k := k) w p q r ⟨⟨circleResolution, .low⟩, h⟩ =
      eqToIso h₁ :=
  ⟨_, eqToIso_trans _ _⟩

/-- The inclusion of a matching summand into its resolution extends the boundary colouring,
weighted by the cup at a split circle. -/
private theorem state_inclusion (w p q r : Bool) (i : ResolvedState) (b : SweepResolution)
    (τ : Arcs → Bool) :
    (((stateMatchingIso (P := P) (k := k) w p q r i).hom ≫
      (signedDeloopVertexIso w p q r (stateIndex w p q r i).1).inv
        (stateIndex w p q r i).2 PUnit.unit) ≫ eqToHom (state_obj w p q r i)).val (bit b) τ =
      ∑ t : Bool, inclusionFactor P i.val.shift t *
        Web.chi (τ = colour w i.val.resolution b t) := by
  obtain ⟨⟨x, sh⟩, h⟩ := i
  cases sh with
  | ordinary =>
    obtain ⟨h₁, h₂, e⟩ := stateMatchingIso_ordinary (P := P) (k := k) w p q r x h
    rw [e]
    refine (ordinary_hom w p q r x (ordinary_mem x h) h₁ h₂ _ b τ).trans ?_
    simp [inclusionFactor]
  | high =>
    cases high_mem x h
    obtain ⟨h₁, e⟩ := stateMatchingIso_high (P := P) (k := k) w p q r h
    rw [e]
    exact circle_hom w p q r false h₁ _ b τ
  | low =>
    cases low_mem x h
    obtain ⟨h₁, e⟩ := stateMatchingIso_low (P := P) (k := k) w p q r h
    rw [e]
    exact circle_hom w p q r true h₁ _ b τ

/-- The projection of a resolution to a matching summand restricts to the boundary colouring,
weighted by the cap at a split circle. -/
private theorem state_projection (w p q r : Bool) (i : ResolvedState) (b : SweepResolution)
    (τ : Arcs → Bool) :
    (eqToHom (state_obj w p q r i).symm ≫
      (signedDeloopVertexIso w p q r (stateIndex w p q r i).1).hom
        PUnit.unit (stateIndex w p q r i).2 ≫
          (stateMatchingIso (P := P) (k := k) w p q r i).inv).val τ (bit b) =
      ∑ t : Bool, projectionFactor P i.val.shift t *
        Web.chi (τ = colour w i.val.resolution b t) := by
  obtain ⟨⟨x, sh⟩, h⟩ := i
  cases sh with
  | ordinary =>
    obtain ⟨h₁, h₂, e⟩ := stateMatchingIso_ordinary (P := P) (k := k) w p q r x h
    rw [e]
    refine (ordinary_inv w p q r x (ordinary_mem x h) h₁.symm h₂.symm _ b τ).trans ?_
    simp [projectionFactor]
  | high =>
    cases high_mem x h
    obtain ⟨h₁, e⟩ := stateMatchingIso_high (P := P) (k := k) w p q r h
    rw [e]
    exact circle_inv w p q r false h₁.symm _ b τ
  | low =>
    cases low_mem x h
    obtain ⟨h₁, e⟩ := stateMatchingIso_low (P := P) (k := k) w p q r h
    rw [e]
    exact circle_inv w p q r true h₁.symm _ b τ

private theorem cube_entry (w p q r : Bool) (x y : SweepResolution)
    {a c : (signedWord (P := P) (k := k) w p q r).complex.X.ι}
    (ha : a = sweepResolutionIndex w p q r x) (hc : c = sweepResolutionIndex w p q r y)
    (hX : ((signedWord (P := P) (k := k) w p q r).complex.X.X a).E = Arcs)
    (hY : ((signedWord (P := P) (k := k) w p q r).complex.X.X c).E = Arcs) (σ τ : Arcs → Bool) :
    ((signedWord (P := P) (k := k) w p q r).complex.d a c).val
        (σ ∘ Equiv.cast hX) (τ ∘ Equiv.cast hY) =
      signedCubeMatrix (P := P) (k := k) w p q r
        (sweepResolutionBits p q r x) (sweepResolutionBits p q r y) σ τ := by
  subst ha
  subst hc
  rfl

omit [Invertible (2 : R)] in
private theorem sum_chi {ι : Type} [Fintype ι] (f g : Bool → R) (u v : Bool → ι)
    (M : ι → ι → R) :
    ∑ σ : ι, ∑ τ : ι, (∑ s, f s * Web.chi (σ = u s)) * (M σ τ * ∑ t, g t * Web.chi (τ = v t)) =
      ∑ s, ∑ t, f s * (M (u s) (v t) * g t) := by
  classical
  have h (F : ι → R) (a : ι) : ∑ σ, Web.chi (σ = a) * F σ = F a := by
    rw [Finset.sum_eq_single a]
    · rw [Web.chi_pos rfl, one_mul]
    · intro σ _ hσ
      rw [Web.chi_neg hσ, zero_mul]
    · simp
  have hr (σ : ι) : ∑ τ, M σ τ * ∑ t, g t * Web.chi (τ = v t) = ∑ t, M σ (v t) * g t := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← h (fun τ => M σ τ * g t)]
    exact Finset.sum_congr rfl fun τ _ => by ring
  simp only [← Finset.mul_sum, hr]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Eq.trans ?_ (h (fun σ => f s * ∑ t, M σ (v t) * g t) (u s))
  exact Finset.sum_congr rfl fun σ _ => by ring

private theorem matchingDifferential_sum (w p q r : Bool) (i j : ResolvedState)
    (b : SweepResolution) :
    (matchingDifferential (P := P) (k := k) w p q r i j).val (bit b) (bit b) =
      ∑ s : Bool, ∑ t : Bool, inclusionFactor P i.val.shift s *
        (signedCubeMatrix (P := P) (k := k) w p q r
          (sweepResolutionBits p q r i.val.resolution) (sweepResolutionBits p q r j.val.resolution)
          (colour w i.val.resolution b s) (colour w j.val.resolution b t) *
            projectionFactor P j.val.shift t) := by
  rw [matchingDifferential_eq, signedDelooped_d_apply]
  simp only [Category.assoc]
  rw [← Category.assoc, comp_comp_val (state_obj w p q r i) (state_obj w p q r j)]
  simp only [state_inclusion, state_projection,
    cube_entry w p q r _ _ (stateIndex_first w p q r i) (stateIndex_first w p q r j)]
  exact sum_chi _ _ _ _ _

private theorem no_edge (signs x : SweepResolution) :
    labels.filter (isEdge signs x x) = [] := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  obtain ⟨⟨d, e⟩, f⟩ := signs
  decide +revert

/-- Each entry of the differential of the signed RIII cube in the matching basis is the sum of
its saddles, composed with the cup or cap at a split circle (MWW lines 624–667). -/
theorem matchingDifferential_apply (w p q r : Bool) (i j : ResolvedState) (b : SweepResolution) :
    (matchingDifferential (P := P) (k := k) w p q r i j).val (bit b) (bit b) =
      differentialValue P w ((p, q), r) i.val j.val b := by
  rw [matchingDifferential_sum]
  simp only [signedCubeMatrix_colour]
  obtain ⟨⟨x, sx⟩, hx⟩ := i
  obtain ⟨⟨y, sy⟩, hy⟩ := j
  have circ {z : SweepResolution} {c : CircleShift} (hz : (⟨z, c⟩ : State) ∈ states)
      (hc : c ≠ .ordinary) : z = circleResolution := by
    cases c
    · exact (hc rfl).elim
    · exact high_mem z hz
    · exact low_mem z hz
  by_cases h₁ : sx = .ordinary <;> by_cases h₂ : sy = .ordinary
  · subst h₁ h₂
    simp [differentialValue, edgeValue, inclusionFactor, projectionFactor, saddleValue,
      ordinary_mem y hy, List.sum_map_mul_right]
  · subst h₁
    cases circ hy h₂
    cases sy
    · exact (h₂ rfl).elim
    all_goals
      simp [differentialValue, edgeValue, inclusionFactor, projectionFactor, saddleValue,
        List.sum_map_mul_right, List.sum_map_add, add_comm]
  · subst h₂
    cases circ hx h₁
    cases sx
    · exact (h₁ rfl).elim
    all_goals
      simp [differentialValue, edgeValue, inclusionFactor, projectionFactor, saddleValue,
        ordinary_mem y hy, List.sum_map_mul_left, List.sum_map_add, add_comm, mul_comm]
  · cases circ hx h₁
    cases circ hy h₂
    simp [differentialValue, no_edge]

/-- In units of the common quantum unit, the entries of the differential of the signed RIII cube
are the Gaussian integer coefficients `differential` (MWW lines 624–667). -/
theorem matchingDifferential_eq_coefficient (w p q r : Bool) (i j : ResolvedState)
    (b : SweepResolution) :
    (matchingDifferential (P := P) (k := k) w p q r i j).val (bit b) (bit b) =
      pigmentHom P (differential w ((p, q), r) i.val j.val b) *
        (quantumUnit P : R) ^ (Int.toNat (1 + j.val.shift.degree - i.val.shift.degree)) :=
  (matchingDifferential_apply w p q r i j b).trans (differentialWeight_eq P w _ _ _ b)

end ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients
