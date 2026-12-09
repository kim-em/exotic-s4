module

public import ExoticS4.Lib.Gluing.SweepAlgebra.MixedProjector
public import ExoticS4.Lib.Gluing.SweepAlgebra.WeightChange
public import ExoticS4.Lib.Gluing.SweepAlgebra.ParallelPassage
public import ExoticS4.Lib.Gluing.SweepAlgebra.SignedBend
public import ExoticS4.Lib.Gl2.Tangle.CxCone
public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut
public import ExoticS4.Lib.Gl2.Tangle.Movie.ZeroHom

/-!
# Algebraic mixed-diagram digon projectors, triangle splittings, and red-move compatibilities

This file formalizes the algebraic half of Paper F Sections 4.1–4.2 (F l.2273–2392):

1. **Digon idempotent projectors and delooping biproduct (F l.2275–2330):**
   For any sphere normalization `cup * dot * cap = 1`, `digonProjPos` and `digonProjNeg` form a
   complete orthogonal pair of idempotents on `X.circleObject`, independent of the normalization,
   yielding an explicit biproduct splitting in `Mat_ (FoamCat P k C)` and in `Cx (FoamCat P k C)`.

2. **Tensor placement, subdivision, `WebRecut`, `reglue`, `reindex`, and `DiagramContext`
   (F l.2280–2335):**
   The digon projectors commute with arbitrary foams in a disjoint tensor factor, with every finite
   arc recut `WebRecut` (and with subdividing the digon circle itself), with `reglue` and `reindex`,
   and extend through any one-hole `DiagramContext` to split
   `(H.plug (.flat X.circleObject)).complex`.

3. **Exact triangles and mapping cones (F l.2280–2330):**
   Any chain map `φ : K ⟶ L` in `Cx A` commuting with splittings of `K` and `L` splits as a direct
   sum `φ₊ ⊕ φ₋`, and its mapping cone `Cx.cone φ` splits functorially as `Cx.cone φ₊ ⊕ Cx.cone φ₋`
   compatibly with all three morphisms of the cone triangle, preserving contractibility and homotopy
   equivalence in each summand.

4. **Red crossing, reconnection, and orientation-reversal compatibilities (F l.2371–2392):**
   The digon projectors commute with the parallel crossing differentials, perturbations, and
   regular/cleared passages (`ParallelCurvature`, `ParallelPassage`), transform cleanly under
   duality and negative-transpose reflection (`Dual`, `SignedBend`) by exchanging the two shifted
   summands and negating the digon sign involution, satisfy the commuting two-digon and
   Frobenius merge-unit reconnection relations, and transfer red homology lifts uniquely under
   `[Invertible (2 : k)]` (`WeightChange`).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ## Section 1: Digon idempotent projectors and biproduct splitting (F l.2275–2330) -/

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory CategoryTheory.Limits
open scoped Web

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {C D : Type}

/-- Normalized undotted cup inclusion into the bare-circle digon (F l.2275–2281). -/
def digonInclPos (X : FoamCat P k C) (cup : k) : X.shiftBy 1 ⟶ X.circleObject :=
  cup • X.circleCup

/-- Normalized dotted cap projection out of the bare-circle digon (F l.2275–2281). -/
def digonProjMapPos (X : FoamCat P k C) (dot cap : k) : X.circleObject ⟶ X.shiftBy 1 :=
  (dot * cap) • X.circleDotCap

/-- Normalized dotted cup inclusion into the bare-circle digon (F l.2275–2281). -/
def digonInclNeg (X : FoamCat P k C) (cup dot : k) : X.shiftBy (-1) ⟶ X.circleObject :=
  (cup * dot) • X.circleDotCup

/-- Normalized undotted cap projection out of the bare-circle digon (F l.2275–2281). -/
def digonProjMapNeg (X : FoamCat P k C) (cap : k) : X.circleObject ⟶ X.shiftBy (-1) :=
  cap • X.circleCap

/-- Positive-shift digon projector for an arbitrary sphere normalization (F l.2275–2329). -/
def digonProjPos (X : FoamCat P k C) (cup dot cap : k) : X.circleObject ⟶ X.circleObject :=
  digonProjMapPos X dot cap ≫ digonInclPos X cup

/-- Negative-shift digon projector for an arbitrary sphere normalization (F l.2275–2329). -/
def digonProjNeg (X : FoamCat P k C) (cup dot cap : k) : X.circleObject ⟶ X.circleObject :=
  digonProjMapNeg X cap ≫ digonInclNeg X cup dot

/-- The sign involution `p₊ - p₋` associated to the two digon summands. -/
def digonSignInvolution (X : FoamCat P k C) (cup dot cap : k) :
    X.circleObject ⟶ X.circleObject :=
  digonProjPos X cup dot cap - digonProjNeg X cup dot cap

theorem digonProjPos_eq_canonical (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    digonProjPos X cup dot cap = X.circleDotCap ≫ X.circleCup :=
  (circle_projectors_of_sphere X cup dot cap sphere).1

theorem digonProjNeg_eq_canonical (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    digonProjNeg X cup dot cap = X.circleCap ≫ X.circleDotCup :=
  (circle_projectors_of_sphere X cup dot cap sphere).2

/-- Both digon projectors are independent of the choice of normalized sphere factors
(F l.2275–2281, 2319–2329). -/
theorem digonProj_indep (X : FoamCat P k C) (cup₁ dot₁ cap₁ cup₂ dot₂ cap₂ : k)
    (h₁ : cup₁ * dot₁ * cap₁ = 1) (h₂ : cup₂ * dot₂ * cap₂ = 1) :
    digonProjPos X cup₁ dot₁ cap₁ = digonProjPos X cup₂ dot₂ cap₂ ∧
      digonProjNeg X cup₁ dot₁ cap₁ = digonProjNeg X cup₂ dot₂ cap₂ :=
  ⟨(digonProjPos_eq_canonical X cup₁ dot₁ cap₁ h₁).trans
      (digonProjPos_eq_canonical X cup₂ dot₂ cap₂ h₂).symm,
    (digonProjNeg_eq_canonical X cup₁ dot₁ cap₁ h₁).trans
      (digonProjNeg_eq_canonical X cup₂ dot₂ cap₂ h₂).symm⟩

theorem digonInclPos_projMapPos (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    digonInclPos X cup ≫ digonProjMapPos X dot cap = 𝟙 (X.shiftBy 1) := by
  simp only [digonInclPos, digonProjMapPos, Linear.smul_comp, Linear.comp_smul, smul_smul,
    circleCup_dotCap, mul_comm (dot * cap) cup, ← mul_assoc, sphere, one_smul]

theorem digonInclNeg_projMapNeg (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    digonInclNeg X cup dot ≫ digonProjMapNeg X cap = 𝟙 (X.shiftBy (-1)) := by
  simp only [digonInclNeg, digonProjMapNeg, Linear.smul_comp, Linear.comp_smul, smul_smul,
    circleDotCup_cap, mul_comm cap (cup * dot), sphere, one_smul]

theorem digonInclPos_projMapNeg (X : FoamCat P k C) (cup cap : k) :
    digonInclPos X cup ≫ digonProjMapNeg X cap = 0 := by
  simp only [digonInclPos, digonProjMapNeg, Linear.smul_comp, Linear.comp_smul,
    circleCup_cap, smul_zero]

theorem digonInclNeg_projMapPos (X : FoamCat P k C) (cup dot cap : k) :
    digonInclNeg X cup dot ≫ digonProjMapPos X dot cap = 0 := by
  simp only [digonInclNeg, digonProjMapPos, Linear.smul_comp, Linear.comp_smul,
    circleDotCup_dotCap, smul_zero]

/-- The positive digon projector is idempotent (F l.2275–2330). -/
theorem digonProjPos_idem (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    digonProjPos X cup dot cap ≫ digonProjPos X cup dot cap = digonProjPos X cup dot cap := by
  calc
    _ = digonProjMapPos X dot cap ≫ (digonInclPos X cup ≫ digonProjMapPos X dot cap) ≫
        digonInclPos X cup := by simp only [digonProjPos, Category.assoc]
    _ = digonProjPos X cup dot cap := by
      rw [digonInclPos_projMapPos X cup dot cap sphere, Category.id_comp]; rfl

/-- The negative digon projector is idempotent (F l.2275–2330). -/
theorem digonProjNeg_idem (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    digonProjNeg X cup dot cap ≫ digonProjNeg X cup dot cap = digonProjNeg X cup dot cap := by
  calc
    _ = digonProjMapNeg X cap ≫ (digonInclNeg X cup dot ≫ digonProjMapNeg X cap) ≫
        digonInclNeg X cup dot := by simp only [digonProjNeg, Category.assoc]
    _ = digonProjNeg X cup dot cap := by
      rw [digonInclNeg_projMapNeg X cup dot cap sphere, Category.id_comp]; rfl

/-- The two digon projectors are mutually orthogonal (F l.2275–2330). -/
theorem digonProjPos_neg (X : FoamCat P k C) (cup dot cap : k) :
    digonProjPos X cup dot cap ≫ digonProjNeg X cup dot cap = 0 := by
  calc
    _ = digonProjMapPos X dot cap ≫ (digonInclPos X cup ≫ digonProjMapNeg X cap) ≫
        digonInclNeg X cup dot := by simp only [digonProjPos, digonProjNeg, Category.assoc]
    _ = 0 := by rw [digonInclPos_projMapNeg, zero_comp, comp_zero]

theorem digonProjNeg_pos (X : FoamCat P k C) (cup dot cap : k) :
    digonProjNeg X cup dot cap ≫ digonProjPos X cup dot cap = 0 := by
  calc
    _ = digonProjMapNeg X cap ≫ (digonInclNeg X cup dot ≫ digonProjMapPos X dot cap) ≫
        digonInclPos X cup := by simp only [digonProjPos, digonProjNeg, Category.assoc]
    _ = 0 := by rw [digonInclNeg_projMapPos, zero_comp, comp_zero]

/-- The two digon projectors sum to the identity cylinder (F l.2275–2330). -/
theorem digonProjPos_add_neg (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    digonProjPos X cup dot cap + digonProjNeg X cup dot cap = 𝟙 X.circleObject := by
  rw [digonProjPos_eq_canonical X cup dot cap sphere,
    digonProjNeg_eq_canonical X cup dot cap sphere]
  exact circle_resolution X

/-- The sign involution `p₊ - p₋` squares to the identity and recovers both projectors
when `2` is invertible in `k`. -/
theorem digonSignInvolution_sq (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    digonSignInvolution X cup dot cap ≫ digonSignInvolution X cup dot cap = 𝟙 X.circleObject := by
  simp only [digonSignInvolution, Preadditive.sub_comp, Preadditive.comp_sub,
    digonProjPos_idem X cup dot cap sphere, digonProjNeg_idem X cup dot cap sphere,
    digonProjPos_neg, digonProjNeg_pos, sub_zero, zero_sub, sub_neg_eq_add,
    digonProjPos_add_neg X cup dot cap sphere]

theorem digonProj_of_involution [Invertible (2 : k)] (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    digonProjPos X cup dot cap =
        ⅟(2 : k) • (𝟙 X.circleObject + digonSignInvolution X cup dot cap) ∧
      digonProjNeg X cup dot cap =
        ⅟(2 : k) • (𝟙 X.circleObject - digonSignInvolution X cup dot cap) := by
  have hsum := digonProjPos_add_neg X cup dot cap sphere
  have h2 : ∀ f : X.circleObject ⟶ X.circleObject, ⅟(2 : k) • (f + f) = f := fun f => by
    rw [← two_smul k f, smul_smul, invOf_mul_self, one_smul]
  constructor
  · rw [← hsum, digonSignInvolution]
    have heq : digonProjPos X cup dot cap + digonProjNeg X cup dot cap +
        (digonProjPos X cup dot cap - digonProjNeg X cup dot cap) =
        digonProjPos X cup dot cap + digonProjPos X cup dot cap := by abel
    rw [heq, h2]
  · rw [← hsum, digonSignInvolution]
    have heq : digonProjPos X cup dot cap + digonProjNeg X cup dot cap -
        (digonProjPos X cup dot cap - digonProjNeg X cup dot cap) =
        digonProjNeg X cup dot cap + digonProjNeg X cup dot cap := by abel
    rw [heq, h2]

/-- The bare-circle digon `X.circleObject` is an explicit binary biproduct bicone of
`X.shiftBy 1` and `X.shiftBy (-1)` in `FoamCat P k C` for every sphere normalization
`cup * dot * cap = 1` (F l.2275–2330). -/
def digonBicone (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    BinaryBicone (X.shiftBy 1) (X.shiftBy (-1)) where
  pt := X.circleObject
  fst := digonProjMapPos X dot cap
  snd := digonProjMapNeg X cap
  inl := digonInclPos X cup
  inr := digonInclNeg X cup dot
  inl_fst := digonInclPos_projMapPos X cup dot cap sphere
  inl_snd := digonInclPos_projMapNeg X cup cap
  inr_fst := digonInclNeg_projMapPos X cup dot cap
  inr_snd := digonInclNeg_projMapNeg X cup dot cap sphere

/-- The bare-circle digon bicone is a categorical binary biproduct in `FoamCat P k C`
(F l.2275–2330). -/
def digonBiconeIsBilimit (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    (digonBicone X cup dot cap sphere).IsBilimit :=
  isBinaryBilimitOfTotal (digonBicone X cup dot cap sphere)
    (digonProjPos_add_neg X cup dot cap sphere)

/-- Delooping isomorphism in `Mat_ (FoamCat P k C)` for arbitrary sphere normalization
`cup * dot * cap = 1` (F l.2275–2330). -/
def digonDeloopingIso (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    (Mat_.embedding (FoamCat P k C)).obj X.circleObject ≅ X.circlePair where
  hom := fun _ b => match b with
    | false => digonProjMapPos X dot cap
    | true => digonProjMapNeg X cap
  inv := fun b _ => match b with
    | false => digonInclPos X cup
    | true => digonInclNeg X cup dot
  hom_inv_id := by
    refine Mat_.hom_ext _ _ fun (a b : PUnit) => ?_
    cases a; cases b
    simp only [Mat_.comp_apply, Mat_.id_apply_self, circlePair, Fintype.sum_bool, add_comm]
    exact digonProjPos_add_neg X cup dot cap sphere
  inv_hom_id := by
    refine Mat_.hom_ext _ _ fun (a b : Bool) => ?_
    cases a <;> cases b <;>
      simp [Mat_.comp_apply, circlePair, digonInclPos_projMapPos X cup dot cap sphere,
        digonInclNeg_projMapNeg X cup dot cap sphere, digonInclPos_projMapNeg,
        digonInclNeg_projMapPos] <;> rfl

/-- The two bicone projections recover `digonProjPos` and `digonProjNeg`. -/
theorem digonBicone_projectors (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    (digonBicone X cup dot cap sphere).fst ≫ (digonBicone X cup dot cap sphere).inl =
      digonProjPos X cup dot cap ∧
    (digonBicone X cup dot cap sphere).snd ≫ (digonBicone X cup dot cap sphere).inr =
      digonProjNeg X cup dot cap :=
  ⟨rfl, rfl⟩

/-! ## Section 2: Tensor placement, subdivision, `WebRecut`, `reglue`, and `reindex` -/

/-- Digon projectors commute with an arbitrary foam placed in a disjoint left tensor factor
(F l.2280–2335). -/
theorem tensor_comm_digonProjRight {A B : FoamCat P k D} (f : A ⟶ B)
    (X : FoamCat P k C) (cup dot cap : k) :
    tensor.map f (𝟙 X.circleObject) ≫ tensor.map (𝟙 B) (digonProjPos X cup dot cap) =
      tensor.map (𝟙 A) (digonProjPos X cup dot cap) ≫ tensor.map f (𝟙 X.circleObject) ∧
    tensor.map f (𝟙 X.circleObject) ≫ tensor.map (𝟙 B) (digonProjNeg X cup dot cap) =
      tensor.map (𝟙 A) (digonProjNeg X cup dot cap) ≫ tensor.map f (𝟙 X.circleObject) := by
  simp only [← Pairing.map_comp, Category.comp_id, Category.id_comp, and_self]

/-- Digon projectors commute with an arbitrary foam placed in a disjoint right tensor factor
(F l.2280–2335). -/
theorem tensor_comm_digonProjLeft {A B : FoamCat P k D} (f : A ⟶ B)
    (X : FoamCat P k C) (cup dot cap : k) :
    tensor.map (𝟙 X.circleObject) f ≫ tensor.map (digonProjPos X cup dot cap) (𝟙 B) =
      tensor.map (digonProjPos X cup dot cap) (𝟙 A) ≫ tensor.map (𝟙 X.circleObject) f ∧
    tensor.map (𝟙 X.circleObject) f ≫ tensor.map (digonProjNeg X cup dot cap) (𝟙 B) =
      tensor.map (digonProjNeg X cup dot cap) (𝟙 A) ≫ tensor.map (𝟙 X.circleObject) f := by
  simp only [← Pairing.map_comp, Category.comp_id, Category.id_comp, and_self]

/-- `reglue` commutes strictly with `circleObject` on objects. -/
theorem reglue_circleObject (θ : Equiv.Perm C) (X : FoamCat P k C) :
    (reglue θ).obj X.circleObject = ((reglue θ).obj X).circleObject := by
  change (⟨Option X.E, X.web.addCircle.reglue θ, X.shift⟩ : FoamCat P k C) =
    ⟨Option X.E, (X.web.reglue θ).addCircle, X.shift⟩
  congr 1
  refine Web.ext (Equiv.ext fun p => ?_) rfl
  cases p with
  | none =>
    have hnot : (none : Option X.E) ∉ Set.range X.web.addCircle.out := by
      rintro ⟨c, hc⟩
      exact Option.some_ne_none (X.web.out c) hc
    rw [Web.reglue_next_of_notMem _ _ hnot]
    rfl
  | some p =>
    by_cases hp : p ∈ Set.range X.web.out
    · obtain ⟨c, rfl⟩ := hp
      have h1 : X.web.addCircle.out c = some (X.web.out c) := rfl
      rw [← h1, Web.reglue_next_out]
      exact congrArg some (Web.reglue_next_out X.web θ c).symm
    · have hnot : some p ∉ Set.range X.web.addCircle.out := by
        rintro ⟨c, hc⟩; exact hp ⟨c, Option.some_injective _ hc⟩
      rw [Web.reglue_next_of_notMem _ _ hnot, Web.addCircle_next_some,
        Web.addCircle_next_some, Web.reglue_next_of_notMem _ _ hp]

omit [Invertible (2 : R)] in
private theorem reglue_birthMat {E : Type} (θ : Equiv.Perm C) (W : Web C E) :
    (W.reglue θ).birthMat P = W.birthMat P := by
  ext σ τ
  simp only [Web.birthMat, Web.reglue_adm]

omit [Invertible (2 : R)] in
private theorem reglue_deathMat {E : Type} (θ : Equiv.Perm C) (W : Web C E) :
    (W.reglue θ).deathMat P = W.deathMat P := by
  ext τ σ
  simp only [Web.deathMat, Web.reglue_adm]

private theorem reglue_addCircle_dotMat {E : Type} [Fintype E]
    (θ : Equiv.Perm C) (W : Web C E) :
    (W.reglue θ).addCircle.dotMat P none = W.addCircle.dotMat P none := by
  classical
  ext σ τ
  by_cases h : σ = τ <;> simp [Web.dotMat, h, Web.addCircle_adm, Web.reglue_adm]

/-- `reglue` preserves both digon projectors on the nose in matrix coordinates (F l.2280–2335). -/
theorem reglue_digonProj_val (θ : Equiv.Perm C) (X : FoamCat P k C) (cup dot cap : k) :
    ((reglue θ).map (digonProjPos X cup dot cap)).val =
      (digonProjPos ((reglue θ).obj X) cup dot cap).val ∧
    ((reglue θ).map (digonProjNeg X cup dot cap)).val =
      (digonProjNeg ((reglue θ).obj X) cup dot cap).val := by
  constructor
  · change ((dot * cap) • (X.web.addCircle.dotMat P none ⬝ X.web.deathMat P)) ⬝
        (cup • X.web.birthMat P) =
      ((dot * cap) • ((X.web.reglue θ).addCircle.dotMat P none ⬝ (X.web.reglue θ).deathMat P)) ⬝
        (cup • (X.web.reglue θ).birthMat P)
    rw [reglue_birthMat, reglue_deathMat, reglue_addCircle_dotMat]
  · change (cap • X.web.deathMat P) ⬝
        ((cup * dot) • (X.web.birthMat P ⬝ X.web.addCircle.dotMat P none)) =
      (cap • (X.web.reglue θ).deathMat P) ⬝
        ((cup * dot) • ((X.web.reglue θ).birthMat P ⬝ (X.web.reglue θ).addCircle.dotMat P none))
    rw [reglue_birthMat, reglue_deathMat, reglue_addCircle_dotMat]

/-- `reindex` commutes definitionally with `circleObject`. -/
theorem reindex_circleObject (f : D ↪ C) (X : FoamCat P k C) :
    (reindex f).obj X.circleObject = ((reindex f).obj X).circleObject := rfl

omit [Invertible (2 : R)] in
private theorem reindex_proj_mul_birthMat {E : Type} [Fintype E] [DecidableEq E]
    (f : D ↪ C) (W : Web C E) :
    (W.reindex f).proj ⬝ W.birthMat P = (W.reindex f).birthMat P := by
  ext σ τ
  simp only [Web.proj, Matrix.diagonal_mul, Web.birthMat, ← mul_assoc, Web.chi_mul_chi]
  congr 1
  exact Web.chi_congr ⟨fun ⟨h₁, _, h₃⟩ => ⟨h₁, h₃⟩,
    fun ⟨h₁, h₃⟩ => ⟨h₁, ((Web.reindex_adm f).1 h₁).1, h₃⟩⟩

omit [Invertible (2 : R)] in
private theorem reindex_proj_mul_deathMat {E : Type} [Fintype E] [DecidableEq E]
    (f : D ↪ C) (W : Web C E) :
    (W.reindex f).addCircle.proj ⬝ W.deathMat P = (W.reindex f).deathMat P := by
  ext τ σ
  simp only [Web.proj, Matrix.diagonal_mul, Web.deathMat, ← mul_assoc, Web.chi_mul_chi]
  congr 1
  have hadm : (W.reindex f).addCircle.Adm τ ↔ (W.reindex f).Adm (τ ∘ some) :=
    Web.addCircle_adm
  refine Web.chi_congr ⟨fun ⟨h₁, _, h₃⟩ => ⟨h₃ ▸ hadm.1 h₁, h₃⟩, fun ⟨h₁, h₃⟩ => ?_⟩
  exact ⟨hadm.2 (h₃.symm ▸ h₁), ((Web.reindex_adm f).1 h₁).1, h₃⟩

private theorem reindex_proj_mul_dotMat {E : Type} [Fintype E] [DecidableEq E]
    (f : D ↪ C) (W : Web C E) :
    (W.reindex f).addCircle.proj ⬝ W.addCircle.dotMat P none =
      (W.reindex f).addCircle.dotMat P none := by
  ext σ τ
  by_cases h : σ = τ
  · subst h
    simp only [Web.proj, Web.dotMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      ← mul_assoc, Web.chi_mul_chi]
    congr 1
    exact Web.chi_congr ⟨fun ⟨h₁, _⟩ => h₁, fun h₁ =>
      ⟨h₁, Web.addCircle_adm.2 (((Web.reindex_adm f).1 (Web.addCircle_adm.1 h₁)).1)⟩⟩
  · simp [Web.proj, Web.dotMat, h]

/-- `reindex` preserves all four delooping maps and both digon projectors strictly
(F l.2280–2335). -/
theorem reindex_digonMaps (f : D ↪ C) (X : FoamCat P k C) :
    (reindex f).map X.circleCup = ((reindex f).obj X).circleCup ∧
      (reindex f).map X.circleDotCup = ((reindex f).obj X).circleDotCup ∧
      (reindex f).map X.circleCap = ((reindex f).obj X).circleCap ∧
      (reindex f).map X.circleDotCap = ((reindex f).obj X).circleDotCap := by
  refine ⟨hom_ext (reindex_proj_mul_birthMat f X.web), ?_,
    hom_ext (reindex_proj_mul_deathMat f X.web), ?_⟩
  · apply hom_ext
    change (X.web.reindex f).proj ⬝ (X.web.birthMat P ⬝ X.web.addCircle.dotMat P none) =
      (X.web.reindex f).birthMat P ⬝ (X.web.reindex f).addCircle.dotMat P none
    rw [← Matrix.mul_assoc, reindex_proj_mul_birthMat,
      ← (Web.supported_birthMat P (X.web.reindex f)).mul_proj, Matrix.mul_assoc,
      reindex_proj_mul_dotMat (W := X.web),
      (Web.supported_birthMat P (X.web.reindex f)).mul_proj]
  · apply hom_ext
    change (X.web.reindex f).addCircle.proj ⬝ (X.web.addCircle.dotMat P none ⬝ X.web.deathMat P) =
      (X.web.reindex f).addCircle.dotMat P none ⬝ (X.web.reindex f).deathMat P
    rw [← Matrix.mul_assoc, reindex_proj_mul_dotMat (W := X.web),
      ← (Web.supported_dotMat P (X.web.reindex f).addCircle none).mul_proj, Matrix.mul_assoc,
      reindex_proj_mul_deathMat (W := X.web),
      (Web.supported_dotMat P (X.web.reindex f).addCircle none).mul_proj]

theorem reindex_digonProj (f : D ↪ C) (X : FoamCat P k C) (cup dot cap : k) :
    (reindex f).map (digonProjPos X cup dot cap) = digonProjPos ((reindex f).obj X) cup dot cap ∧
    (reindex f).map (digonProjNeg X cup dot cap) =
      digonProjNeg ((reindex f).obj X) cup dot cap := by
  obtain ⟨hcup, hdcup, hcap, hdcap⟩ := reindex_digonMaps f X
  constructor
  · simp only [digonProjPos, digonProjMapPos, digonInclPos, Functor.map_comp]
    apply hom_ext
    simp only [comp_val]
    have h1 : ((reindex f).map ((dot * cap) • X.circleDotCap)).val =
        ((dot * cap) • ((reindex f).obj X).circleDotCap).val := by
      change (X.web.addCircle.reindex f).proj ⬝ ((dot * cap) • X.circleDotCap.val) =
        (dot * cap) • ((reindex f).obj X).circleDotCap.val
      rw [Matrix.mul_smul, ← congrArg Subtype.val hdcap]; rfl
    have h2 : ((reindex f).map (cup • X.circleCup)).val =
        (cup • ((reindex f).obj X).circleCup).val := by
      change (X.web.reindex f).proj ⬝ (cup • X.circleCup.val) =
        cup • ((reindex f).obj X).circleCup.val
      rw [Matrix.mul_smul, ← congrArg Subtype.val hcup]; rfl
    rw [h1, h2]
  · simp only [digonProjNeg, digonProjMapNeg, digonInclNeg, Functor.map_comp]
    apply hom_ext
    simp only [comp_val]
    have h1 : ((reindex f).map (cap • X.circleCap)).val =
        (cap • ((reindex f).obj X).circleCap).val := by
      change (X.web.addCircle.reindex f).proj ⬝ (cap • X.circleCap.val) =
        cap • ((reindex f).obj X).circleCap.val
      rw [Matrix.mul_smul, ← congrArg Subtype.val hcap]; rfl
    have h2 : ((reindex f).map ((cup * dot) • X.circleDotCup)).val =
        ((cup * dot) • ((reindex f).obj X).circleDotCup).val := by
      change (X.web.reindex f).proj ⬝ ((cup * dot) • X.circleDotCup.val) =
        (cup * dot) • ((reindex f).obj X).circleDotCup.val
      rw [Matrix.mul_smul, ← congrArg Subtype.val hdcup]; rfl
    rw [h1, h2]

/-! ### Arc subdivision and `WebRecut` compatibility -/

/-- Swap the two `Option` layers: `none ↔ some none`, fixing `some (some x)`. -/
def swapOptionLayer (E : Type) : Option (Option E) ≃ Option (Option E) where
  toFun
    | none => some none
    | some none => none
    | some (some x) => some (some x)
  invFun
    | none => some none
    | some none => none
    | some (some x) => some (some x)
  left_inv := by rintro (_ | _ | x) <;> rfl
  right_inv := by rintro (_ | _ | x) <;> rfl

private theorem comp_eqToIso_val {E₀ : Type} [Fintype E₀] [DecidableEq E₀]
    {W₁ W₂ : Web C E₀} {s : ℤ} {A : FoamCat P k C}
    (f : A ⟶ (⟨E₀, W₁, s⟩ : FoamCat P k C)) (hW : W₁ = W₂) :
    (f ≫ (eqToIso (congrArg (fun W => (⟨E₀, W, s⟩ : FoamCat P k C)) hW)).hom).val = f.val := by
  cases hW
  exact congrArg Subtype.val (Category.comp_id f)

private theorem eqToIso_inv_comp_val {E₀ : Type} [Fintype E₀] [DecidableEq E₀]
    {W₁ W₂ : Web C E₀} {s : ℤ} {B : FoamCat P k C}
    (f : (⟨E₀, W₁, s⟩ : FoamCat P k C) ⟶ B) (hW : W₁ = W₂) :
    ((eqToIso (congrArg (fun W => (⟨E₀, W, s⟩ : FoamCat P k C)) hW)).inv ≫ f).val = f.val := by
  cases hW
  exact congrArg Subtype.val (Category.id_comp f)

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
theorem relabel_circleWeb_eq (X : FoamCat P k C) {E' : Type} (e : X.E ≃ E') :
    X.web.addCircle.relabel (Equiv.optionCongr e) = (X.web.relabel e).addCircle := by
  refine Web.ext (Equiv.ext fun p => ?_) rfl
  cases p <;> rfl

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Relabeling commutes with `circleObject`. -/
theorem relabel_circleObject_eq (X : FoamCat P k C) {E' : Type}
    [Fintype E'] [DecidableEq E'] (e : X.E ≃ E') :
    X.circleObject.relabel (Equiv.optionCongr e) = (X.relabel e).circleObject :=
  congrArg (fun W => (⟨Option E', W, X.shift⟩ : FoamCat P k C)) (relabel_circleWeb_eq X e)

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
theorem subdivide_circleWeb_eq (X : FoamCat P k C) (a : X.E) :
    (X.web.addCircle.subdivide (some a)).relabel (swapOptionLayer X.E) =
      (X.web.subdivide a).addCircle := by
  refine Web.ext (Equiv.ext fun p => ?_) rfl
  rcases p with _ | _ | x
  · rfl
  · simp only [Web.relabel_next, Web.subdivide, Web.surgery_next, Web.addCircle_next_none,
      swapOptionLayer, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.swap_apply_right]
    rfl
  · simp only [Web.relabel_next, Web.subdivide, Web.surgery_next, Web.addCircle_next_some,
      swapOptionLayer, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    by_cases hxa : X.web.next x = a
    · simp [hxa]
    · simp [hxa, Equiv.swap_apply_def]

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Subdividing an arc commutes with `circleObject` up to `swapOptionLayer`. -/
theorem subdivide_circleObject_eq (X : FoamCat P k C) (a : X.E) :
    (X.circleObject.subdivide (some a)).relabel (swapOptionLayer X.E) =
      (X.subdivide a).circleObject :=
  congrArg (fun W => (⟨Option (Option X.E), W, X.shift⟩ : FoamCat P k C))
    (subdivide_circleWeb_eq X a)

/-- Lift any finite presentation recut `WebRecut X Y` to a recut between `X.circleObject`
and `Y.circleObject` (F l.2280–2330). -/
def WebRecut.circleRecut {X Y : FoamCat P k C} :
    WebRecut X Y → WebRecut X.circleObject Y.circleObject
  | .identity X => .identity X.circleObject
  | .identify h => .identify (congrArg circleObject h)
  | @WebRecut.relabel _ _ _ _ _ X E' instF instD e =>
    (WebRecut.relabel X.circleObject (E := Option E') (Equiv.optionCongr e)).then
      (WebRecut.identify (relabel_circleObject_eq X e))
  | .subdivide X a =>
    (WebRecut.subdivide X.circleObject (some a)).then
      ((WebRecut.relabel (X.circleObject.subdivide (some a)) (swapOptionLayer X.E)).then
        (WebRecut.identify (subdivide_circleObject_eq X a)))
  | .offset n r => .offset n r.circleRecut
  | .reverse r => .reverse r.circleRecut
  | .then r s => .then r.circleRecut s.circleRecut

private theorem relabel_circleCup_comm (X : FoamCat P k C) {E' : Type}
    [Fintype E'] [DecidableEq E'] (e : X.E ≃ E') :
    (shiftFunctor P k C 1).map (X.relabelIso e).hom ≫ (X.relabel e).circleCup =
      X.circleCup ≫ (WebRecut.relabel X e).circleRecut.iso.hom := by
  apply hom_ext
  have hL : ((shiftFunctor P k C 1).map (X.relabelIso e).hom ≫ (X.relabel e).circleCup).val =
      X.web.relabelMat e ⬝ (X.web.relabel e).birthMat P := rfl
  have hR : (X.circleCup ≫ (WebRecut.relabel X e).circleRecut.iso.hom).val =
      X.web.birthMat P ⬝ X.web.addCircle.relabelMat (Equiv.optionCongr e) := by
    have hcomp : ((WebRecut.relabel X e).circleRecut.iso.hom).val =
        X.web.addCircle.relabelMat (Equiv.optionCongr e) :=
      comp_eqToIso_val (X.circleObject.relabelIso (Equiv.optionCongr e)).hom
        (relabel_circleWeb_eq X e)
    exact congrArg (X.web.birthMat P ⬝ ·) hcomp
  rw [hL, hR]
  ext σ τ
  rw [Web.mul_relabelMat_apply]
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ e.symm)]
  · by_cases hσ : X.web.Adm σ
    · have hτ : (τ ∘ Equiv.optionCongr e) ∘ some = σ ↔ τ ∘ some = σ ∘ e.symm := by
        constructor <;> intro h <;> funext x
        · simpa using congrFun h (e.symm x)
        · simpa using congrFun h (e x)
      have hself : (σ ∘ e.symm) ∘ e = σ := by funext x; simp
      simp only [Web.relabelMat, Web.birthMat, Web.relabel_adm, Web.addCircle_adm,
        Function.comp_apply, Equiv.optionCongr_apply, Option.map_none]
      by_cases heq : τ ∘ some = σ ∘ e.symm
      · simp [hσ, hself, heq, hτ.2 heq, Web.chi_pos]
      · have hne : ¬ (τ ∘ Equiv.optionCongr e) ∘ some = σ := fun h => heq (hτ.1 h)
        simp [heq, hne, Web.chi_neg]
    · have hσ' : ¬ X.web.Adm ((σ ∘ e.symm) ∘ e) := by simpa [Function.comp_def] using hσ
      simp [Web.relabelMat, Web.birthMat, Web.relabel_adm, hσ, hσ', Web.chi_neg]
  · intro b _ hb
    simp [Web.relabelMat, ← e.eq_comp_symm b σ, hb, Web.chi_neg]
  · simp

omit [CommRing k] [Algebra k R] in
private theorem relabel_circleDot_comm (X : FoamCat P k C) {E' : Type}
    [Fintype E'] [DecidableEq E'] (e : X.E ≃ E') :
    X.web.addCircle.dotMat P none ⬝ X.web.addCircle.relabelMat (Equiv.optionCongr e) =
      X.web.addCircle.relabelMat (Equiv.optionCongr e) ⬝
        (X.web.relabel e).addCircle.dotMat P none := by
  ext σ τ
  rw [Web.dotMat, Web.dotMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : X.web.addCircle.Adm σ ∧ τ ∘ Equiv.optionCongr e = σ
  · have hτ : (X.web.relabel e).addCircle.Adm τ := by
      rw [Web.addCircle_adm, Web.relabel_adm]
      have h1 := Web.addCircle_adm.1 h.1
      have h2 : (τ ∘ some) ∘ e = σ ∘ some := by
        funext x; exact congrFun h.2 (some x)
      rwa [h2]
    have hnone : τ none = σ none := congrFun h.2 none
    simp only [Web.relabelMat, Web.chi_pos h, Web.chi_pos h.1, Web.chi_pos hτ,
      one_mul, mul_one, Pigments.dot, hnone]
  · simp [Web.relabelMat, Web.chi_neg h]

private theorem extend_some {E : Type} (b : Bool) (σ : E → Bool) (x : E) :
    Web.extend b σ (some x) = σ x :=
  congrFun (Web.extend_comp_some b σ) x

private theorem subdivide_circleCup_comm (X : FoamCat P k C) (a : X.E) :
    (shiftFunctor P k C 1).map (X.subdivisionIso a).hom ≫ (X.subdivide a).circleCup =
      X.circleCup ≫ (WebRecut.subdivide X a).circleRecut.iso.hom := by
  apply hom_ext
  have hL : ((shiftFunctor P k C 1).map (X.subdivisionIso a).hom ≫ (X.subdivide a).circleCup).val =
      X.web.insertMat a ⬝ (X.web.subdivide a).birthMat P := rfl
  have hR : (X.circleCup ≫ (WebRecut.subdivide X a).circleRecut.iso.hom).val =
      X.web.birthMat P ⬝ (X.web.addCircle.insertMat (some a) ⬝
        (X.web.addCircle.subdivide (some a)).relabelMat (swapOptionLayer X.E)) := by
    have hcomp : (((X.circleObject.subdivide (some a)).relabelIso (swapOptionLayer X.E)).hom ≫
        (eqToIso (subdivide_circleObject_eq X a)).hom).val =
        (X.web.addCircle.subdivide (some a)).relabelMat (swapOptionLayer X.E) :=
      comp_eqToIso_val ((X.circleObject.subdivide (some a)).relabelIso (swapOptionLayer X.E)).hom
        (subdivide_circleWeb_eq X a)
    exact congrArg (X.web.birthMat P ⬝ ·)
      (congrArg (X.web.addCircle.insertMat (some a) ⬝ ·) hcomp)
  rw [hL, hR]
  ext σ τ
  rw [Web.insertMat_mul_apply, ← Matrix.mul_assoc, Web.mul_relabelMat_apply]
  have hRHS : (X.web.birthMat P ⬝ X.web.addCircle.insertMat (some a)) σ
      (τ ∘ swapOptionLayer X.E) =
      Web.chi (X.web.Adm σ ∧ τ ∘ some = Web.extend (σ a) σ) *
        (((P.r (τ none))⁻¹ : Rˣ) : R) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Web.extend (τ none) σ)]
    · have heq : (τ ∘ swapOptionLayer X.E =
          Web.extend (σ a) (Web.extend (τ none) σ)) ↔ τ ∘ some = Web.extend (σ a) σ := by
        constructor <;> intro h
        · funext x
          cases x with
          | none => simpa [swapOptionLayer] using congrFun h none
          | some y =>
            simpa [swapOptionLayer, extend_some] using congrFun h (some (some y))
        · funext x
          rcases x with _ | _ | y
          · simpa [swapOptionLayer] using congrFun h none
          · simp [swapOptionLayer, extend_some]
          · simpa [swapOptionLayer, extend_some] using congrFun h (some y)
      by_cases hσ : X.web.Adm σ
      · by_cases hτ : τ ∘ some = Web.extend (σ a) σ
        · have h1 := heq.2 hτ
          simp [Web.birthMat, Web.insertMat, Web.addCircle_adm, extend_some,
            hσ, hτ, h1, Web.chi_pos]
        · have hne : ¬ (τ ∘ swapOptionLayer X.E = Web.extend (σ a) (Web.extend (τ none) σ)) :=
            fun h => hτ (heq.1 h)
          simp [Web.birthMat, Web.insertMat, Web.addCircle_adm, extend_some,
            hσ, hτ, hne, Web.chi_neg]
      · simp [Web.birthMat, Web.insertMat, Web.addCircle_adm, hσ, Web.chi_neg]
    · intro b _ hb
      by_cases hb1 : b ∘ some = σ
      · have hne : b none ≠ τ none := fun h0 => hb (by
          funext x; cases x with | none => exact h0 | some y => exact congrFun hb1 y)
        have hne2 : τ ∘ swapOptionLayer X.E ≠ Web.extend (b (some a)) b := fun h =>
          hne (by simpa [swapOptionLayer, extend_some] using (congrFun h (some none)).symm)
        simp [Web.insertMat, hne2, Web.chi_neg]
      · simp [Web.birthMat, hb1, Web.chi_neg]
    · simp
  rw [hRHS]
  by_cases hσ : X.web.Adm σ
  · by_cases hτ : τ ∘ some = Web.extend (σ a) σ
    · have hadm1 : (X.web.subdivide a).Adm (Web.extend (σ a) σ) :=
        (Web.subdivide_adm X.web a _).2 ⟨hσ, rfl⟩
      have hadm2 : (X.web.addCircle.subdivide (some a)).Adm (τ ∘ swapOptionLayer X.E) := by
        rw [Web.subdivide_adm, Web.addCircle_adm]
        refine ⟨?_, ?_⟩
        · have hcomp : ((τ ∘ swapOptionLayer X.E) ∘ some) ∘ some = σ := by
            funext x; simpa [swapOptionLayer, extend_some] using congrFun hτ (some x)
          rwa [hcomp]
        · have h0 : τ (some none) = σ a := by simpa using congrFun hτ none
          have ha : τ (some (some a)) = σ a := by simpa [extend_some] using congrFun hτ (some a)
          exact h0.trans ha.symm
      simp [Web.birthMat, hσ, hτ, hadm1, hadm2, Web.chi_pos]
    · simp [Web.birthMat, hσ, hτ, Web.chi_neg]
  · simp [Web.birthMat, hσ, Web.chi_neg]

omit [CommRing k] [Algebra k R] in
private theorem subdivide_circleDot_comm (X : FoamCat P k C) (a : X.E) :
    X.web.addCircle.dotMat P none ⬝
        (X.web.addCircle.insertMat (some a) ⬝
          (X.web.addCircle.subdivide (some a)).relabelMat (swapOptionLayer X.E)) =
      (X.web.addCircle.insertMat (some a) ⬝
        (X.web.addCircle.subdivide (some a)).relabelMat (swapOptionLayer X.E)) ⬝
        (X.web.subdivide a).addCircle.dotMat P none := by
  ext σ τ
  rw [Web.dotMat, Web.dotMat, Matrix.diagonal_mul, Matrix.mul_diagonal, Web.mul_relabelMat_apply]
  by_cases h : X.web.addCircle.Adm σ ∧
      τ ∘ swapOptionLayer X.E = Web.extend (σ (some a)) σ
  · have hnone : τ none = σ none := by
      simpa [swapOptionLayer, extend_some] using congrFun h.2 (some none)
    have hτ : (X.web.subdivide a).addCircle.Adm τ := by
      rw [Web.addCircle_adm, Web.subdivide_adm]
      have h1 : (τ ∘ some) ∘ some = σ ∘ some := by
        funext x; simpa [swapOptionLayer, extend_some] using congrFun h.2 (some (some x))
      have h2 : τ (some none) = σ (some a) := by
        simpa [swapOptionLayer] using congrFun h.2 none
      have h3 : τ (some (some a)) = σ (some a) := congrFun h1 a
      exact ⟨h1.symm ▸ Web.addCircle_adm.1 h.1, h2.trans h3.symm⟩
    have hadm : (X.web.addCircle.subdivide (some a)).Adm (τ ∘ swapOptionLayer X.E) := by
      rw [h.2, Web.subdivide_adm]
      exact ⟨h.1, rfl⟩
    simp only [Web.insertMat, Web.chi_pos h, Web.chi_pos h.1, Web.chi_pos hτ,
      Web.chi_pos hadm, one_mul, mul_one, Pigments.dot, hnone]
  · simp [Web.insertMat, Web.chi_neg h]

private theorem circleRecut_dot_val {X Y : FoamCat P k C} (r : WebRecut X Y) :
    X.web.addCircle.dotMat P none ⬝ r.circleRecut.iso.hom.val =
      r.circleRecut.iso.hom.val ⬝ Y.web.addCircle.dotMat P none := by
  induction r with
  | identity X =>
    change X.web.addCircle.dotMat P none ⬝ X.web.addCircle.proj =
      X.web.addCircle.proj ⬝ X.web.addCircle.dotMat P none
    rw [(Web.supported_dotMat P X.web.addCircle none).mul_proj,
      (Web.supported_dotMat P X.web.addCircle none).proj_mul]
  | @identify U _ h =>
    subst h
    simp only [WebRecut.circleRecut, WebRecut.iso, eqToIso_refl, Iso.refl_hom]
    change U.web.addCircle.dotMat P none ⬝ U.web.addCircle.proj =
      U.web.addCircle.proj ⬝ U.web.addCircle.dotMat P none
    rw [(Web.supported_dotMat P U.web.addCircle none).mul_proj,
      (Web.supported_dotMat P U.web.addCircle none).proj_mul]
  | relabel X e =>
    have hval : (WebRecut.relabel X e).circleRecut.iso.hom.val =
        X.web.addCircle.relabelMat (Equiv.optionCongr e) :=
      comp_eqToIso_val (X.circleObject.relabelIso (Equiv.optionCongr e)).hom
        (relabel_circleWeb_eq X e)
    rw [hval]
    exact relabel_circleDot_comm X e
  | subdivide X a =>
    have hcomp : (((X.circleObject.subdivide (some a)).relabelIso (swapOptionLayer X.E)).hom ≫
        (eqToIso (subdivide_circleObject_eq X a)).hom).val =
        (X.web.addCircle.subdivide (some a)).relabelMat (swapOptionLayer X.E) :=
      comp_eqToIso_val ((X.circleObject.subdivide (some a)).relabelIso (swapOptionLayer X.E)).hom
        (subdivide_circleWeb_eq X a)
    have hval : (WebRecut.subdivide X a).circleRecut.iso.hom.val =
        X.web.addCircle.insertMat (some a) ⬝
          (X.web.addCircle.subdivide (some a)).relabelMat (swapOptionLayer X.E) :=
      congrArg (X.web.addCircle.insertMat (some a) ⬝ ·) hcomp
    rw [hval]
    exact subdivide_circleDot_comm X a
  | offset n _ ih => exact ih
  | @reverse U V r ih =>
    have h1 := congrArg (fun M => r.circleRecut.iso.inv.val ⬝ M ⬝ r.circleRecut.iso.inv.val) ih
    have hinvL : r.circleRecut.iso.inv.val ⬝ r.circleRecut.iso.hom.val = V.web.addCircle.proj :=
      congrArg Subtype.val r.circleRecut.iso.inv_hom_id
    have hinvR : r.circleRecut.iso.hom.val ⬝ r.circleRecut.iso.inv.val = U.web.addCircle.proj :=
      congrArg Subtype.val r.circleRecut.iso.hom_inv_id
    simp only [Matrix.mul_assoc] at h1
    rw [← Matrix.mul_assoc r.circleRecut.iso.inv.val r.circleRecut.iso.hom.val, hinvL,
      ← Matrix.mul_assoc V.web.addCircle.proj,
      (Web.supported_dotMat P V.web.addCircle none).proj_mul] at h1
    rw [hinvR, (Web.supported_dotMat P U.web.addCircle none).mul_proj] at h1
    exact h1.symm
  | «then» r s ihr ihs =>
    change _ ⬝ (r.circleRecut.iso.hom.val ⬝ s.circleRecut.iso.hom.val) =
      (r.circleRecut.iso.hom.val ⬝ s.circleRecut.iso.hom.val) ⬝ _
    rw [← Matrix.mul_assoc, ihr, Matrix.mul_assoc, ihs, ← Matrix.mul_assoc]

/-- Every finite arc recut `WebRecut X Y` commutes with the undotted cup map. -/
theorem WebRecut.circleCup_comm {X Y : FoamCat P k C} (r : WebRecut X Y) :
    (shiftFunctor P k C 1).map r.iso.hom ≫ Y.circleCup =
      X.circleCup ≫ r.circleRecut.iso.hom := by
  induction r with
  | identity X => simp [circleRecut]
  | identify h =>
    subst h
    simp [circleRecut, WebRecut.iso]
  | relabel X e => exact relabel_circleCup_comm X e
  | subdivide X a => exact subdivide_circleCup_comm X a
  | offset n r ih =>
    apply hom_ext
    have h := congrArg Subtype.val ih
    exact h
  | reverse r ih =>
    have h := congrArg (fun f =>
      (shiftFunctor P k C 1).map r.iso.inv ≫ f ≫ r.circleRecut.iso.inv) ih
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      Iso.hom_inv_id, Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h.symm
  | «then» r s ihr ihs =>
    simp only [iso_then, circleRecut, Iso.trans_hom, Functor.map_comp, Category.assoc]
    rw [ihs, ← Category.assoc, ihr, Category.assoc]

private theorem circleRecut_iso_transpose {X Y : FoamCat P k C} (r : WebRecut X Y) :
    r.iso.hom.val.transpose = r.iso.inv.val ∧
      r.circleRecut.iso.hom.val.transpose = r.circleRecut.iso.inv.val := by
  have hmain : ∀ {U V : FoamCat P k C} (t : WebRecut U V),
      t.iso.hom.val.transpose = t.iso.inv.val := by
    intro U V t
    induction t with
    | identity => exact Matrix.diagonal_transpose _
    | identify h => subst h; exact Matrix.diagonal_transpose _
    | relabel => rfl
    | subdivide => rfl
    | offset n _ ih => exact ih
    | reverse _ ih =>
      exact (congrArg Matrix.transpose ih).symm.trans (Matrix.transpose_transpose _)
    | «then» _ _ ih1 ih2 =>
      change (_ ⬝ _).transpose = _ ⬝ _
      rw [Matrix.transpose_mul, ih1, ih2]
  exact ⟨hmain r, hmain r.circleRecut⟩

/-- Every finite arc recut `WebRecut X Y` commutes with `circleCup`, `circleDotCup`,
`circleCap`, and `circleDotCap` (F l.2280–2335). -/
theorem WebRecut.circleMaps_comm {X Y : FoamCat P k C} (r : WebRecut X Y) :
    ((shiftFunctor P k C 1).map r.iso.hom ≫ Y.circleCup =
      X.circleCup ≫ r.circleRecut.iso.hom) ∧
    ((shiftFunctor P k C (-1)).map r.iso.hom ≫ Y.circleDotCup =
      X.circleDotCup ≫ r.circleRecut.iso.hom) ∧
    (r.circleRecut.iso.hom ≫ Y.circleCap =
      X.circleCap ≫ (shiftFunctor P k C (-1)).map r.iso.hom) ∧
    (r.circleRecut.iso.hom ≫ Y.circleDotCap =
      X.circleDotCap ≫ (shiftFunctor P k C 1).map r.iso.hom) := by
  have hcup := r.circleCup_comm
  have hdot := circleRecut_dot_val r
  have hcupVal : r.iso.hom.val ⬝ Y.web.birthMat P =
      X.web.birthMat P ⬝ r.circleRecut.iso.hom.val := congrArg Subtype.val hcup
  have hdcup : (shiftFunctor P k C (-1)).map r.iso.hom ≫ Y.circleDotCup =
      X.circleDotCup ≫ r.circleRecut.iso.hom := by
    apply hom_ext
    change r.iso.hom.val ⬝ (Y.web.birthMat P ⬝ Y.web.addCircle.dotMat P none) =
      (X.web.birthMat P ⬝ X.web.addCircle.dotMat P none) ⬝ r.circleRecut.iso.hom.val
    rw [← Matrix.mul_assoc, hcupVal, Matrix.mul_assoc, ← hdot, ← Matrix.mul_assoc]
  have hcap : r.circleRecut.iso.hom ≫ Y.circleCap =
      X.circleCap ≫ (shiftFunctor P k C (-1)).map r.iso.hom := by
    have htr := congrArg Matrix.transpose (congrArg Subtype.val r.reverse.circleCup_comm)
    obtain ⟨h1, h2⟩ := circleRecut_iso_transpose r.reverse
    have htr' : (r.iso.inv.val ⬝ X.web.birthMat P).transpose =
        (Y.web.birthMat P ⬝ r.circleRecut.iso.inv.val).transpose := htr
    simp only [Matrix.transpose_mul, Web.transpose_birthMat] at htr'
    have hi1 : r.iso.inv.val.transpose = r.iso.hom.val := h1
    have hi2 : r.circleRecut.iso.inv.val.transpose = r.circleRecut.iso.hom.val := h2
    rw [hi1, hi2] at htr'
    exact hom_ext htr'.symm
  have hcapVal : r.circleRecut.iso.hom.val ⬝ Y.web.deathMat P =
      X.web.deathMat P ⬝ r.iso.hom.val := congrArg Subtype.val hcap
  have hdcap : r.circleRecut.iso.hom ≫ Y.circleDotCap =
      X.circleDotCap ≫ (shiftFunctor P k C 1).map r.iso.hom := by
    apply hom_ext
    change r.circleRecut.iso.hom.val ⬝ (Y.web.addCircle.dotMat P none ⬝ Y.web.deathMat P) =
      (X.web.addCircle.dotMat P none ⬝ X.web.deathMat P) ⬝ r.iso.hom.val
    rw [← Matrix.mul_assoc, ← hdot, Matrix.mul_assoc, hcapVal, ← Matrix.mul_assoc]
  exact ⟨hcup, hdcup, hcap, hdcap⟩

/-- Every finite arc subdivision / relabeling recut `WebRecut X Y` strictly intertwines
both digon projectors (F l.2280–2335). -/
theorem WebRecut.comm_digonProj {X Y : FoamCat P k C} (r : WebRecut X Y) (cup dot cap : k) :
    r.circleRecut.iso.hom ≫ digonProjPos Y cup dot cap =
      digonProjPos X cup dot cap ≫ r.circleRecut.iso.hom ∧
    r.circleRecut.iso.hom ≫ digonProjNeg Y cup dot cap =
      digonProjNeg X cup dot cap ≫ r.circleRecut.iso.hom := by
  obtain ⟨hcup, hdcup, hcap, hdcap⟩ := r.circleMaps_comm
  constructor
  · simp only [digonProjPos, digonProjMapPos, digonInclPos, Linear.comp_smul, Linear.smul_comp]
    rw [← Category.assoc, hdcap, Category.assoc, hcup, ← Category.assoc]
  · simp only [digonProjNeg, digonProjMapNeg, digonInclNeg, Linear.comp_smul, Linear.smul_comp]
    rw [← Category.assoc, hcap, Category.assoc, hdcup, ← Category.assoc]

omit [CommRing k] [Algebra k R] in
/-- Subdividing the digon circle arc `none` itself makes the dot on the new arc `none` equal
to the dot on the original circle arc `some none` (F l.2280–2330). -/
theorem subdivide_circle_dot_eq (X : FoamCat P k C) :
    (X.circleObject.subdivide none).web.dotMat P none =
      (X.circleObject.subdivide none).web.dotMat P (some none) := by
  ext σ τ
  by_cases h : σ = τ
  · subst h
    simp only [Web.dotMat, Matrix.diagonal_apply_eq]
    by_cases hA : (X.circleObject.subdivide none).web.Adm σ
    · have hcol : σ none = σ (some none) := ((Web.subdivide_adm _ none σ).1 hA).2
      simp only [Web.chi_pos hA, one_mul, Pigments.dot, hcol]
    · simp [Web.chi_neg hA]
  · simp [Web.dotMat, h]

/-- Conjugating the digon projectors by `subdivisionIso none` transfers the complete
orthogonal idempotent splitting to the subdivided digon circle (F l.2280–2330). -/
theorem subdivide_circle_digonProj (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    let e := X.circleObject.subdivisionIso none
    let qPos := e.inv ≫ digonProjPos X cup dot cap ≫ e.hom
    let qNeg := e.inv ≫ digonProjNeg X cup dot cap ≫ e.hom
    qPos ≫ qPos = qPos ∧ qNeg ≫ qNeg = qNeg ∧
      qPos ≫ qNeg = 0 ∧ qNeg ≫ qPos = 0 ∧
      qPos + qNeg = 𝟙 (X.circleObject.subdivide none) ∧
      e.hom ≫ qPos = digonProjPos X cup dot cap ≫ e.hom ∧
      e.hom ≫ qNeg = digonProjNeg X cup dot cap ≫ e.hom := by
  intro e qPos qNeg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [qPos, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (digonProjPos X cup dot cap), digonProjPos_idem X cup dot cap sphere]
  · simp only [qNeg, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (digonProjNeg X cup dot cap), digonProjNeg_idem X cup dot cap sphere]
  · simp only [qPos, qNeg, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (digonProjPos X cup dot cap), digonProjPos_neg, zero_comp, comp_zero]
  · simp only [qPos, qNeg, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (digonProjNeg X cup dot cap), digonProjNeg_pos, zero_comp, comp_zero]
  · simp only [qPos, qNeg, ← Preadditive.comp_add, ← Preadditive.add_comp,
      digonProjPos_add_neg X cup dot cap sphere, Category.id_comp, Iso.inv_hom_id]
  · simp only [qPos, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  · simp only [qNeg, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end ExoticS4.Gl2.Tangle.FoamCat

/-! ## Section 3: Complex direct sums, exact triangles, mapping cones, and `DiagramContext`
(F l.2280–2335) -/

namespace ExoticS4.Gl2.Tangle.Cx

open CategoryTheory CategoryTheory.Limits

section DirectSumAndCones

variable {A : Type*} [Category.{0} A] [Preadditive A]

/-- Sum of two chain maps. -/
def addMap {K L : Cx A} (φ ψ : K ⟶ L) : K ⟶ L where
  f := φ.f + ψ.f
  deg := φ.deg.add ψ.deg
  comm := by rw [Preadditive.comp_add, Preadditive.add_comp, φ.comm, ψ.comm]

/-- Negation of a chain map. -/
def negMap {K L : Cx A} (φ : K ⟶ L) : K ⟶ L where
  f := -φ.f
  deg := φ.deg.neg
  comm := by rw [Preadditive.comp_neg, Preadditive.neg_comp, φ.comm]

/-- The zero finite complex (empty index type). -/
def zeroCx : Cx A where
  X := ⟨PEmpty, PEmpty.elim⟩
  deg := PEmpty.elim
  d := 0
  d_deg := IsHomog.zero
  d_comp_d := comp_zero

/-- A finite complex is contractible when its identity chain map is nullhomotopic. -/
def Contractible (K : Cx A) : Prop := Homotopic (𝟙 K) (zeroMap K K)

/-- Underlying finite family of a binary direct sum of complexes. -/
def sumObj (M N : Mat_ A) : Mat_ A :=
  ⟨M.ι ⊕ N.ι, Sum.elim M.X N.X⟩

/-- Matrix-level left inclusion into `sumObj`. -/
def sumMatInl (M N : Mat_ A) : M ⟶ sumObj M N :=
  fun i j => match j with
    | .inl j => (𝟙 M) i j
    | .inr _ => 0

/-- Matrix-level right inclusion into `sumObj`. -/
def sumMatInr (M N : Mat_ A) : N ⟶ sumObj M N :=
  fun i j => match j with
    | .inl _ => 0
    | .inr j => (𝟙 N) i j

/-- Matrix-level left projection out of `sumObj`. -/
def sumMatFst (M N : Mat_ A) : sumObj M N ⟶ M :=
  fun i j => match i with
    | .inl i => (𝟙 M) i j
    | .inr _ => 0

/-- Matrix-level right projection out of `sumObj`. -/
def sumMatSnd (M N : Mat_ A) : sumObj M N ⟶ N :=
  fun i j => match i with
    | .inl _ => 0
    | .inr i => (𝟙 N) i j

theorem sumMatInl_fst (M N : Mat_ A) : sumMatInl M N ≫ sumMatFst M N = 𝟙 M := by
  ext i j
  change (∑ t : M.ι ⊕ N.ι, sumMatInl M N i t ≫ sumMatFst M N t j) = (𝟙 M) i j
  rw [Fintype.sum_sum_type]
  simpa only [sumMatInl, sumMatFst, zero_comp, Finset.sum_const_zero, add_zero, ← Mat_.comp_apply]
    using congrFun (congrFun (Category.id_comp (𝟙 M)) i) j

theorem sumMatInr_snd (M N : Mat_ A) : sumMatInr M N ≫ sumMatSnd M N = 𝟙 N := by
  ext i j
  change (∑ t : M.ι ⊕ N.ι, sumMatInr M N i t ≫ sumMatSnd M N t j) = (𝟙 N) i j
  rw [Fintype.sum_sum_type]
  simpa only [sumMatInr, sumMatSnd, zero_comp, Finset.sum_const_zero, zero_add, ← Mat_.comp_apply]
    using congrFun (congrFun (Category.id_comp (𝟙 N)) i) j

theorem sumMatInl_snd (M N : Mat_ A) : sumMatInl M N ≫ sumMatSnd M N = 0 := by
  ext i j
  change (∑ t : M.ι ⊕ N.ι, sumMatInl M N i t ≫ sumMatSnd M N t j) = 0
  simp only [Fintype.sum_sum_type, sumMatInl, sumMatSnd, zero_comp, comp_zero,
    Finset.sum_const_zero, add_zero]

theorem sumMatInr_fst (M N : Mat_ A) : sumMatInr M N ≫ sumMatFst M N = 0 := by
  ext i j
  change (∑ t : M.ι ⊕ N.ι, sumMatInr M N i t ≫ sumMatFst M N t j) = 0
  simp only [Fintype.sum_sum_type, sumMatInr, sumMatFst, zero_comp, comp_zero,
    Finset.sum_const_zero, add_zero]

theorem sumMat_split (M N : Mat_ A) :
    sumMatFst M N ≫ sumMatInl M N + sumMatSnd M N ≫ sumMatInr M N = 𝟙 (sumObj M N) := by
  classical
  ext i j
  have eM (a b : M.ι) : (𝟙 (sumObj M N)) (.inl a) (.inl b) = (𝟙 M) a b := by
    by_cases h : a = b
    · subst h; simp only [Mat_.id_apply_self, sumObj, Sum.elim_inl]
    · rw [Mat_.id_apply_of_ne _ _ _ (fun e => h (Sum.inl_injective e)),
        Mat_.id_apply_of_ne _ _ _ h]
  have eN (a b : N.ι) : (𝟙 (sumObj M N)) (.inr a) (.inr b) = (𝟙 N) a b := by
    by_cases h : a = b
    · subst h; simp only [Mat_.id_apply_self, sumObj, Sum.elim_inr]
    · rw [Mat_.id_apply_of_ne _ _ _ (fun e => h (Sum.inr_injective e)),
        Mat_.id_apply_of_ne _ _ _ h]
  cases i <;> cases j <;>
    simp only [Mat_.add_apply, Mat_.comp_apply, sumMatFst, sumMatSnd, sumMatInl, sumMatInr,
      zero_comp, comp_zero, Finset.sum_const_zero, zero_add, add_zero, eM, eN] <;>
    first
    | exact congrFun (congrFun (Category.id_comp (𝟙 M)) _) _
    | exact congrFun (congrFun (Category.id_comp (𝟙 N)) _) _
    | symm; apply Mat_.id_apply_of_ne; simp

theorem sumMatInl_deg (K L : Cx A) :
    IsHomog K.deg (Sum.elim K.deg L.deg) 0 (sumMatInl K.X L.X) := by
  intro i j; cases j with
  | inl j => exact IsHomog.id (dM := K.deg) i j
  | inr _ => exact fun h => (h rfl).elim

theorem sumMatInr_deg (K L : Cx A) :
    IsHomog L.deg (Sum.elim K.deg L.deg) 0 (sumMatInr K.X L.X) := by
  intro i j; cases j with
  | inl _ => exact fun h => (h rfl).elim
  | inr j => exact IsHomog.id (dM := L.deg) i j

theorem sumMatFst_deg (K L : Cx A) :
    IsHomog (Sum.elim K.deg L.deg) K.deg 0 (sumMatFst K.X L.X) := by
  intro i j; cases i with
  | inl i => exact IsHomog.id (dM := K.deg) i j
  | inr _ => exact fun h => (h rfl).elim

theorem sumMatSnd_deg (K L : Cx A) :
    IsHomog (Sum.elim K.deg L.deg) L.deg 0 (sumMatSnd K.X L.X) := by
  intro i j; cases i with
  | inl _ => exact fun h => (h rfl).elim
  | inr i => exact IsHomog.id (dM := L.deg) i j

/-- A binary direct sum of two finite complexes, with block-diagonal differential. -/
def directSum (K L : Cx A) : Cx A where
  X := sumObj K.X L.X
  deg := Sum.elim K.deg L.deg
  d := sumMatFst K.X L.X ≫ K.d ≫ sumMatInl K.X L.X +
    sumMatSnd K.X L.X ≫ L.d ≫ sumMatInr K.X L.X
  d_deg :=
    ((sumMatFst_deg K L).comp (K.d_deg.comp (sumMatInl_deg K L))).of_eq (by omega) |>.add
      (((sumMatSnd_deg K L).comp (L.d_deg.comp (sumMatInr_deg K L))).of_eq (by omega))
  d_comp_d := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    simp only [← Category.assoc (sumMatInl K.X L.X), ← Category.assoc (sumMatInr K.X L.X),
      sumMatInl_fst, sumMatInr_snd, sumMatInl_snd, sumMatInr_fst,
      Category.id_comp, zero_comp, comp_zero, add_zero, zero_add]
    rw [← Category.assoc K.d K.d, K.d_comp_d, ← Category.assoc L.d L.d, L.d_comp_d]
    simp only [zero_comp, comp_zero, add_zero]

/-- Left inclusion into a direct sum of complexes. -/
def directSumInl (K L : Cx A) : K ⟶ directSum K L where
  f := sumMatInl K.X L.X
  deg := sumMatInl_deg K L
  comm := by
    change K.d ≫ sumMatInl K.X L.X =
      sumMatInl K.X L.X ≫ (sumMatFst K.X L.X ≫ K.d ≫ sumMatInl K.X L.X +
        sumMatSnd K.X L.X ≫ L.d ≫ sumMatInr K.X L.X)
    simp only [Preadditive.comp_add, ← Category.assoc (sumMatInl K.X L.X),
      sumMatInl_fst, sumMatInl_snd, Category.id_comp, zero_comp, add_zero]

/-- Right inclusion into a direct sum of complexes. -/
def directSumInr (K L : Cx A) : L ⟶ directSum K L where
  f := sumMatInr K.X L.X
  deg := sumMatInr_deg K L
  comm := by
    change L.d ≫ sumMatInr K.X L.X =
      sumMatInr K.X L.X ≫ (sumMatFst K.X L.X ≫ K.d ≫ sumMatInl K.X L.X +
        sumMatSnd K.X L.X ≫ L.d ≫ sumMatInr K.X L.X)
    simp only [Preadditive.comp_add, ← Category.assoc (sumMatInr K.X L.X),
      sumMatInr_fst, sumMatInr_snd, Category.id_comp, zero_comp, zero_add]

/-- Left projection out of a direct sum of complexes. -/
def directSumFst (K L : Cx A) : directSum K L ⟶ K where
  f := sumMatFst K.X L.X
  deg := sumMatFst_deg K L
  comm := by
    change (sumMatFst K.X L.X ≫ K.d ≫ sumMatInl K.X L.X +
        sumMatSnd K.X L.X ≫ L.d ≫ sumMatInr K.X L.X) ≫ sumMatFst K.X L.X =
      sumMatFst K.X L.X ≫ K.d
    simp only [Preadditive.add_comp, Category.assoc, sumMatInl_fst, sumMatInr_fst,
      Category.comp_id, comp_zero, add_zero]

/-- Right projection out of a direct sum of complexes. -/
def directSumSnd (K L : Cx A) : directSum K L ⟶ L where
  f := sumMatSnd K.X L.X
  deg := sumMatSnd_deg K L
  comm := by
    change (sumMatFst K.X L.X ≫ K.d ≫ sumMatInl K.X L.X +
        sumMatSnd K.X L.X ≫ L.d ≫ sumMatInr K.X L.X) ≫ sumMatSnd K.X L.X =
      sumMatSnd K.X L.X ≫ L.d
    simp only [Preadditive.add_comp, Category.assoc, sumMatInl_snd, sumMatInr_snd,
      Category.comp_id, comp_zero, zero_add]

theorem directSumInl_fst (K L : Cx A) : directSumInl K L ≫ directSumFst K L = 𝟙 K :=
  hom_ext (sumMatInl_fst K.X L.X)

theorem directSumInr_snd (K L : Cx A) : directSumInr K L ≫ directSumSnd K L = 𝟙 L :=
  hom_ext (sumMatInr_snd K.X L.X)

theorem directSumInl_snd (K L : Cx A) : directSumInl K L ≫ directSumSnd K L = zeroMap K L :=
  hom_ext (sumMatInl_snd K.X L.X)

theorem directSumInr_fst (K L : Cx A) : directSumInr K L ≫ directSumFst K L = zeroMap L K :=
  hom_ext (sumMatInr_fst K.X L.X)

theorem directSum_split (K L : Cx A) :
    addMap (directSumFst K L ≫ directSumInl K L) (directSumSnd K L ≫ directSumInr K L) =
      𝟙 (directSum K L) :=
  hom_ext (sumMat_split K.X L.X)

/-- Block-diagonal direct sum of two chain maps. -/
def directSumMap {K₁ K₂ L₁ L₂ : Cx A} (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) :
    directSum K₁ K₂ ⟶ directSum L₁ L₂ :=
  addMap (directSumFst K₁ K₂ ≫ f₁ ≫ directSumInl L₁ L₂)
    (directSumSnd K₁ K₂ ≫ f₂ ≫ directSumInr L₁ L₂)

theorem directSumMap_id (K L : Cx A) : directSumMap (𝟙 K) (𝟙 L) = 𝟙 (directSum K L) := by
  simp only [directSumMap, Category.id_comp, directSum_split]

theorem directSumMap_comp {K₁ K₂ L₁ L₂ N₁ N₂ : Cx A}
    (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) (g₁ : L₁ ⟶ N₁) (g₂ : L₂ ⟶ N₂) :
    directSumMap (f₁ ≫ g₁) (f₂ ≫ g₂) = directSumMap f₁ f₂ ≫ directSumMap g₁ g₂ := by
  apply hom_ext
  change (directSumFst K₁ K₂).f ≫ (f₁.f ≫ g₁.f) ≫ (directSumInl N₁ N₂).f +
      (directSumSnd K₁ K₂).f ≫ (f₂.f ≫ g₂.f) ≫ (directSumInr N₁ N₂).f =
    ((directSumFst K₁ K₂).f ≫ f₁.f ≫ (directSumInl L₁ L₂).f +
      (directSumSnd K₁ K₂).f ≫ f₂.f ≫ (directSumInr L₁ L₂).f) ≫
    ((directSumFst L₁ L₂).f ≫ g₁.f ≫ (directSumInl N₁ N₂).f +
      (directSumSnd L₁ L₂).f ≫ g₂.f ≫ (directSumInr N₁ N₂).f)
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  have h1 : (directSumInl L₁ L₂).f ≫ (directSumFst L₁ L₂).f = 𝟙 L₁.X :=
    congrArg Hom.f (directSumInl_fst L₁ L₂)
  have h2 : (directSumInr L₁ L₂).f ≫ (directSumSnd L₁ L₂).f = 𝟙 L₂.X :=
    congrArg Hom.f (directSumInr_snd L₁ L₂)
  have h3 : (directSumInl L₁ L₂).f ≫ (directSumSnd L₁ L₂).f = 0 :=
    congrArg Hom.f (directSumInl_snd L₁ L₂)
  have h4 : (directSumInr L₁ L₂).f ≫ (directSumFst L₁ L₂).f = 0 :=
    congrArg Hom.f (directSumInr_fst L₁ L₂)
  simp only [← Category.assoc (directSumInl L₁ L₂).f, ← Category.assoc (directSumInr L₁ L₂).f,
    h1, h2, h3, h4, Category.id_comp, zero_comp, comp_zero, add_zero, zero_add]

/-- Direct sum of two chain homotopies. -/
theorem directSumMap_homotopic {K₁ K₂ L₁ L₂ : Cx A} {f₁ g₁ : K₁ ⟶ L₁} {f₂ g₂ : K₂ ⟶ L₂}
    (h₁ : Homotopic f₁ g₁) (h₂ : Homotopic f₂ g₂) :
    Homotopic (directSumMap f₁ f₂) (directSumMap g₁ g₂) := by
  obtain ⟨h₁⟩ := h₁
  obtain ⟨h₂⟩ := h₂
  refine ⟨⟨(directSumFst K₁ K₂).f ≫ h₁.h ≫ (directSumInl L₁ L₂).f +
    (directSumSnd K₁ K₂).f ≫ h₂.h ≫ (directSumInr L₁ L₂).f, ?_, ?_⟩⟩
  · exact (((directSumFst K₁ K₂).deg.comp (h₁.deg.comp (directSumInl L₁ L₂).deg)).of_eq
      (by omega)).add
      (((directSumSnd K₁ K₂).deg.comp (h₂.deg.comp (directSumInr L₁ L₂).deg)).of_eq (by omega))
  · simp only [directSumMap, addMap, comp_f, Preadditive.comp_add, Preadditive.add_comp,
      Category.assoc]
    have c1 := (directSumFst K₁ K₂).comm
    have c2 := (directSumSnd K₁ K₂).comm
    have c3 := (directSumInl L₁ L₂).comm
    have c4 := (directSumInr L₁ L₂).comm
    rw [← Category.assoc (directSum K₁ K₂).d (directSumFst K₁ K₂).f, c1,
      ← Category.assoc (directSum K₁ K₂).d (directSumSnd K₁ K₂).f, c2,
      Category.assoc, Category.assoc, ← c3, ← c4]
    rw [h₁.eq, h₂.eq]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    abel

/-- A direct-sum splitting of a finite complex `K` into two summands `KPos` and `KNeg`,
presenting `K` with orthogonal complete projectors `pPos` and `pNeg` (F l.2280–2330). -/
structure Splitting (K KPos KNeg : Cx A) where
  /-- Inclusion of the positive summand into `K`. -/
  inclPos : KPos ⟶ K
  /-- Projection from `K` onto the positive summand. -/
  projPos : K ⟶ KPos
  /-- Inclusion of the negative summand into `K`. -/
  inclNeg : KNeg ⟶ K
  /-- Projection from `K` onto the negative summand. -/
  projNeg : K ⟶ KNeg
  inclPos_projPos : inclPos ≫ projPos = 𝟙 KPos
  inclNeg_projNeg : inclNeg ≫ projNeg = 𝟙 KNeg
  inclPos_projNeg : inclPos ≫ projNeg = zeroMap KPos KNeg
  inclNeg_projPos : inclNeg ≫ projPos = zeroMap KNeg KPos
  resolution : addMap (projPos ≫ inclPos) (projNeg ≫ inclNeg) = 𝟙 K

namespace Splitting

variable {K KPos KNeg L LPos LNeg : Cx A}

/-- The positive idempotent projector induced by a splitting. -/
def pPos (S : Splitting K KPos KNeg) : K ⟶ K := S.projPos ≫ S.inclPos

/-- The negative idempotent projector induced by a splitting. -/
def pNeg (S : Splitting K KPos KNeg) : K ⟶ K := S.projNeg ≫ S.inclNeg

theorem pPos_idem (S : Splitting K KPos KNeg) : S.pPos ≫ S.pPos = S.pPos := by
  simp only [pPos, Category.assoc, ← Category.assoc S.inclPos S.projPos,
    S.inclPos_projPos, Category.id_comp]

theorem pNeg_idem (S : Splitting K KPos KNeg) : S.pNeg ≫ S.pNeg = S.pNeg := by
  simp only [pNeg, Category.assoc, ← Category.assoc S.inclNeg S.projNeg,
    S.inclNeg_projNeg, Category.id_comp]

theorem pPos_pNeg (S : Splitting K KPos KNeg) : S.pPos ≫ S.pNeg = zeroMap K K := by
  apply hom_ext
  calc
    (S.pPos ≫ S.pNeg).f = S.projPos.f ≫ (S.inclPos ≫ S.projNeg).f ≫ S.inclNeg.f := by
      simp only [pPos, pNeg, comp_f, Category.assoc]
    _ = 0 := by rw [S.inclPos_projNeg]; simp [zeroMap]

theorem pNeg_pPos (S : Splitting K KPos KNeg) : S.pNeg ≫ S.pPos = zeroMap K K := by
  apply hom_ext
  calc
    (S.pNeg ≫ S.pPos).f = S.projNeg.f ≫ (S.inclNeg ≫ S.projPos).f ≫ S.inclPos.f := by
      simp only [pPos, pNeg, comp_f, Category.assoc]
    _ = 0 := by rw [S.inclNeg_projPos]; simp [zeroMap]

/-- Canonical isomorphism `K ≅ KPos ⊕ KNeg` induced by a splitting. -/
def iso (S : Splitting K KPos KNeg) : K ≅ directSum KPos KNeg where
  hom := addMap (S.projPos ≫ directSumInl KPos KNeg) (S.projNeg ≫ directSumInr KPos KNeg)
  inv := addMap (directSumFst KPos KNeg ≫ S.inclPos) (directSumSnd KPos KNeg ≫ S.inclNeg)
  hom_inv_id := by
    apply hom_ext
    change (S.projPos.f ≫ (directSumInl KPos KNeg).f + S.projNeg.f ≫ (directSumInr KPos KNeg).f) ≫
      ((directSumFst KPos KNeg).f ≫ S.inclPos.f + (directSumSnd KPos KNeg).f ≫ S.inclNeg.f) = 𝟙 K.X
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    have h1 : (directSumInl KPos KNeg).f ≫ (directSumFst KPos KNeg).f = 𝟙 KPos.X :=
      congrArg Hom.f (directSumInl_fst KPos KNeg)
    have h2 : (directSumInr KPos KNeg).f ≫ (directSumSnd KPos KNeg).f = 𝟙 KNeg.X :=
      congrArg Hom.f (directSumInr_snd KPos KNeg)
    have h3 : (directSumInl KPos KNeg).f ≫ (directSumSnd KPos KNeg).f = 0 :=
      congrArg Hom.f (directSumInl_snd KPos KNeg)
    have h4 : (directSumInr KPos KNeg).f ≫ (directSumFst KPos KNeg).f = 0 :=
      congrArg Hom.f (directSumInr_fst KPos KNeg)
    simp only [← Category.assoc (directSumInl KPos KNeg).f,
      ← Category.assoc (directSumInr KPos KNeg).f, h1, h2, h3, h4, Category.id_comp, zero_comp,
      comp_zero, add_zero, zero_add]
    exact congrArg Hom.f S.resolution
  inv_hom_id := by
    apply hom_ext
    change ((directSumFst KPos KNeg).f ≫ S.inclPos.f + (directSumSnd KPos KNeg).f ≫ S.inclNeg.f) ≫
      (S.projPos.f ≫ (directSumInl KPos KNeg).f + S.projNeg.f ≫ (directSumInr KPos KNeg).f) =
      𝟙 (directSum KPos KNeg).X
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    have h1 : S.inclPos.f ≫ S.projPos.f = 𝟙 KPos.X := congrArg Hom.f S.inclPos_projPos
    have h2 : S.inclNeg.f ≫ S.projNeg.f = 𝟙 KNeg.X := congrArg Hom.f S.inclNeg_projNeg
    have h3 : S.inclPos.f ≫ S.projNeg.f = 0 := congrArg Hom.f S.inclPos_projNeg
    have h4 : S.inclNeg.f ≫ S.projPos.f = 0 := congrArg Hom.f S.inclNeg_projPos
    simp only [← Category.assoc S.inclPos.f, ← Category.assoc S.inclNeg.f,
      h1, h2, h3, h4, Category.id_comp, zero_comp, comp_zero, add_zero, zero_add]
    exact congrArg Hom.f (directSum_split KPos KNeg)

/-- The positive component of a chain map `φ : K ⟶ L` with respect to splittings. -/
def mapPos (SK : Splitting K KPos KNeg) (SL : Splitting L LPos LNeg) (φ : K ⟶ L) :
    KPos ⟶ LPos :=
  SK.inclPos ≫ φ ≫ SL.projPos

/-- The negative component of a chain map `φ : K ⟶ L` with respect to splittings. -/
def mapNeg (SK : Splitting K KPos KNeg) (SL : Splitting L LPos LNeg) (φ : K ⟶ L) :
    KNeg ⟶ LNeg :=
  SK.inclNeg ≫ φ ≫ SL.projNeg

/-- Commuting with `pPos` automatically implies commuting with `pNeg` and vanishing of both
off-diagonal blocks. -/
theorem comm_pNeg_of_comm_pPos (SK : Splitting K KPos KNeg) (SL : Splitting L LPos LNeg)
    (φ : K ⟶ L) (h : SK.pPos ≫ φ = φ ≫ SL.pPos) :
    SK.pNeg ≫ φ = φ ≫ SL.pNeg := by
  apply hom_ext
  change SK.pNeg.f ≫ φ.f = φ.f ≫ SL.pNeg.f
  have hK : SK.pPos.f + SK.pNeg.f = 𝟙 K.X := congrArg Hom.f SK.resolution
  have hL : SL.pPos.f + SL.pNeg.f = 𝟙 L.X := congrArg Hom.f SL.resolution
  have h1 : SK.pPos.f ≫ φ.f + SK.pNeg.f ≫ φ.f = φ.f := by
    rw [← Preadditive.add_comp, hK, Category.id_comp]
  have h2 : φ.f ≫ SL.pPos.f + φ.f ≫ SL.pNeg.f = φ.f := by
    rw [← Preadditive.comp_add, hL, Category.comp_id]
  have h3 : SK.pPos.f ≫ φ.f = φ.f ≫ SL.pPos.f := congrArg Hom.f h
  exact add_left_cancel (h1.trans (h2.symm.trans (by rw [h3])))

/-- Any chain map commuting with the positive projector splits strictly as `mapPos ⊕ mapNeg`
(F l.2280–2330). -/
theorem split_map_comm (SK : Splitting K KPos KNeg) (SL : Splitting L LPos LNeg)
    (φ : K ⟶ L) (h : SK.pPos ≫ φ = φ ≫ SL.pPos) :
    SK.iso.hom ≫ directSumMap (SK.mapPos SL φ) (SK.mapNeg SL φ) = φ ≫ SL.iso.hom := by
  have hneg := comm_pNeg_of_comm_pPos SK SL φ h
  have h1 : SK.projPos.f ≫ (SK.mapPos SL φ).f = φ.f ≫ SL.projPos.f := by
    have hm : SK.projPos ≫ SK.mapPos SL φ = φ ≫ SL.projPos := by
      calc
        _ = (SK.pPos ≫ φ) ≫ SL.projPos := by simp only [mapPos, pPos, Category.assoc]
        _ = (φ ≫ SL.pPos) ≫ SL.projPos := by rw [h]
        _ = φ ≫ SL.projPos ≫ (SL.inclPos ≫ SL.projPos) := by simp only [pPos, Category.assoc]
        _ = φ ≫ SL.projPos := by rw [SL.inclPos_projPos, Category.comp_id]
    exact congrArg Hom.f hm
  have h2 : SK.projNeg.f ≫ (SK.mapNeg SL φ).f = φ.f ≫ SL.projNeg.f := by
    have hm : SK.projNeg ≫ SK.mapNeg SL φ = φ ≫ SL.projNeg := by
      calc
        _ = (SK.pNeg ≫ φ) ≫ SL.projNeg := by simp only [mapNeg, pNeg, Category.assoc]
        _ = (φ ≫ SL.pNeg) ≫ SL.projNeg := by rw [hneg]
        _ = φ ≫ SL.projNeg ≫ (SL.inclNeg ≫ SL.projNeg) := by simp only [pNeg, Category.assoc]
        _ = φ ≫ SL.projNeg := by rw [SL.inclNeg_projNeg, Category.comp_id]
    exact congrArg Hom.f hm
  apply hom_ext
  change (SK.projPos.f ≫ (directSumInl KPos KNeg).f + SK.projNeg.f ≫ (directSumInr KPos KNeg).f) ≫
    ((directSumFst KPos KNeg).f ≫ (SK.mapPos SL φ).f ≫ (directSumInl LPos LNeg).f +
      (directSumSnd KPos KNeg).f ≫ (SK.mapNeg SL φ).f ≫ (directSumInr LPos LNeg).f) =
    φ.f ≫ (SL.projPos.f ≫ (directSumInl LPos LNeg).f + SL.projNeg.f ≫ (directSumInr LPos LNeg).f)
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  have a1 : (directSumInl KPos KNeg).f ≫ (directSumFst KPos KNeg).f = 𝟙 KPos.X :=
    congrArg Hom.f (directSumInl_fst KPos KNeg)
  have a2 : (directSumInr KPos KNeg).f ≫ (directSumSnd KPos KNeg).f = 𝟙 KNeg.X :=
    congrArg Hom.f (directSumInr_snd KPos KNeg)
  have a3 : (directSumInl KPos KNeg).f ≫ (directSumSnd KPos KNeg).f = 0 :=
    congrArg Hom.f (directSumInl_snd KPos KNeg)
  have a4 : (directSumInr KPos KNeg).f ≫ (directSumFst KPos KNeg).f = 0 :=
    congrArg Hom.f (directSumInr_fst KPos KNeg)
  simp only [← Category.assoc (directSumInl KPos KNeg).f,
    ← Category.assoc (directSumInr KPos KNeg).f, a1, a2, a3, a4, Category.id_comp, zero_comp,
    comp_zero, add_zero, zero_add, ← Category.assoc SK.projPos.f, ← Category.assoc SK.projNeg.f]
  rw [h1, h2]
  simp only [Category.assoc]

/-- Shift a splitting by homological shift `n`. -/
def hShift (S : Splitting K KPos KNeg) (n : ℤ) :
    Splitting (K.hShift n) (KPos.hShift n) (KNeg.hShift n) where
  inclPos := ⟨S.inclPos.f, fun i j hij => by
    have h := S.inclPos.deg i j hij; change K.deg j - n = KPos.deg i - n + 0; omega, by
    change ((Int.negOnePow n : ℤ) • KPos.d) ≫ S.inclPos.f =
      S.inclPos.f ≫ ((Int.negOnePow n : ℤ) • K.d)
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, S.inclPos.comm]⟩
  projPos := ⟨S.projPos.f, fun i j hij => by
    have h := S.projPos.deg i j hij; change KPos.deg j - n = K.deg i - n + 0; omega, by
    change ((Int.negOnePow n : ℤ) • K.d) ≫ S.projPos.f =
      S.projPos.f ≫ ((Int.negOnePow n : ℤ) • KPos.d)
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, S.projPos.comm]⟩
  inclNeg := ⟨S.inclNeg.f, fun i j hij => by
    have h := S.inclNeg.deg i j hij; change K.deg j - n = KNeg.deg i - n + 0; omega, by
    change ((Int.negOnePow n : ℤ) • KNeg.d) ≫ S.inclNeg.f =
      S.inclNeg.f ≫ ((Int.negOnePow n : ℤ) • K.d)
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, S.inclNeg.comm]⟩
  projNeg := ⟨S.projNeg.f, fun i j hij => by
    have h := S.projNeg.deg i j hij; change KNeg.deg j - n = K.deg i - n + 0; omega, by
    change ((Int.negOnePow n : ℤ) • K.d) ≫ S.projNeg.f =
      S.projNeg.f ≫ ((Int.negOnePow n : ℤ) • KNeg.d)
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, S.projNeg.comm]⟩
  inclPos_projPos := hom_ext (show S.inclPos.f ≫ S.projPos.f = 𝟙 KPos.X from
    congrArg Hom.f S.inclPos_projPos)
  inclNeg_projNeg := hom_ext (show S.inclNeg.f ≫ S.projNeg.f = 𝟙 KNeg.X from
    congrArg Hom.f S.inclNeg_projNeg)
  inclPos_projNeg := hom_ext (show S.inclPos.f ≫ S.projNeg.f = 0 from
    congrArg Hom.f S.inclPos_projNeg)
  inclNeg_projPos := hom_ext (show S.inclNeg.f ≫ S.projPos.f = 0 from
    congrArg Hom.f S.inclNeg_projPos)
  resolution := hom_ext (show S.projPos.f ≫ S.inclPos.f + S.projNeg.f ≫ S.inclNeg.f = 𝟙 K.X from
    congrArg Hom.f S.resolution)

/-- A split complex is contractible if and only if both summands are contractible
(F l.2280–2330). -/
theorem contractible_iff (S : Splitting K KPos KNeg) :
    Contractible K ↔ Contractible KPos ∧ Contractible KNeg := by
  constructor
  · intro ⟨h⟩
    refine ⟨⟨⟨S.inclPos.f ≫ h.h ≫ S.projPos.f,
      ((S.inclPos.deg.comp (h.deg.comp S.projPos.deg)).of_eq (by omega)), ?_⟩⟩,
      ⟨⟨S.inclNeg.f ≫ h.h ≫ S.projNeg.f,
      ((S.inclNeg.deg.comp (h.deg.comp S.projNeg.deg)).of_eq (by omega)), ?_⟩⟩⟩
    · have heq := congrArg (fun m => S.inclPos.f ≫ m ≫ S.projPos.f) h.eq
      simp only [id_f, zeroMap, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
        Category.id_comp, add_zero] at heq
      rw [← Category.assoc S.inclPos.f K.d, ← S.inclPos.comm, Category.assoc,
        S.projPos.comm] at heq
      have h1 : S.inclPos.f ≫ S.projPos.f = 𝟙 KPos.X := congrArg Hom.f S.inclPos_projPos
      rw [h1] at heq
      simpa only [id_f, zeroMap, add_zero, Category.assoc] using heq
    · have heq := congrArg (fun m => S.inclNeg.f ≫ m ≫ S.projNeg.f) h.eq
      simp only [id_f, zeroMap, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
        Category.id_comp, add_zero] at heq
      rw [← Category.assoc S.inclNeg.f K.d, ← S.inclNeg.comm, Category.assoc,
        S.projNeg.comm] at heq
      have h1 : S.inclNeg.f ≫ S.projNeg.f = 𝟙 KNeg.X := congrArg Hom.f S.inclNeg_projNeg
      rw [h1] at heq
      simpa only [id_f, zeroMap, add_zero, Category.assoc] using heq
  · rintro ⟨⟨h1⟩, ⟨h2⟩⟩
    refine ⟨⟨S.projPos.f ≫ h1.h ≫ S.inclPos.f + S.projNeg.f ≫ h2.h ≫ S.inclNeg.f,
      ((S.projPos.deg.comp (h1.deg.comp S.inclPos.deg)).of_eq (by omega)).add
        ((S.projNeg.deg.comp (h2.deg.comp S.inclNeg.deg)).of_eq (by omega)), ?_⟩⟩
    simp only [id_f, zeroMap, add_zero, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    have hK1 : K.d ≫ S.projPos.f = S.projPos.f ≫ KPos.d := S.projPos.comm
    have hK2 : K.d ≫ S.projNeg.f = S.projNeg.f ≫ KNeg.d := S.projNeg.comm
    have hK3 : KPos.d ≫ S.inclPos.f = S.inclPos.f ≫ K.d := S.inclPos.comm
    have hK4 : KNeg.d ≫ S.inclNeg.f = S.inclNeg.f ≫ K.d := S.inclNeg.comm
    rw [← Category.assoc K.d S.projPos.f, hK1, ← Category.assoc K.d S.projNeg.f, hK2,
      Category.assoc, Category.assoc, ← hK3, ← hK4]
    have e1 : KPos.d ≫ h1.h + h1.h ≫ KPos.d = 𝟙 KPos.X := by
      simpa only [id_f, zeroMap, add_zero] using h1.eq.symm
    have e2 : KNeg.d ≫ h2.h + h2.h ≫ KNeg.d = 𝟙 KNeg.X := by
      simpa only [id_f, zeroMap, add_zero] using h2.eq.symm
    have hsum : S.projPos.f ≫ (KPos.d ≫ h1.h + h1.h ≫ KPos.d) ≫ S.inclPos.f +
        S.projNeg.f ≫ (KNeg.d ≫ h2.h + h2.h ≫ KNeg.d) ≫ S.inclNeg.f = 𝟙 K.X := by
      rw [e1, e2, Category.id_comp, Category.id_comp]
      exact congrArg Hom.f S.resolution
    rw [← hsum]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    abel

end Splitting

/-! ### Functoriality and splitting of mapping cones and exact triangles -/

section ConeMaps

@[instance_reducible]
private def intLinear (A : Type*) [Category.{0} A] [Preadditive A] : Linear ℤ A where
  smul_comp _ _ _ r f g := Preadditive.zsmul_comp f g r
  comp_smul _ _ _ f r g := Preadditive.comp_zsmul f g r

private theorem cone_inclSource_projTarget {K L : Cx A} (φ : K ⟶ L) :
    coneInclSource φ ≫ coneProjTarget φ = 0 := by
  have h1 : coneInclSource φ + coneInclSource φ ≫ coneProjTarget φ ≫ coneInclTarget φ =
      coneInclSource φ := by
    calc coneInclSource φ + coneInclSource φ ≫ coneProjTarget φ ≫ coneInclTarget φ
        = (coneInclSource φ ≫ coneProjSource φ) ≫ coneInclSource φ +
            coneInclSource φ ≫ coneProjTarget φ ≫ coneInclTarget φ := by
          rw [coneInclSource_projSource, Category.id_comp]
      _ = coneInclSource φ ≫ (coneProjSource φ ≫ coneInclSource φ +
            coneProjTarget φ ≫ coneInclTarget φ) := by
          simp only [Preadditive.comp_add, Category.assoc]
      _ = coneInclSource φ := by rw [cone_split, Category.comp_id]
  have h0 : coneInclSource φ ≫ coneProjTarget φ ≫ coneInclTarget φ = 0 :=
    add_left_cancel (h1.trans (add_zero _).symm)
  have h2 := congrArg (· ≫ coneProjTarget φ) h0
  simpa only [Category.assoc, coneInclTarget_projTarget, Category.comp_id, zero_comp] using h2

theorem cone_inclTarget_comm {K L : Cx A} (φ : K ⟶ L) :
    L.d ≫ coneInclTarget φ = coneInclTarget φ ≫ (cone φ).d := by
  let _ : Linear ℤ A := intLinear A
  exact (homDifferential_zero_iff (k := ℤ) (coneInclTarget φ) (coneInclTarget_deg φ)).1
    (coneInclTarget_d (k := ℤ) φ)

theorem cone_projSource_comm {K L : Cx A} (φ : K ⟶ L) :
    (cone φ).d ≫ coneProjSource φ = coneProjSource φ ≫ (K.hShift 1).d := by
  let _ : Linear ℤ A := intLinear A
  exact (homDifferential_zero_iff (k := ℤ) (coneProjSource φ) (coneProjSource_deg φ)).1
    (coneProjSource_d (k := ℤ) φ)

private theorem cone_inclSource_d_eq {K L : Cx A} (φ : K ⟶ L) :
    coneInclSource φ ≫ (cone φ).d =
      (K.hShift 1).d ≫ coneInclSource φ + φ.f ≫ coneInclTarget φ := by
  let _ : Linear ℤ A := intLinear A
  have h := coneInclSource_d (k := ℤ) φ
  rw [homDifferential_apply, matrixSign_of_homog (coneInclSource_deg φ), Int.negOnePow_zero,
    Units.val_one, one_smul] at h
  exact eq_add_of_sub_eq' h

private theorem cone_projTarget_d_eq {K L : Cx A} (φ : K ⟶ L) :
    (cone φ).d ≫ coneProjTarget φ =
      coneProjTarget φ ≫ L.d + coneProjSource φ ≫ φ.f := by
  let _ : Linear ℤ A := intLinear A
  have h := coneProjTarget_d (k := ℤ) φ
  rw [homDifferential_apply, matrixSign_of_homog (coneProjTarget_deg φ), Int.negOnePow_zero,
    Units.val_one, one_smul] at h
  rw [sub_eq_iff_eq_add] at h
  calc (cone φ).d ≫ coneProjTarget φ
      = (-(coneProjSource φ ≫ φ.f) + (cone φ).d ≫ coneProjTarget φ) +
          coneProjSource φ ≫ φ.f := by abel
    _ = coneProjTarget φ ≫ L.d + coneProjSource φ ≫ φ.f := by rw [← h]

/-- The canonical target inclusion `L ⟶ cone φ` of a mapping cone triangle. -/
def coneInr {K L : Cx A} (φ : K ⟶ L) : L ⟶ cone φ where
  f := coneInclTarget φ
  deg := coneInclTarget_deg φ
  comm := cone_inclTarget_comm φ

/-- The canonical shifted-source projection `cone φ ⟶ K.hShift 1` of a mapping cone triangle. -/
def coneFst {K L : Cx A} (φ : K ⟶ L) : cone φ ⟶ K.hShift 1 where
  f := coneProjSource φ
  deg := coneProjSource_deg φ
  comm := cone_projSource_comm φ

/-- Functoriality of `Cx.cone` on a commuting square of chain maps. -/
def coneMap {K K' L L' : Cx A} {φ : K ⟶ L} {φ' : K' ⟶ L'}
    (a : K ⟶ K') (b : L ⟶ L') (hcomm : a ≫ φ' = φ ≫ b) :
    cone φ ⟶ cone φ' where
  f := coneProjSource φ ≫ a.f ≫ coneInclSource φ' +
    coneProjTarget φ ≫ b.f ≫ coneInclTarget φ'
  deg :=
    ((coneProjSource_deg φ).comp ((show IsHomog (K.hShift 1).deg (K'.hShift 1).deg 0 a.f from
      fun i j hij => by have h := a.deg i j hij; change K'.deg j - 1 = K.deg i - 1 + 0; omega).comp
      (coneInclSource_deg φ'))).of_eq (by omega) |>.add
      (((coneProjTarget_deg φ).comp (b.deg.comp (coneInclTarget_deg φ'))).of_eq (by omega))
  comm := by
    have ha : (K.hShift 1).d ≫ a.f = a.f ≫ (K'.hShift 1).d := by
      simp only [hShift, Preadditive.zsmul_comp, Preadditive.comp_zsmul, a.comm]
    calc
      (cone φ).d ≫ (coneProjSource φ ≫ a.f ≫ coneInclSource φ' +
          coneProjTarget φ ≫ b.f ≫ coneInclTarget φ')
        = ((cone φ).d ≫ coneProjSource φ) ≫ a.f ≫ coneInclSource φ' +
            ((cone φ).d ≫ coneProjTarget φ) ≫ b.f ≫ coneInclTarget φ' := by
          simp only [Preadditive.comp_add, Category.assoc]
      _ = (coneProjSource φ ≫ (K.hShift 1).d) ≫ a.f ≫ coneInclSource φ' +
            (coneProjTarget φ ≫ L.d + coneProjSource φ ≫ φ.f) ≫ b.f ≫ coneInclTarget φ' := by
          rw [cone_projSource_comm, cone_projTarget_d_eq]
      _ = coneProjSource φ ≫ ((K.hShift 1).d ≫ a.f) ≫ coneInclSource φ' +
            coneProjTarget φ ≫ (L.d ≫ b.f) ≫ coneInclTarget φ' +
            coneProjSource φ ≫ (φ.f ≫ b.f) ≫ coneInclTarget φ' := by
          simp only [Preadditive.add_comp, Category.assoc, add_assoc]
      _ = coneProjSource φ ≫ a.f ≫ ((K'.hShift 1).d ≫ coneInclSource φ' +
              φ'.f ≫ coneInclTarget φ') +
            coneProjTarget φ ≫ b.f ≫ (L'.d ≫ coneInclTarget φ') := by
          have hcf : a.f ≫ φ'.f = φ.f ≫ b.f := congrArg Hom.f hcomm
          rw [ha, b.comm, ← hcf]
          simp only [Preadditive.comp_add, Category.assoc]
          abel
      _ = (coneProjSource φ ≫ a.f ≫ coneInclSource φ' +
            coneProjTarget φ ≫ b.f ≫ coneInclTarget φ') ≫ (cone φ').d := by
          rw [← cone_inclSource_d_eq, cone_inclTarget_comm]
          simp only [Preadditive.add_comp, Category.assoc]

theorem coneMap_id {K L : Cx A} (φ : K ⟶ L) :
    coneMap (𝟙 K) (𝟙 L) (by simp) = 𝟙 (cone φ) := by
  apply hom_ext
  change coneProjSource φ ≫ 𝟙 K.X ≫ coneInclSource φ +
    coneProjTarget φ ≫ 𝟙 L.X ≫ coneInclTarget φ = 𝟙 (cone φ).X
  simp only [Category.id_comp, cone_split]

theorem coneMap_comp {K K' K'' L L' L'' : Cx A}
    {φ : K ⟶ L} {φ' : K' ⟶ L'} {φ'' : K'' ⟶ L''}
    (a : K ⟶ K') (b : L ⟶ L') (h₁ : a ≫ φ' = φ ≫ b)
    (a' : K' ⟶ K'') (b' : L' ⟶ L'') (h₂ : a' ≫ φ'' = φ' ≫ b') :
    coneMap (a ≫ a') (b ≫ b')
        (by rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]) =
      coneMap a b h₁ ≫ coneMap a' b' h₂ := by
  apply hom_ext
  have h0' := cone_inclSource_projTarget φ'
  change coneProjSource φ ≫ (a.f ≫ a'.f) ≫ coneInclSource φ'' +
      coneProjTarget φ ≫ (b.f ≫ b'.f) ≫ coneInclTarget φ'' =
    (coneProjSource φ ≫ a.f ≫ coneInclSource φ' +
      coneProjTarget φ ≫ b.f ≫ coneInclTarget φ') ≫
    (coneProjSource φ' ≫ a'.f ≫ coneInclSource φ'' +
      coneProjTarget φ' ≫ b'.f ≫ coneInclTarget φ'')
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  simp only [← Category.assoc (coneInclSource φ'), ← Category.assoc (coneInclTarget φ'),
    coneInclSource_projSource, coneInclTarget_projTarget, coneInclTarget_projSource, h0',
    Category.id_comp, zero_comp, comp_zero, add_zero, zero_add]

/-- Any commuting square of chain isomorphisms induces an isomorphism of mapping cones. -/
def coneMapIso {K K' L L' : Cx A} {φ : K ⟶ L} {φ' : K' ⟶ L'}
    (a : K ≅ K') (b : L ≅ L') (hcomm : a.hom ≫ φ' = φ ≫ b.hom) :
    cone φ ≅ cone φ' where
  hom := coneMap a.hom b.hom hcomm
  inv := coneMap a.inv b.inv (by
    calc
      a.inv ≫ φ = a.inv ≫ (φ ≫ b.hom) ≫ b.inv := by simp
      _ = a.inv ≫ (a.hom ≫ φ') ≫ b.inv := by rw [← hcomm]
      _ = φ' ≫ b.inv := by simp)
  hom_inv_id := by
    rw [← coneMap_comp]
    convert coneMap_id φ <;> simp
  inv_hom_id := by
    rw [← coneMap_comp]
    convert coneMap_id φ' <;> simp

/-- Direct-sum splitting of `Cx.cone φ` along splittings `SK` and `SL` whenever `φ` commutes
with the positive projector (F l.2280–2330). -/
def coneSplitting {K KPos KNeg L LPos LNeg : Cx A}
    (SK : Splitting K KPos KNeg) (SL : Splitting L LPos LNeg)
    (φ : K ⟶ L) (hcomm : SK.pPos ≫ φ = φ ≫ SL.pPos) :
    Splitting (cone φ) (cone (SK.mapPos SL φ)) (cone (SK.mapNeg SL φ)) := by
  have hneg := SK.comm_pNeg_of_comm_pPos SL φ hcomm
  have h1 : SK.inclPos ≫ φ = SK.mapPos SL φ ≫ SL.inclPos := by
    calc
      SK.inclPos ≫ φ = (SK.inclPos ≫ SK.pPos) ≫ φ := by
        simp [Splitting.pPos, ← Category.assoc, SK.inclPos_projPos]
      _ = SK.inclPos ≫ φ ≫ SL.pPos := by rw [Category.assoc, hcomm]
      _ = SK.mapPos SL φ ≫ SL.inclPos := by simp [Splitting.mapPos, Splitting.pPos, Category.assoc]
  have h2 : SK.projPos ≫ SK.mapPos SL φ = φ ≫ SL.projPos := by
    calc
      SK.projPos ≫ SK.mapPos SL φ = (SK.pPos ≫ φ) ≫ SL.projPos := by
        simp [Splitting.mapPos, Splitting.pPos, Category.assoc]
      _ = (φ ≫ SL.pPos) ≫ SL.projPos := by rw [hcomm]
      _ = φ ≫ SL.projPos ≫ (SL.inclPos ≫ SL.projPos) := by simp [Splitting.pPos, Category.assoc]
      _ = φ ≫ SL.projPos := by rw [SL.inclPos_projPos, Category.comp_id]
  have h3 : SK.inclNeg ≫ φ = SK.mapNeg SL φ ≫ SL.inclNeg := by
    calc
      SK.inclNeg ≫ φ = (SK.inclNeg ≫ SK.pNeg) ≫ φ := by
        simp [Splitting.pNeg, ← Category.assoc, SK.inclNeg_projNeg]
      _ = SK.inclNeg ≫ φ ≫ SL.pNeg := by rw [Category.assoc, hneg]
      _ = SK.mapNeg SL φ ≫ SL.inclNeg := by simp [Splitting.mapNeg, Splitting.pNeg, Category.assoc]
  have h4 : SK.projNeg ≫ SK.mapNeg SL φ = φ ≫ SL.projNeg := by
    calc
      SK.projNeg ≫ SK.mapNeg SL φ = (SK.pNeg ≫ φ) ≫ SL.projNeg := by
        simp [Splitting.mapNeg, Splitting.pNeg, Category.assoc]
      _ = (φ ≫ SL.pNeg) ≫ SL.projNeg := by rw [hneg]
      _ = φ ≫ SL.projNeg ≫ (SL.inclNeg ≫ SL.projNeg) := by simp [Splitting.pNeg, Category.assoc]
      _ = φ ≫ SL.projNeg := by rw [SL.inclNeg_projNeg, Category.comp_id]
  exact
    { inclPos := coneMap SK.inclPos SL.inclPos h1
      projPos := coneMap SK.projPos SL.projPos h2
      inclNeg := coneMap SK.inclNeg SL.inclNeg h3
      projNeg := coneMap SK.projNeg SL.projNeg h4
      inclPos_projPos := by
        rw [← coneMap_comp]; convert coneMap_id (SK.mapPos SL φ)
        · exact SK.inclPos_projPos
        · exact SL.inclPos_projPos
      inclNeg_projNeg := by
        rw [← coneMap_comp]; convert coneMap_id (SK.mapNeg SL φ)
        · exact SK.inclNeg_projNeg
        · exact SL.inclNeg_projNeg
      inclPos_projNeg := by
        rw [← coneMap_comp]; apply hom_ext
        change coneProjSource _ ≫ (SK.inclPos ≫ SK.projNeg).f ≫ coneInclSource _ +
          coneProjTarget _ ≫ (SL.inclPos ≫ SL.projNeg).f ≫ coneInclTarget _ = 0
        rw [SK.inclPos_projNeg, SL.inclPos_projNeg]
        simp [zeroMap]
      inclNeg_projPos := by
        rw [← coneMap_comp]; apply hom_ext
        change coneProjSource _ ≫ (SK.inclNeg ≫ SK.projPos).f ≫ coneInclSource _ +
          coneProjTarget _ ≫ (SL.inclNeg ≫ SL.projPos).f ≫ coneInclTarget _ = 0
        rw [SK.inclNeg_projPos, SL.inclNeg_projPos]
        simp [zeroMap]
      resolution := by
        apply hom_ext
        have hL : (coneMap SK.projPos SL.projPos h2 ≫
            coneMap SK.inclPos SL.inclPos h1).f =
            coneProjSource φ ≫ SK.pPos.f ≫ coneInclSource φ +
              coneProjTarget φ ≫ SL.pPos.f ≫ coneInclTarget φ := by
          rw [← coneMap_comp]; rfl
        have hR : (coneMap SK.projNeg SL.projNeg h4 ≫
            coneMap SK.inclNeg SL.inclNeg h3).f =
            coneProjSource φ ≫ SK.pNeg.f ≫ coneInclSource φ +
              coneProjTarget φ ≫ SL.pNeg.f ≫ coneInclTarget φ := by
          rw [← coneMap_comp]; rfl
        change _ + _ = 𝟙 (cone φ).X
        rw [hL, hR]
        calc
          _ = coneProjSource φ ≫ (SK.pPos.f + SK.pNeg.f) ≫ coneInclSource φ +
              coneProjTarget φ ≫ (SL.pPos.f + SL.pNeg.f) ≫ coneInclTarget φ := by
            simp only [Preadditive.add_comp, Preadditive.comp_add]; abel
          _ = 𝟙 (cone φ).X := by
            have hK : SK.pPos.f + SK.pNeg.f = 𝟙 K.X := congrArg Hom.f SK.resolution
            have hL : SL.pPos.f + SL.pNeg.f = 𝟙 L.X := congrArg Hom.f SL.resolution
            rw [hK, hL, Category.id_comp, Category.id_comp, cone_split] }

/-- The mapping-cone splitting isomorphism `cone φ ≅ cone φ₊ ⊕ cone φ₋` (F l.2280–2330). -/
def coneSplitIso {K KPos KNeg L LPos LNeg : Cx A}
    (SK : Splitting K KPos KNeg) (SL : Splitting L LPos LNeg)
    (φ : K ⟶ L) (hcomm : SK.pPos ≫ φ = φ ≫ SL.pPos) :
    cone φ ≅ directSum (cone (SK.mapPos SL φ)) (cone (SK.mapNeg SL φ)) :=
  (coneSplitting SK SL φ hcomm).iso

/-- All three legs of the mapping-cone exact triangle `K → L → cone φ → K[1]` commute strictly
with the direct-sum splitting isomorphisms (F l.2280–2330). -/
theorem coneSplitIso_triangle {K KPos KNeg L LPos LNeg : Cx A}
    (SK : Splitting K KPos KNeg) (SL : Splitting L LPos LNeg)
    (φ : K ⟶ L) (hcomm : SK.pPos ≫ φ = φ ≫ SL.pPos) :
    let SC := coneSplitting SK SL φ hcomm
    let φPos := SK.mapPos SL φ
    let φNeg := SK.mapNeg SL φ
    (SK.iso.hom ≫ directSumMap φPos φNeg = φ ≫ SL.iso.hom) ∧
    (SL.iso.hom ≫ directSumMap (coneInr φPos) (coneInr φNeg) =
      coneInr φ ≫ SC.iso.hom) ∧
    (SC.iso.hom ≫ directSumMap (coneFst φPos) (coneFst φNeg) =
      coneFst φ ≫ (SK.hShift 1).iso.hom) := by
  intro SC φPos φNeg
  have hC : (SC.projPos ≫ SC.inclPos).f =
      coneProjSource φ ≫ SK.pPos.f ≫ coneInclSource φ +
        coneProjTarget φ ≫ SL.pPos.f ≫ coneInclTarget φ := by
    dsimp only [SC, coneSplitting]
    rw [← coneMap_comp]; rfl
  refine ⟨SK.split_map_comm SL φ hcomm, ?_, ?_⟩
  · have hInr : SL.pPos ≫ coneInr φ = coneInr φ ≫ SC.pPos := by
      apply hom_ext
      change SL.pPos.f ≫ coneInclTarget φ =
        coneInclTarget φ ≫ (SC.projPos ≫ SC.inclPos).f
      rw [hC, Preadditive.comp_add, ← Category.assoc (coneInclTarget φ),
        ← Category.assoc (coneInclTarget φ), coneInclTarget_projSource,
        coneInclTarget_projTarget, zero_comp, zero_add, Category.id_comp]
    have hp : SL.mapPos SC (coneInr φ) = coneInr φPos := by
      apply hom_ext
      have h1 : SL.inclPos.f ≫ SL.projPos.f = 𝟙 LPos.X := congrArg Hom.f SL.inclPos_projPos
      change SL.inclPos.f ≫ coneInclTarget φ ≫
        (coneProjSource φ ≫ SK.projPos.f ≫ coneInclSource φPos +
          coneProjTarget φ ≫ SL.projPos.f ≫ coneInclTarget φPos) = coneInclTarget φPos
      simp only [Preadditive.comp_add, ← Category.assoc (coneInclTarget φ),
        coneInclTarget_projSource, coneInclTarget_projTarget, zero_comp, zero_add,
        Category.id_comp, ← Category.assoc SL.inclPos.f, h1]
    have hn : SL.mapNeg SC (coneInr φ) = coneInr φNeg := by
      apply hom_ext
      have h1 : SL.inclNeg.f ≫ SL.projNeg.f = 𝟙 LNeg.X := congrArg Hom.f SL.inclNeg_projNeg
      change SL.inclNeg.f ≫ coneInclTarget φ ≫
        (coneProjSource φ ≫ SK.projNeg.f ≫ coneInclSource φNeg +
          coneProjTarget φ ≫ SL.projNeg.f ≫ coneInclTarget φNeg) = coneInclTarget φNeg
      simp only [Preadditive.comp_add, ← Category.assoc (coneInclTarget φ),
        coneInclTarget_projSource, coneInclTarget_projTarget, zero_comp, zero_add,
        Category.id_comp, ← Category.assoc SL.inclNeg.f, h1]
    simpa only [hp, hn] using SL.split_map_comm SC (coneInr φ) hInr
  · have hFst : SC.pPos ≫ coneFst φ = coneFst φ ≫ (SK.hShift 1).pPos := by
      apply hom_ext
      change (SC.projPos ≫ SC.inclPos).f ≫ coneProjSource φ = coneProjSource φ ≫ SK.pPos.f
      rw [hC]
      simp only [Preadditive.add_comp, Category.assoc, coneInclSource_projSource,
        coneInclTarget_projSource, Category.comp_id, comp_zero, add_zero]
    have hp : SC.mapPos (SK.hShift 1) (coneFst φ) = coneFst φPos := by
      apply hom_ext
      have h1 : SK.inclPos.f ≫ SK.projPos.f = 𝟙 KPos.X := congrArg Hom.f SK.inclPos_projPos
      change (coneProjSource φPos ≫ SK.inclPos.f ≫ coneInclSource φ +
        coneProjTarget φPos ≫ SL.inclPos.f ≫ coneInclTarget φ) ≫
        coneProjSource φ ≫ SK.projPos.f = coneProjSource φPos
      simp only [Preadditive.add_comp, Category.assoc, ← Category.assoc (coneInclSource φ),
        ← Category.assoc (coneInclTarget φ), coneInclSource_projSource,
        coneInclTarget_projSource, Category.id_comp, zero_comp, comp_zero, add_zero]
      rw [h1, Category.comp_id]
    have hn : SC.mapNeg (SK.hShift 1) (coneFst φ) = coneFst φNeg := by
      apply hom_ext
      have h1 : SK.inclNeg.f ≫ SK.projNeg.f = 𝟙 KNeg.X := congrArg Hom.f SK.inclNeg_projNeg
      change (coneProjSource φNeg ≫ SK.inclNeg.f ≫ coneInclSource φ +
        coneProjTarget φNeg ≫ SL.inclNeg.f ≫ coneInclTarget φ) ≫
        coneProjSource φ ≫ SK.projNeg.f = coneProjSource φNeg
      simp only [Preadditive.add_comp, Category.assoc, ← Category.assoc (coneInclSource φ),
        ← Category.assoc (coneInclTarget φ), coneInclSource_projSource,
        coneInclTarget_projSource, Category.id_comp, zero_comp, comp_zero, add_zero]
      rw [h1, Category.comp_id]
    simpa only [hp, hn] using SC.split_map_comm (SK.hShift 1) (coneFst φ) hFst

/-- The mapping cone of a commuting chain map is contractible if and only if the mapping cones
on both shifted summands are contractible (F l.2280–2330). -/
theorem cone_contractible_iff {K KPos KNeg L LPos LNeg : Cx A}
    (SK : Splitting K KPos KNeg) (SL : Splitting L LPos LNeg)
    (φ : K ⟶ L) (hcomm : SK.pPos ≫ φ = φ ≫ SL.pPos) :
    Contractible (cone φ) ↔
      Contractible (cone (SK.mapPos SL φ)) ∧ Contractible (cone (SK.mapNeg SL φ)) :=
  (coneSplitting SK SL φ hcomm).contractible_iff

end ConeMaps

end DirectSumAndCones

end ExoticS4.Gl2.Tangle.Cx

/-! ### Digon splittings in `Cx (FoamCat P k C)` and `DiagramContext` -/

namespace ExoticS4.Gl2.Tangle.DiagramContext

open CategoryTheory

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {C D : Type}

/-- `DiagramContext.map` preserves zero chain maps. -/
theorem map_zero (H : DiagramContext P k C D) (X Y : Diagram P k C) :
    H.map (Cx.zeroMap X.complex Y.complex) =
      Cx.zeroMap (H.plug X).complex (H.plug Y).complex := by
  induction H with
  | hole => rfl
  | left H E ih =>
    apply Cx.hom_ext
    change FoamCat.tensor.matMap (H.map (Cx.zeroMap X.complex Y.complex)).f (𝟙 E.complex.X) = 0
    rw [ih]
    exact FoamCat.tensor.matMap_zero_left _
  | right E H ih =>
    apply Cx.hom_ext
    change FoamCat.tensor.matMap (𝟙 E.complex.X) (H.map (Cx.zeroMap X.complex Y.complex)).f = 0
    rw [ih]
    exact FoamCat.tensor.matMap_zero_right _
  | reglue θ H ih =>
    apply Cx.hom_ext
    change (FoamCat.reglue θ).mapMat_.map (H.map (Cx.zeroMap X.complex Y.complex)).f = 0
    rw [ih]
    exact Cx.mapMat_map_zero (FoamCat.reglue θ) _ _
  | close f H ih =>
    apply Cx.hom_ext
    change (FoamCat.reindex f).mapMat_.map (H.map (Cx.zeroMap X.complex Y.complex)).f = 0
    rw [ih]
    exact Cx.mapMat_map_zero (FoamCat.reindex f) _ _

/-- `DiagramContext.map` preserves sums of chain maps. -/
theorem map_add (H : DiagramContext P k C D) {X Y : Diagram P k C}
    (φ ψ : X.complex ⟶ Y.complex) :
    H.map (Cx.addMap φ ψ) = Cx.addMap (H.map φ) (H.map ψ) := by
  induction H with
  | hole => rfl
  | left H E ih =>
    apply Cx.hom_ext
    change FoamCat.tensor.matMap (H.map (Cx.addMap φ ψ)).f (𝟙 E.complex.X) = _
    rw [ih]
    exact FoamCat.tensor.matMap_add_left _ _ _
  | right E H ih =>
    apply Cx.hom_ext
    change FoamCat.tensor.matMap (𝟙 E.complex.X) (H.map (Cx.addMap φ ψ)).f = _
    rw [ih]
    exact FoamCat.tensor.matMap_add_right _ _ _
  | reglue θ H ih =>
    apply Cx.hom_ext
    change (FoamCat.reglue θ).mapMat_.map (H.map (Cx.addMap φ ψ)).f = _
    rw [ih]
    exact Cx.mapMat_map_add (FoamCat.reglue θ) _ _
  | close f H ih =>
    apply Cx.hom_ext
    change (FoamCat.reindex f).mapMat_.map (H.map (Cx.addMap φ ψ)).f = _
    rw [ih]
    exact Cx.mapMat_map_add (FoamCat.reindex f) _ _

private theorem singleMap_comp {X Y Z : FoamCat P k C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Cx.singleMap f 0 : (Diagram.flat X).complex ⟶ (Diagram.flat Y).complex) ≫
      (Cx.singleMap g 0 : (Diagram.flat Y).complex ⟶ (Diagram.flat Z).complex) =
      (Cx.singleMap (f ≫ g) 0 : (Diagram.flat X).complex ⟶ (Diagram.flat Z).complex) := by
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun _ _ => ?_)
  change (∑ _ : Unit, f ≫ g) = f ≫ g
  simp

private theorem singleMap_id (X : FoamCat P k C) :
    (Cx.singleMap (𝟙 X) 0 : (Diagram.flat X).complex ⟶ (Diagram.flat X).complex) =
      𝟙 (Diagram.flat X).complex := by
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun a b => ?_)
  cases a; cases b
  exact (Mat_.id_apply_self (Cx.single X 0).X ()).symm

private theorem singleMap_zero (X Y : FoamCat P k C) :
    (Cx.singleMap (0 : X ⟶ Y) 0 : (Diagram.flat X).complex ⟶ (Diagram.flat Y).complex) =
      Cx.zeroMap (Diagram.flat X).complex (Diagram.flat Y).complex :=
  Cx.hom_ext (Mat_.hom_ext _ _ fun _ _ => rfl)

private theorem singleMap_add {X Y : FoamCat P k C} (f g : X ⟶ Y) :
    Cx.addMap
      (Cx.singleMap f 0 : (Diagram.flat X).complex ⟶ (Diagram.flat Y).complex)
      (Cx.singleMap g 0 : (Diagram.flat X).complex ⟶ (Diagram.flat Y).complex) =
      (Cx.singleMap (f + g) 0 : (Diagram.flat X).complex ⟶ (Diagram.flat Y).complex) :=
  Cx.hom_ext (Mat_.hom_ext _ _ fun _ _ => rfl)

/-- Explicit digon direct-sum splitting of `(H.plug (.flat X.circleObject)).complex` for any
one-hole `DiagramContext H` and any sphere normalization `cup * dot * cap = 1`
(F l.2280–2335). -/
def digonSplitting (H : DiagramContext P k C D) (X : FoamCat P k C)
    (cup dot cap : k) (sphere : cup * dot * cap = 1) :
    Cx.Splitting
      (H.plug (.flat X.circleObject)).complex
      (H.plug (.flat (X.shiftBy 1))).complex
      (H.plug (.flat (X.shiftBy (-1)))).complex where
  inclPos := H.map (Cx.singleMap (FoamCat.digonInclPos X cup) 0)
  projPos := H.map (Cx.singleMap (FoamCat.digonProjMapPos X dot cap) 0)
  inclNeg := H.map (Cx.singleMap (FoamCat.digonInclNeg X cup dot) 0)
  projNeg := H.map (Cx.singleMap (FoamCat.digonProjMapNeg X cap) 0)
  inclPos_projPos := by
    rw [← H.map_comp, singleMap_comp, FoamCat.digonInclPos_projMapPos X cup dot cap sphere,
      singleMap_id, H.map_id]
  inclNeg_projNeg := by
    rw [← H.map_comp, singleMap_comp, FoamCat.digonInclNeg_projMapNeg X cup dot cap sphere,
      singleMap_id, H.map_id]
  inclPos_projNeg := by
    rw [← H.map_comp, singleMap_comp, FoamCat.digonInclPos_projMapNeg X cup cap,
      singleMap_zero, H.map_zero]
  inclNeg_projPos := by
    rw [← H.map_comp, singleMap_comp, FoamCat.digonInclNeg_projMapPos X cup dot cap,
      singleMap_zero, H.map_zero]
  resolution := by
    have hsum : FoamCat.digonProjMapPos X dot cap ≫ FoamCat.digonInclPos X cup +
        FoamCat.digonProjMapNeg X cap ≫ FoamCat.digonInclNeg X cup dot = 𝟙 X.circleObject :=
      FoamCat.digonProjPos_add_neg X cup dot cap sphere
    rw [← H.map_comp, ← H.map_comp, ← H.map_add, singleMap_comp, singleMap_comp,
      singleMap_add, hsum, singleMap_id, H.map_id]

/-- The projectors of `digonSplitting H` are precisely `H.map` applied to `digonProjPos` and
`digonProjNeg`. -/
theorem digonSplitting_projectors (H : DiagramContext P k C D) (X : FoamCat P k C)
    (cup dot cap : k) (sphere : cup * dot * cap = 1) :
    (digonSplitting H X cup dot cap sphere).pPos =
      H.map (X := .flat X.circleObject) (Y := .flat X.circleObject)
        (Cx.singleMap (FoamCat.digonProjPos X cup dot cap) 0) ∧
    (digonSplitting H X cup dot cap sphere).pNeg =
      H.map (X := .flat X.circleObject) (Y := .flat X.circleObject)
        (Cx.singleMap (FoamCat.digonProjNeg X cup dot cap) 0) := by
  constructor
  · change H.map _ ≫ H.map _ = _
    rw [← H.map_comp, singleMap_comp]; rfl
  · change H.map _ ≫ H.map _ = _
    rw [← H.map_comp, singleMap_comp]; rfl

/-- Any chain map between two `DiagramContext`-placed digons that commutes with the placed
digon projector splits both itself and its mapping cone into the `+1` and `-1` shifted summands
(F l.2280–2335). -/
def digonConeSplitIso (H₁ H₂ : DiagramContext P k C D) (X Y : FoamCat P k C)
    (cup dot cap : k) (sphere : cup * dot * cap = 1)
    (φ : (H₁.plug (.flat X.circleObject)).complex ⟶
      (H₂.plug (.flat Y.circleObject)).complex)
    (hcomm : H₁.map (X := .flat X.circleObject) (Y := .flat X.circleObject)
        (Cx.singleMap (FoamCat.digonProjPos X cup dot cap) 0) ≫ φ =
      φ ≫ H₂.map (X := .flat Y.circleObject) (Y := .flat Y.circleObject)
        (Cx.singleMap (FoamCat.digonProjPos Y cup dot cap) 0)) :
    Cx.cone φ ≅
      Cx.directSum
        (Cx.cone ((digonSplitting H₁ X cup dot cap sphere).mapPos
          (digonSplitting H₂ Y cup dot cap sphere) φ))
        (Cx.cone ((digonSplitting H₁ X cup dot cap sphere).mapNeg
          (digonSplitting H₂ Y cup dot cap sphere) φ)) :=
  Cx.coneSplitIso (digonSplitting H₁ X cup dot cap sphere)
    (digonSplitting H₂ Y cup dot cap sphere) φ (by
      rw [(digonSplitting_projectors H₁ X cup dot cap sphere).1,
        (digonSplitting_projectors H₂ Y cup dot cap sphere).1]
      exact hcomm)

end ExoticS4.Gl2.Tangle.DiagramContext

/-! ## Section 4: Red crossing, passage, reflection, reconnection, and homology lift transfer
(F l.2371–2392) -/

namespace ExoticS4.Gl2.Tangle

open CategoryTheory CategoryTheory.Limits
open scoped Web

section SupportedTensor

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {C₁ C₂ : Type}

/-- Disjoint union as a biadditive pairing on `SupportedCat`. -/
def SupportedCat.tensor :
    Pairing (SupportedCat P k C₁) (SupportedCat P k C₂) (SupportedCat P k (C₁ ⊕ C₂)) where
  obj X Y := ⟨X.E ⊕ Y.E, X.web.tensor Y.web, 0⟩
  map φ ψ := ⟨Web.tmul φ.val ψ.val, φ.property.tmul ψ.property⟩
  map_id X Y := Subtype.ext (Web.tmul_proj X.web Y.web)
  map_comp φ φ' ψ ψ' := Subtype.ext (Web.tmul_mul_tmul φ.val ψ.val φ'.val ψ'.val).symm
  map_add_left φ φ' ψ := Subtype.ext (Web.add_tmul φ.val φ'.val ψ.val)
  map_add_right φ ψ ψ' := Subtype.ext (Web.tmul_add φ.val ψ.val ψ'.val)

end SupportedTensor

namespace FoamCat

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {C D : Type}

/-! ### Parallel crossings and passages beside a digon -/

/-- Both the ordinary differential and the curved perturbation of a parallel crossing commute
with the digon projectors in a disjoint tensor factor (F l.1641–1661, 2280–2330). -/
theorem parallel_crossing_comm_digonProj (negative : Bool) (wLeft wRight : k)
    (X : FoamCat P k C) (cup dot cap : k) :
    (tensor.map (parallelDifferential (P := P) negative) (𝟙 X.circleObject) ≫
        tensor.map (𝟙 (parallelTarget negative)) (digonProjPos X cup dot cap) =
      tensor.map (𝟙 (parallelSource negative)) (digonProjPos X cup dot cap) ≫
        tensor.map (parallelDifferential negative) (𝟙 X.circleObject)) ∧
    (tensor.map (parallelPerturbation (P := P) negative wLeft wRight) (𝟙 X.circleObject) ≫
        tensor.map (𝟙 (shiftObj (parallelSource negative) 2)) (digonProjPos X cup dot cap) =
      tensor.map (𝟙 (parallelTarget negative)) (digonProjPos X cup dot cap) ≫
        tensor.map (parallelPerturbation negative wLeft wRight) (𝟙 X.circleObject)) ∧
    (tensor.map (parallelDifferential (P := P) negative) (𝟙 X.circleObject) ≫
        tensor.map (𝟙 (parallelTarget negative)) (digonProjNeg X cup dot cap) =
      tensor.map (𝟙 (parallelSource negative)) (digonProjNeg X cup dot cap) ≫
        tensor.map (parallelDifferential negative) (𝟙 X.circleObject)) ∧
    (tensor.map (parallelPerturbation (P := P) negative wLeft wRight) (𝟙 X.circleObject) ≫
        tensor.map (𝟙 (shiftObj (parallelSource negative) 2)) (digonProjNeg X cup dot cap) =
      tensor.map (𝟙 (parallelTarget negative)) (digonProjNeg X cup dot cap) ≫
        tensor.map (parallelPerturbation negative wLeft wRight) (𝟙 X.circleObject)) := by
  simp only [← Pairing.map_comp, Category.comp_id, Category.id_comp, and_self]

/-- The parallel crossing matrices and regular/cleared passages commute with the digon projectors
in `Mat_ (SupportedCat P k (Bool ⊕ C))` and preserve the passage intertwining identity in each
shifted summand (F l.1734–1745, 2371–2392). -/
theorem parallel_passage_comm_digonProj (z : k) (X : FoamCat P k C)
    (cup dot cap : k) (sphere : cup * dot * cap = 1) :
    let F := SupportedCat.tensor (P := P) (k := k) (C₁ := Bool) (C₂ := C)
    let M : Mat_ (SupportedCat P k C) := (Mat_.embedding _).obj (forgetDegree.obj X.circleObject)
    let pPos : M ⟶ M := (Mat_.embedding _).map (forgetDegree.map (digonProjPos X cup dot cap))
    let pNeg : M ⟶ M := (Mat_.embedding _).map (forgetDegree.map (digonProjNeg X cup dot cap))
    (F.matMap (parallelMatrix (P := P) false z) (𝟙 M) ≫ F.matMap (𝟙 _) pPos =
      F.matMap (𝟙 _) pPos ≫ F.matMap (parallelMatrix false z) (𝟙 M)) ∧
    (F.matMap (parallelCleared (P := P) z) (𝟙 M) ≫ F.matMap (𝟙 _) pPos =
      F.matMap (𝟙 _) pPos ≫ F.matMap (parallelCleared z) (𝟙 M)) ∧
    (F.matMap (parallelIncreasing (P := P) z) (𝟙 M) ≫ F.matMap (𝟙 _) pNeg =
      F.matMap (𝟙 _) pNeg ≫ F.matMap (parallelIncreasing z) (𝟙 M)) ∧
    (F.matMap (parallelMatrix (P := P) false z) pPos ≫ F.matMap (parallelCleared z) pPos =
      F.matMap (parallelCleared z) pPos ≫ F.matMap (parallelMatrix true z) pPos) ∧
    (F.matMap (parallelMatrix (P := P) true z) pNeg ≫ F.matMap (parallelIncreasing z) pNeg =
      F.matMap (parallelIncreasing z) pNeg ≫ F.matMap (parallelMatrix false z) pNeg) := by
  intro F M pPos pNeg
  obtain ⟨h1, h2⟩ := parallel_passage (P := P) z
  have hpPos : pPos ≫ pPos = pPos := by
    simp only [pPos, ← Functor.map_comp, digonProjPos_idem X cup dot cap sphere]
  have hpNeg : pNeg ≫ pNeg = pNeg := by
    simp only [pNeg, ← Functor.map_comp, digonProjNeg_idem X cup dot cap sphere]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [← Pairing.matMap_comp, Category.comp_id, Category.id_comp]
  · simp only [← Pairing.matMap_comp, Category.comp_id, Category.id_comp]
  · simp only [← Pairing.matMap_comp, Category.comp_id, Category.id_comp]
  · simp only [← Pairing.matMap_comp, h1, hpPos]
  · simp only [← Pairing.matMap_comp, h2, hpNeg]

/-! ### Reflection, duality, negative transpose, and orientation reversal -/

/-- Duality exchanges the positive and negative digon projectors while transposing the
sphere normalization `(cup, dot, cap) ↦ (cap, dot, cup)` (F l.1638–1640, 2371–2392). -/
theorem dualMap_digonProj (X : FoamCat P k C) (cup dot cap : k) :
    dualMap (digonProjPos X cup dot cap) = digonProjNeg (dualObj X) cap dot cup ∧
    dualMap (digonProjNeg X cup dot cap) = digonProjPos (dualObj X) cap dot cup := by
  constructor <;> apply hom_ext
  · change (((dot * cap) • (X.web.addCircle.dotMat P none ⬝ X.web.deathMat P)) ⬝
      (cup • X.web.birthMat P)).transpose =
      (cup • X.web.deathMat P) ⬝ ((cap * dot) • (X.web.birthMat P ⬝ X.web.addCircle.dotMat P none))
    rw [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_mul, Web.transpose_birthMat,
      show (X.web.deathMat P).transpose = X.web.birthMat P from rfl,
      show (X.web.addCircle.dotMat P none).transpose = X.web.addCircle.dotMat P none from
        Matrix.diagonal_transpose _, mul_comm cap dot]
  · change ((cap • X.web.deathMat P) ⬝
      ((cup * dot) • (X.web.birthMat P ⬝ X.web.addCircle.dotMat P none))).transpose =
      ((dot * cup) • (X.web.addCircle.dotMat P none ⬝ X.web.deathMat P)) ⬝
        (cap • X.web.birthMat P)
    rw [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_mul, Web.transpose_birthMat,
      show (X.web.deathMat P).transpose = X.web.birthMat P from rfl,
      show (X.web.addCircle.dotMat P none).transpose = X.web.addCircle.dotMat P none from
        Matrix.diagonal_transpose _, mul_comm dot cup]

/-- Under any normalized sphere pairing `cup * dot * cap = 1`, duality swaps the two
digon projectors on the nose and negates the digon sign involution (F l.2371–2392). -/
theorem dualMap_digonProj_of_sphere (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    dualMap (digonProjPos X cup dot cap) = digonProjNeg (dualObj X) cup dot cap ∧
    dualMap (digonProjNeg X cup dot cap) = digonProjPos (dualObj X) cup dot cap ∧
    dualMap (digonSignInvolution X cup dot cap) =
      -digonSignInvolution (dualObj X) cup dot cap := by
  have sphere' : cap * dot * cup = 1 := by
    calc cap * dot * cup = cup * dot * cap := by ring
      _ = 1 := sphere
  obtain ⟨h1, h2⟩ := dualMap_digonProj X cup dot cap
  obtain ⟨hi1, hi2⟩ := digonProj_indep (dualObj X) cap dot cup cup dot cap sphere' sphere
  have hp : dualMap (digonProjPos X cup dot cap) = digonProjNeg (dualObj X) cup dot cap :=
    h1.trans hi2
  have hn : dualMap (digonProjNeg X cup dot cap) = digonProjPos (dualObj X) cup dot cap :=
    h2.trans hi1
  refine ⟨hp, hn, ?_⟩
  have hsub : dualMap (digonSignInvolution X cup dot cap) =
      dualMap (digonProjPos X cup dot cap) - dualMap (digonProjNeg X cup dot cap) :=
    Subtype.ext (Matrix.transpose_sub _ _)
  rw [hsub, hp, hn, digonSignInvolution, neg_sub]

/-- Negative-transpose reflection preserves commutation with the digon projectors, both before
and after planar sewing (`SignedBend.sew_negativeTranspose`, F l.1633–1640, 2371–2392). -/
theorem sew_negativeTranspose_comm_digonProj (θ : Equiv.Perm C) (keep : D ↪ C)
    (X : FoamCat P k C) (cup dot cap : k) (sphere : cup * dot * cap = 1)
    (f : X.circleObject ⟶ X.circleObject)
    (hcomm : f ≫ digonProjPos X cup dot cap = digonProjPos X cup dot cap ≫ f) :
    let sew := reglue θ ⋙ reindex keep
    sew.map (-dualMap f) ≫ sew.map (digonProjNeg (dualObj X) cup dot cap) =
      sew.map (digonProjNeg (dualObj X) cup dot cap) ≫ sew.map (-dualMap f) ∧
    (-dualMap (sew.map f)) ≫ sew.map (digonProjNeg (dualObj X) cup dot cap) =
      sew.map (digonProjNeg (dualObj X) cup dot cap) ≫ (-dualMap (sew.map f)) := by
  intro sew
  obtain ⟨hp, -, -⟩ := dualMap_digonProj_of_sphere X cup dot cap sphere
  have hdual : (-dualMap f) ≫ digonProjNeg (dualObj X) cup dot cap =
      digonProjNeg (dualObj X) cup dot cap ≫ (-dualMap f) := by
    rw [← hp, Preadditive.neg_comp, Preadditive.comp_neg, ← dualMap_comp, ← dualMap_comp, hcomm]
  have hsew : sew.map (-dualMap f) ≫ sew.map (digonProjNeg (dualObj X) cup dot cap) =
      sew.map (digonProjNeg (dualObj X) cup dot cap) ≫ sew.map (-dualMap f) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hdual]
  have hsew' : (-dualMap (sew.map f)) ≫ sew.map (digonProjNeg (dualObj X) cup dot cap) =
      sew.map (digonProjNeg (dualObj X) cup dot cap) ≫ (-dualMap (sew.map f)) := by
    rwa [sew_negativeTranspose θ keep f] at hsew
  exact ⟨hsew, hsew'⟩

/-- Dualizing a complex splitting `Cx.Splitting` swaps the positive and negative summands on
the opposite complex `dualCx` (F l.2371–2392). -/
def dualSplitting {K KPos KNeg : Cx (FoamCat P k C)}
    (S : Cx.Splitting K KPos KNeg) :
    Cx.Splitting (dualCx K) (dualCx KNeg) (dualCx KPos) where
  inclPos := dualChain S.projNeg
  projPos := dualChain S.inclNeg
  inclNeg := dualChain S.projPos
  projNeg := dualChain S.inclPos
  inclPos_projPos := by
    dsimp only [dualChain, dualCx]
    rw [← Cx.dualHom_comp, S.inclNeg_projNeg, Cx.dualHom_id]
  inclNeg_projNeg := by
    dsimp only [dualChain, dualCx]
    rw [← Cx.dualHom_comp, S.inclPos_projPos, Cx.dualHom_id]
  inclPos_projNeg := by
    apply Cx.hom_ext
    change Cx.dualMatrix dualFunctor S.projNeg.f ≫ Cx.dualMatrix dualFunctor S.inclPos.f = 0
    rw [← Cx.dualMatrix_comp, ← Cx.comp_f, S.inclPos_projNeg]
    exact Cx.dualMatrix_zero _ _ _
  inclNeg_projPos := by
    apply Cx.hom_ext
    change Cx.dualMatrix dualFunctor S.projPos.f ≫ Cx.dualMatrix dualFunctor S.inclNeg.f = 0
    rw [← Cx.dualMatrix_comp, ← Cx.comp_f, S.inclNeg_projPos]
    exact Cx.dualMatrix_zero _ _ _
  resolution := by
    apply Cx.hom_ext
    change Cx.dualMatrix dualFunctor S.inclNeg.f ≫ Cx.dualMatrix dualFunctor S.projNeg.f +
      Cx.dualMatrix dualFunctor S.inclPos.f ≫ Cx.dualMatrix dualFunctor S.projPos.f =
      𝟙 (dualCx K).X
    rw [← Cx.dualMatrix_comp, ← Cx.dualMatrix_comp, ← Cx.dualMatrix_add, add_comm]
    exact (congrArg (Cx.dualMatrix dualFunctor) (congrArg Cx.Hom.f S.resolution)).trans
      (Cx.dualMatrix_id dualFunctor K.X)

/-! ### Two adjacent digons, reconnection swap, and Frobenius merge-unit identity -/

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
theorem swapOptionLayer_circleWeb_eq (X : FoamCat P k C) :
    X.web.addCircle.addCircle.relabel (swapOptionLayer X.E) = X.web.addCircle.addCircle := by
  refine Web.ext (Equiv.ext fun p => ?_) rfl
  rcases p with _ | _ | x <;> rfl

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Swapping the two circle layers preserves `X.circleObject.circleObject`. -/
theorem swapOptionLayer_circleObject_eq (X : FoamCat P k C) :
    X.circleObject.circleObject.relabel (swapOptionLayer X.E) = X.circleObject.circleObject :=
  congrArg (fun W => (⟨Option (Option X.E), W, X.shift⟩ : FoamCat P k C))
    (swapOptionLayer_circleWeb_eq X)

/-- The degree-zero arc-swap isomorphism exchanging two adjacent bare-circle digons
on `X.circleObject.circleObject` (F l.2371–2392). -/
def digonSwapIso (X : FoamCat P k C) :
    X.circleObject.circleObject ≅ X.circleObject.circleObject :=
  X.circleObject.circleObject.relabelIso (swapOptionLayer X.E) ≪≫
    eqToIso (swapOptionLayer_circleObject_eq X)

/-- The inner digon positive projector on `X.circleObject.circleObject`, obtained by
conjugating the outer digon projector by `digonSwapIso`. -/
def innerDigonProjPos (X : FoamCat P k C) (cup dot cap : k) :
    X.circleObject.circleObject ⟶ X.circleObject.circleObject :=
  (digonSwapIso X).inv ≫ digonProjPos X.circleObject cup dot cap ≫ (digonSwapIso X).hom

/-- The inner digon negative projector on `X.circleObject.circleObject`. -/
def innerDigonProjNeg (X : FoamCat P k C) (cup dot cap : k) :
    X.circleObject.circleObject ⟶ X.circleObject.circleObject :=
  (digonSwapIso X).inv ≫ digonProjNeg X.circleObject cup dot cap ≫ (digonSwapIso X).hom

private theorem digonSwapIso_hom_val (X : FoamCat P k C) :
    (digonSwapIso X).hom.val =
      X.web.addCircle.addCircle.relabelMat (swapOptionLayer X.E) :=
  comp_eqToIso_val (X.circleObject.circleObject.relabelIso (swapOptionLayer X.E)).hom
    (swapOptionLayer_circleWeb_eq X)

private theorem digonSwapIso_inv_eq_hom (X : FoamCat P k C) :
    (digonSwapIso X).inv = (digonSwapIso X).hom := by
  apply hom_ext
  have hinv : (digonSwapIso X).inv.val =
      (X.web.addCircle.addCircle.relabelMat (swapOptionLayer X.E)).transpose :=
    eqToIso_inv_comp_val (X.circleObject.circleObject.relabelIso (swapOptionLayer X.E)).inv
      (swapOptionLayer_circleWeb_eq X)
  rw [hinv, digonSwapIso_hom_val]
  ext σ τ
  simp only [Matrix.transpose_apply, Web.relabelMat]
  have hsymm : ∀ (a b : Option (Option X.E) → Bool),
      a ∘ swapOptionLayer X.E = b ↔ b ∘ swapOptionLayer X.E = a := by
    intro a b
    constructor <;> intro h <;> funext x <;>
      rcases x with _ | _ | y <;> simpa [swapOptionLayer] using (congrFun h _).symm
  refine Web.chi_congr ⟨fun ⟨h1, h2⟩ => ⟨?_, (hsymm σ τ).1 h2⟩,
    fun ⟨h1, h2⟩ => ⟨?_, (hsymm τ σ).1 h2⟩⟩
  · have h3 : (σ ∘ some) ∘ some = (τ ∘ some) ∘ some := by
      funext y; simpa [swapOptionLayer] using congrFun h2 (some (some y))
    rw [Web.addCircle_adm, Web.addCircle_adm] at h1 ⊢
    rwa [h3]
  · have h3 : (τ ∘ some) ∘ some = (σ ∘ some) ∘ some := by
      funext y; simpa [swapOptionLayer] using congrFun h2 (some (some y))
    rw [Web.addCircle_adm, Web.addCircle_adm] at h1 ⊢
    rwa [h3]

private theorem innerDigonProjPos_val (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) (σ τ : Option (Option X.E) → Bool) :
    (innerDigonProjPos X cup dot cap).val σ τ =
      Web.chi (X.web.Adm ((σ ∘ some) ∘ some) ∧ (τ ∘ some) ∘ some = (σ ∘ some) ∘ some ∧
        τ none = σ none) *
        P.dot (some none) σ *
        (((P.r (σ (some none)))⁻¹ : Rˣ) : R) * (((P.r (τ (some none)))⁻¹ : Rˣ) : R) := by
  have hcan : innerDigonProjPos X cup dot cap =
      (digonSwapIso X).hom ≫ (X.circleObject.circleDotCap ≫ X.circleObject.circleCup) ≫
        (digonSwapIso X).hom := by
    rw [innerDigonProjPos, digonSwapIso_inv_eq_hom,
      digonProjPos_eq_canonical X.circleObject cup dot cap sphere]
  have hmul : (innerDigonProjPos X cup dot cap).val σ τ =
      ((X.web.addCircle.addCircle.relabelMat (swapOptionLayer X.E) ⬝
        ((X.web.addCircle.addCircle.dotMat P none ⬝ X.web.addCircle.deathMat P) ⬝
          X.web.addCircle.birthMat P)) ⬝
        X.web.addCircle.addCircle.relabelMat (swapOptionLayer X.E)) σ τ := by
    rw [hcan]
    have h1 : ((digonSwapIso X).hom ≫ (X.circleObject.circleDotCap ≫ X.circleObject.circleCup) ≫
        (digonSwapIso X).hom).val =
        ((digonSwapIso X).hom.val ⬝
          ((X.web.addCircle.addCircle.dotMat P none ⬝ X.web.addCircle.deathMat P) ⬝
            X.web.addCircle.birthMat P)) ⬝ (digonSwapIso X).hom.val := by
      simp only [comp_val, circleDotCap, circleCup, homMk_val, Matrix.mul_assoc]
      rfl
    rw [h1, digonSwapIso_hom_val]
  rw [hmul, Web.mul_relabelMat_apply]
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ swapOptionLayer X.E)]
  · rw [Matrix.mul_assoc, Web.dotMat, Matrix.diagonal_mul, Web.deathMat_mul_birthMat_apply]
    have hcomp : ((σ ∘ swapOptionLayer X.E) ∘ some) ∘ some = (σ ∘ some) ∘ some := by
      funext y; rfl
    have hcompτ : ((τ ∘ swapOptionLayer X.E) ∘ some) ∘ some = (τ ∘ some) ∘ some := by
      funext y; rfl
    have heq : (τ ∘ swapOptionLayer X.E) ∘ some = (σ ∘ swapOptionLayer X.E) ∘ some ↔
        (τ ∘ some) ∘ some = (σ ∘ some) ∘ some ∧ τ none = σ none := by
      constructor
      · intro h
        exact ⟨by funext y; simpa [swapOptionLayer] using congrFun h (some y),
          by simpa [swapOptionLayer] using congrFun h none⟩
      · rintro ⟨h1, h2⟩
        funext x
        cases x with
        | none => exact h2
        | some y => exact congrFun h1 y
    have hself : (σ ∘ swapOptionLayer X.E) ∘ swapOptionLayer X.E = σ := by
      funext x; rcases x with _ | _ | y <;> rfl
    have hdot : P.dot none (σ ∘ swapOptionLayer X.E) = P.dot (some none) σ := rfl
    have hr1 : (σ ∘ swapOptionLayer X.E) none = σ (some none) := rfl
    have hr2 : (τ ∘ swapOptionLayer X.E) none = τ (some none) := rfl
    by_cases hA : X.web.Adm ((σ ∘ some) ∘ some)
    · by_cases hB : (τ ∘ some) ∘ some = (σ ∘ some) ∘ some ∧ τ none = σ none
      · have hA1 : X.web.addCircle.addCircle.Adm σ :=
          Web.addCircle_adm.2 (Web.addCircle_adm.2 hA)
        have hA2 : X.web.addCircle.addCircle.Adm (σ ∘ swapOptionLayer X.E) :=
          Web.addCircle_adm.2 (Web.addCircle_adm.2 (hcomp ▸ hA))
        have hA3 : X.web.addCircle.Adm ((σ ∘ swapOptionLayer X.E) ∘ some) :=
          Web.addCircle_adm.2 (hcomp ▸ hA)
        have hA4 : X.web.addCircle.addCircle.Adm (τ ∘ swapOptionLayer X.E) :=
          Web.addCircle_adm.2 (Web.addCircle_adm.2 (hcompτ ▸ hB.1 ▸ hA))
        have hP1 : X.web.addCircle.addCircle.Adm σ ∧
            (σ ∘ swapOptionLayer X.E) ∘ swapOptionLayer X.E = σ := ⟨hA1, hself⟩
        have hP2 : X.web.addCircle.Adm ((σ ∘ swapOptionLayer X.E) ∘ some) ∧
            (τ ∘ swapOptionLayer X.E) ∘ some = (σ ∘ swapOptionLayer X.E) ∘ some := ⟨hA3, heq.2 hB⟩
        have hP3 : X.web.Adm ((σ ∘ some) ∘ some) ∧ (τ ∘ some) ∘ some = (σ ∘ some) ∘ some ∧
            τ none = σ none := ⟨hA, hB.1, hB.2⟩
        simp only [Web.relabelMat, Web.chi_pos hP1, Web.chi_pos hA2, Web.chi_pos hA4,
          Web.chi_pos hP2, Web.chi_pos hP3, hdot, hr1, hr2]
        ring
      · have hne : ¬ (X.web.addCircle.Adm ((σ ∘ swapOptionLayer X.E) ∘ some) ∧
            (τ ∘ swapOptionLayer X.E) ∘ some = (σ ∘ swapOptionLayer X.E) ∘ some) :=
          fun h => hB (heq.1 h.2)
        have hne2 : ¬ (X.web.Adm ((σ ∘ some) ∘ some) ∧ (τ ∘ some) ∘ some = (σ ∘ some) ∘ some ∧
            τ none = σ none) := fun h => hB h.2
        rw [Web.chi_neg hne, Web.chi_neg hne2]
        ring
    · have hA1 : ¬ (X.web.addCircle.addCircle.Adm σ ∧
          (σ ∘ swapOptionLayer X.E) ∘ swapOptionLayer X.E = σ) := fun h =>
        hA (Web.addCircle_adm.1 (Web.addCircle_adm.1 h.1))
      have hne2 : ¬ (X.web.Adm ((σ ∘ some) ∘ some) ∧ (τ ∘ some) ∘ some = (σ ∘ some) ∘ some ∧
          τ none = σ none) := fun h => hA h.1
      simp only [Web.relabelMat, Web.chi_neg hA1, Web.chi_neg hne2]
      ring
  · intro b _ hb
    have hne : ¬ (X.web.addCircle.addCircle.Adm σ ∧ b ∘ swapOptionLayer X.E = σ) := fun h =>
      hb (by funext x; rcases x with _ | _ | y
             · simpa [swapOptionLayer] using congrFun h.2 (some none)
             · simpa [swapOptionLayer] using congrFun h.2 none
             · simpa [swapOptionLayer] using congrFun h.2 (some (some y)))
    simp [Web.relabelMat, Web.chi_neg hne]
  · simp

private theorem outerDigonProjPos_val (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) (σ τ : Option (Option X.E) → Bool) :
    (digonProjPos X.circleObject cup dot cap).val σ τ =
      Web.chi (X.web.Adm ((σ ∘ some) ∘ some) ∧ (τ ∘ some) ∘ some = (σ ∘ some) ∘ some ∧
        τ (some none) = σ (some none)) *
        P.dot none σ * (((P.r (σ none))⁻¹ : Rˣ) : R) * (((P.r (τ none))⁻¹ : Rˣ) : R) := by
  rw [digonProjPos_eq_canonical X.circleObject cup dot cap sphere]
  change ((X.web.addCircle.addCircle.dotMat P none ⬝ X.web.addCircle.deathMat P) ⬝
    X.web.addCircle.birthMat P) σ τ = _
  rw [Matrix.mul_assoc, Web.dotMat, Matrix.diagonal_mul, Web.deathMat_mul_birthMat_apply]
  have heq : τ ∘ some = σ ∘ some ↔
      (τ ∘ some) ∘ some = (σ ∘ some) ∘ some ∧ τ (some none) = σ (some none) := by
    constructor
    · intro h; exact ⟨congrArg (· ∘ some) h, congrFun h none⟩
    · rintro ⟨h1, h2⟩; funext x; cases x with | none => exact h2 | some y => exact congrFun h1 y
  by_cases hA : X.web.Adm ((σ ∘ some) ∘ some)
  · by_cases hB : (τ ∘ some) ∘ some = (σ ∘ some) ∘ some ∧ τ (some none) = σ (some none)
    · have hA1 : X.web.addCircle.addCircle.Adm σ :=
        Web.addCircle_adm.2 (Web.addCircle_adm.2 hA)
      have hA2 : X.web.addCircle.Adm (σ ∘ some) := Web.addCircle_adm.2 hA
      have hB1 : X.web.addCircle.Adm (σ ∘ some) ∧ τ ∘ some = σ ∘ some := ⟨hA2, heq.2 hB⟩
      have hB2 : X.web.Adm ((σ ∘ some) ∘ some) ∧ (τ ∘ some) ∘ some = (σ ∘ some) ∘ some ∧
          τ (some none) = σ (some none) := ⟨hA, hB.1, hB.2⟩
      rw [Web.chi_pos hA1, Web.chi_pos hB1, Web.chi_pos hB2]
      ring
    · have hne : ¬ (X.web.addCircle.Adm (σ ∘ some) ∧ τ ∘ some = σ ∘ some) :=
        fun h => hB (heq.1 h.2)
      have hne2 : ¬ (X.web.Adm ((σ ∘ some) ∘ some) ∧ (τ ∘ some) ∘ some = (σ ∘ some) ∘ some ∧
          τ (some none) = σ (some none)) := fun h => hB h.2
      simp [Web.chi_neg hne, Web.chi_neg hne2]
  · have hA1 : ¬ X.web.addCircle.addCircle.Adm σ := fun h =>
      hA (Web.addCircle_adm.1 (Web.addCircle_adm.1 h))
    simp [Web.chi_neg hA1, hA, Web.chi_neg]

/-- The outer and inner digon projectors on two adjacent bare circles commute strictly
(F l.2302–2327, 2371–2392). -/
theorem outer_inner_digonProj_comm (X : FoamCat P k C) (cup₁ dot₁ cap₁ cup₂ dot₂ cap₂ : k)
    (h₁ : cup₁ * dot₁ * cap₁ = 1) (h₂ : cup₂ * dot₂ * cap₂ = 1) :
    digonProjPos X.circleObject cup₁ dot₁ cap₁ ≫ innerDigonProjPos X cup₂ dot₂ cap₂ =
      innerDigonProjPos X cup₂ dot₂ cap₂ ≫ digonProjPos X.circleObject cup₁ dot₁ cap₁ := by
  apply hom_ext
  refine Matrix.ext fun (σ : Option (Option X.E) → Bool) (τ : Option (Option X.E) → Bool) => ?_
  simp only [comp_val, Matrix.mul_apply, outerDigonProjPos_val X cup₁ dot₁ cap₁ h₁,
    innerDigonProjPos_val X cup₂ dot₂ cap₂ h₂]
  let m₁ : Option (Option X.E) → Bool := fun
    | none => τ none
    | some none => σ (some none)
    | some (some y) => σ (some (some y))
  let m₂ : Option (Option X.E) → Bool := fun
    | none => σ none
    | some none => τ (some none)
    | some (some y) => σ (some (some y))
  change (∑ b : Option (Option X.E) → Bool, _) = ∑ b : Option (Option X.E) → Bool, _
  rw [Finset.sum_eq_single m₁, Finset.sum_eq_single m₂]
  · by_cases hA : X.web.Adm ((σ ∘ some) ∘ some)
    · by_cases hB : (τ ∘ some) ∘ some = (σ ∘ some) ∘ some
      · have hm₁ : (m₁ ∘ some) ∘ some = (σ ∘ some) ∘ some := rfl
        have hm₂ : (m₂ ∘ some) ∘ some = (σ ∘ some) ∘ some := rfl
        have hd₁ : P.dot (some none) m₁ = P.dot (some none) σ := rfl
        have hd₂ : P.dot none m₂ = P.dot none σ := rfl
        simp only [hm₁, hm₂, hA, hB, hd₁, hd₂, Web.chi_pos, and_self, one_mul, m₁, m₂]
        ring
      · have hne1 : ¬ ((τ ∘ some) ∘ some = (m₁ ∘ some) ∘ some ∧ τ none = m₁ none) :=
          fun h => hB h.1
        have hne2 : ¬ ((τ ∘ some) ∘ some = (m₂ ∘ some) ∘ some ∧
            τ (some none) = m₂ (some none)) := fun h => hB h.1
        simp [hne1, hne2, Web.chi_neg]
    · simp [hA, Web.chi_neg]
  · intro b _ hb
    by_cases h1 : (b ∘ some) ∘ some = (σ ∘ some) ∘ some ∧ b none = σ none
    · by_cases h2 : b (some none) = τ (some none)
      · exact (hb (by
          funext x; rcases x with _ | _ | y
          · exact h1.2
          · exact h2
          · exact congrFun h1.1 y)).elim
      · have hne : ¬ (τ (some none) = b (some none)) := fun h => h2 h.symm
        simp [hne, Web.chi_neg]
    · simp [h1, Web.chi_neg]
  · simp
  · intro b _ hb
    by_cases h1 : (b ∘ some) ∘ some = (σ ∘ some) ∘ some ∧ b (some none) = σ (some none)
    · by_cases h2 : b none = τ none
      · exact (hb (by
          funext x; rcases x with _ | _ | y
          · exact h2
          · exact h1.2
          · exact congrFun h1.1 y)).elim
      · have hne : ¬ (τ none = b none) := fun h => h2 h.symm
        simp [hne, Web.chi_neg]
    · simp [h1, Web.chi_neg]
  · simp

/-- The reconnection swap isomorphism exchanges outer and inner digon projectors and preserves
both parity-grouped reconnection idempotents (F l.2371–2392). -/
theorem digonSwapIso_reconnection (X : FoamCat P k C) (cup dot cap : k)
    (sphere : cup * dot * cap = 1) :
    let pPos := digonProjPos X.circleObject cup dot cap
    let pNeg := digonProjNeg X.circleObject cup dot cap
    let qPos := innerDigonProjPos X cup dot cap
    let qNeg := innerDigonProjNeg X cup dot cap
    ((digonSwapIso X).hom ≫ pPos = qPos ≫ (digonSwapIso X).hom) ∧
    ((digonSwapIso X).hom ≫ pNeg = qNeg ≫ (digonSwapIso X).hom) ∧
    ((digonSwapIso X).hom ≫ (pPos ≫ qPos + pNeg ≫ qNeg) =
      (pPos ≫ qPos + pNeg ≫ qNeg) ≫ (digonSwapIso X).hom) ∧
    ((digonSwapIso X).hom ≫ (pPos ≫ qNeg + pNeg ≫ qPos) =
      (pPos ≫ qNeg + pNeg ≫ qPos) ≫ (digonSwapIso X).hom) := by
  intro pPos pNeg qPos qNeg
  have hinv := digonSwapIso_inv_eq_hom X
  have hsq : (digonSwapIso X).hom ≫ (digonSwapIso X).hom = 𝟙 X.circleObject.circleObject := by
    calc (digonSwapIso X).hom ≫ (digonSwapIso X).hom
        = (digonSwapIso X).inv ≫ (digonSwapIso X).hom := congrArg (· ≫ _) hinv.symm
      _ = 𝟙 X.circleObject.circleObject := Iso.inv_hom_id _
  have hqp : (digonSwapIso X).hom ≫ pPos = qPos ≫ (digonSwapIso X).hom := by
    change (digonSwapIso X).hom ≫ pPos =
      ((digonSwapIso X).inv ≫ pPos ≫ (digonSwapIso X).hom) ≫ (digonSwapIso X).hom
    rw [hinv, Category.assoc, Category.assoc, hsq, Category.comp_id]
  have hqn : (digonSwapIso X).hom ≫ pNeg = qNeg ≫ (digonSwapIso X).hom := by
    change (digonSwapIso X).hom ≫ pNeg =
      ((digonSwapIso X).inv ≫ pNeg ≫ (digonSwapIso X).hom) ≫ (digonSwapIso X).hom
    rw [hinv, Category.assoc, Category.assoc, hsq, Category.comp_id]
  have hpq : (digonSwapIso X).hom ≫ qPos = pPos ≫ (digonSwapIso X).hom := by
    change (digonSwapIso X).hom ≫ (digonSwapIso X).inv ≫ pPos ≫ (digonSwapIso X).hom = _
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hpn : (digonSwapIso X).hom ≫ qNeg = pNeg ≫ (digonSwapIso X).hom := by
    change (digonSwapIso X).hom ≫ (digonSwapIso X).inv ≫ pNeg ≫ (digonSwapIso X).hom = _
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hcommPP : pPos ≫ qPos = qPos ≫ pPos :=
    outer_inner_digonProj_comm X cup dot cap cup dot cap sphere sphere
  have hsumP : pPos + pNeg = 𝟙 X.circleObject.circleObject :=
    digonProjPos_add_neg X.circleObject cup dot cap sphere
  have hsumQ : qPos + qNeg = 𝟙 X.circleObject.circleObject := by
    change (digonSwapIso X).inv ≫ pPos ≫ (digonSwapIso X).hom +
      (digonSwapIso X).inv ≫ pNeg ≫ (digonSwapIso X).hom = 𝟙 X.circleObject.circleObject
    rw [← Preadditive.comp_add, ← Preadditive.add_comp, hsumP, Category.id_comp, Iso.inv_hom_id]
  have hcommPN : pPos ≫ qNeg = qNeg ≫ pPos := by
    have hq : qNeg = 𝟙 _ - qPos := eq_sub_of_add_eq' hsumQ
    rw [hq, Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp, hcommPP]
  have hcommNP : pNeg ≫ qPos = qPos ≫ pNeg := by
    have hp : pNeg = 𝟙 _ - pPos := eq_sub_of_add_eq' hsumP
    rw [hp, Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp, hcommPP]
  have hcommNN : pNeg ≫ qNeg = qNeg ≫ pNeg := by
    have hp : pNeg = 𝟙 _ - pPos := eq_sub_of_add_eq' hsumP
    rw [hp, Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp, hcommPN]
  refine ⟨hqp, hqn, ?_, ?_⟩
  · simp only [Preadditive.comp_add, Preadditive.add_comp, ← Category.assoc]
    rw [hqp, hqn, Category.assoc, Category.assoc, hpq, hpn, ← Category.assoc, ← Category.assoc,
      hcommPP, hcommNN]
  · simp only [Preadditive.comp_add, Preadditive.add_comp, ← Category.assoc]
    rw [hqp, hqn, Category.assoc, Category.assoc, hpn, hpq, ← Category.assoc, ← Category.assoc,
      hcommPN, hcommNP, add_comm]

/-- Merging two adjacent bare-circle digons by a saddle between `some none` and `none` and
collapsing the resulting subdivided circle (Frobenius pair-of-pants multiplication). -/
def digonMerge (X : FoamCat P k C) :
    X.circleObject.circleObject ⟶ X.circleObject.shiftBy 1 :=
  X.circleObject.circleObject.saddle (Option.some_ne_none none) ≫
    (shiftFunctor P k C 1).map (X.circleObject.subdivisionIso none).inv

/-- Reconnecting an auxiliary digon via the undotted cup unit and `digonMerge` acts as the
identity on the surviving digon (F l.2371–2392). -/
theorem digonMerge_unit_left (X : FoamCat P k C) :
    X.circleObject.circleCup ≫ digonMerge X = 𝟙 (X.circleObject.shiftBy 1) := by
  apply hom_ext
  change X.web.addCircle.birthMat P ⬝
    (X.web.addCircle.addCircle.saddleMat P (some none) none ⬝
      (X.web.addCircle.insertMat none).transpose) = X.web.addCircle.proj
  rw [← Matrix.mul_assoc, Web.birth_saddle_eq_insertMat, Web.insertMat_mul_transpose]

theorem digonMerge_unit_right (X : FoamCat P k C) :
    X.circleObject.circleCup ≫ (digonSwapIso X).hom ≫ digonMerge X =
      𝟙 (X.circleObject.shiftBy 1) := by
  have hswap : X.circleObject.circleCup ≫ (digonSwapIso X).hom ≫
      X.circleObject.circleObject.saddle (Option.some_ne_none none) =
      X.circleObject.circleCup ≫
        X.circleObject.circleObject.saddle (Option.some_ne_none none) := by
    apply hom_ext
    change X.web.addCircle.birthMat P ⬝
      ((digonSwapIso X).hom.val ⬝ X.web.addCircle.addCircle.saddleMat P (some none) none) =
      X.web.addCircle.birthMat P ⬝ X.web.addCircle.addCircle.saddleMat P (some none) none
    rw [digonSwapIso_hom_val]
    have hcomm : X.web.addCircle.addCircle.relabelMat (swapOptionLayer X.E) ⬝
        X.web.addCircle.addCircle.saddleMat P (some none) none =
        X.web.addCircle.addCircle.saddleMat P (some none) none ⬝
          X.web.addCircle.addCircle.relabelMat (swapOptionLayer X.E) := by
      ext σ τ
      rw [Web.saddleMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h : X.web.addCircle.addCircle.Adm σ ∧ τ ∘ swapOptionLayer X.E = σ
      · have h1 : τ (some none) = σ none := congrFun h.2 none
        have h2 : τ none = σ (some none) := congrFun h.2 (some none)
        have hτ : X.web.addCircle.addCircle.Adm τ := by
          have h3 : (τ ∘ some) ∘ some = (σ ∘ some) ∘ some := by
            funext y; simpa [swapOptionLayer] using congrFun h.2 (some (some y))
          rw [Web.addCircle_adm, Web.addCircle_adm, h3]
          exact Web.addCircle_adm.1 (Web.addCircle_adm.1 h.1)
        by_cases heq : σ (some none) = σ none
        · have heq' : τ (some none) = τ none := by rw [h1, h2, heq]
          have hS1 : X.web.addCircle.addCircle.Adm σ ∧ σ (some none) = σ none := ⟨h.1, heq⟩
          have hS2 : X.web.addCircle.addCircle.Adm τ ∧ τ (some none) = τ none := ⟨hτ, heq'⟩
          change Web.chi _ * (Web.chi _ * _) = Web.chi _ * _ * Web.chi _
          rw [Web.chi_pos h, Web.chi_pos hS1, Web.chi_pos hS2, h1, heq]
          ring
        · have heq' : τ (some none) ≠ τ none := fun h' => heq (by rw [← h2, ← h1, h'])
          have hN1 : ¬ (X.web.addCircle.addCircle.Adm σ ∧ σ (some none) = σ none) :=
            fun x => heq x.2
          have hN2 : ¬ (X.web.addCircle.addCircle.Adm τ ∧ τ (some none) = τ none) :=
            fun x => heq' x.2
          change Web.chi _ * (Web.chi _ * _) = Web.chi _ * _ * Web.chi _
          rw [Web.chi_neg hN1, Web.chi_neg hN2]
          ring
      · simp [Web.relabelMat, Web.chi_neg h]
    rw [hcomm, ← Matrix.mul_assoc, Web.birth_saddle_eq_insertMat]
    ext σ τ
    rw [Web.mul_relabelMat_apply]
    have heq : τ ∘ swapOptionLayer X.E = Web.extend (σ none) σ ↔ τ = Web.extend (σ none) σ := by
      constructor <;> intro h <;> funext x <;> rcases x with _ | _ | y
      · simpa [swapOptionLayer, extend_some] using congrFun h (some none)
      · simpa [swapOptionLayer, extend_some] using congrFun h none
      · simpa [swapOptionLayer, extend_some] using congrFun h (some (some y))
      · simpa [swapOptionLayer, extend_some] using congrFun h (some none)
      · simpa [swapOptionLayer, extend_some] using congrFun h none
      · simpa [swapOptionLayer, extend_some] using congrFun h (some (some y))
    by_cases hA : X.web.addCircle.Adm σ
    · by_cases hτ : τ = Web.extend (σ none) σ
      · have hsw : Web.extend (σ none) σ ∘ swapOptionLayer X.E = Web.extend (σ none) σ := by
          have h' := heq.2 hτ
          rwa [hτ] at h'
        have hτA : X.web.addCircle.addCircle.Adm (Web.extend (σ none) σ) :=
          Web.addCircle_adm.2 hA
        rw [hτ]
        simp [Web.insertMat, hA, hsw, hτA, Web.chi_pos]
      · simp [Web.insertMat, hA, hτ,
          show ¬ (τ ∘ swapOptionLayer X.E = Web.extend (σ none) σ) from fun h => hτ (heq.1 h),
          Web.chi_neg]
    · simp [Web.insertMat, hA, Web.chi_neg]
  calc
    X.circleObject.circleCup ≫ (digonSwapIso X).hom ≫ digonMerge X =
      (X.circleObject.circleCup ≫ (digonSwapIso X).hom ≫
        X.circleObject.circleObject.saddle (Option.some_ne_none none)) ≫
        (shiftFunctor P k C 1).map (X.circleObject.subdivisionIso none).inv := by
      simp only [digonMerge, Category.assoc]
    _ = X.circleObject.circleCup ≫ digonMerge X := by
      rw [hswap]; simp only [digonMerge, Category.assoc]
    _ = 𝟙 (X.circleObject.shiftBy 1) := digonMerge_unit_left X

end FoamCat

end ExoticS4.Gl2.Tangle

/-! ### Abstract commuting digon reconnection and homology lift transfer (`[Invertible (2 : k)]`)
(F l.2371–2392, extending `WeightChange.lean`) -/

namespace ExoticS4.SweepAlgebra

section CommutingDigons

variable {A : Type*} [Ring A]

/-- Two commuting complete orthogonal idempotent pairs `(p₊, p₋)` and `(q₊, q₋)` yield a
complete system of four pairwise orthogonal idempotents and two complementary parity-reconnection
idempotents `p₊ q₊ + p₋ q₋` and `p₊ q₋ + p₋ q₊` (F l.2302–2327, 2371–2392). -/
theorem commuting_digon_reconnection {pPos pNeg qPos qNeg : A}
    (hpPos : IsIdempotentElem pPos) (hpNeg : IsIdempotentElem pNeg)
    (hpOrth₁ : pPos * pNeg = 0) (hpOrth₂ : pNeg * pPos = 0) (hpSum : pPos + pNeg = 1)
    (hqPos : IsIdempotentElem qPos) (hqNeg : IsIdempotentElem qNeg)
    (hqOrth₁ : qPos * qNeg = 0) (hqOrth₂ : qNeg * qPos = 0) (hqSum : qPos + qNeg = 1)
    (hcomm : Commute pPos qPos) :
    let ePP := pPos * qPos
    let ePN := pPos * qNeg
    let eNP := pNeg * qPos
    let eNN := pNeg * qNeg
    IsIdempotentElem ePP ∧ IsIdempotentElem ePN ∧
      IsIdempotentElem eNP ∧ IsIdempotentElem eNN ∧
      ePP + ePN + eNP + eNN = 1 ∧
      IsIdempotentElem (ePP + eNN) ∧ IsIdempotentElem (ePN + eNP) ∧
      (ePP + eNN) * (ePN + eNP) = 0 ∧ (ePN + eNP) * (ePP + eNN) = 0 ∧
      (ePP + eNN) + (ePN + eNP) = 1 := by
  intro ePP ePN eNP eNN
  have hqNegEq : qNeg = 1 - qPos := eq_sub_of_add_eq' hqSum
  have hpNegEq : pNeg = 1 - pPos := eq_sub_of_add_eq' hpSum
  have hPN : Commute pPos qNeg := hqNegEq ▸ (Commute.one_right pPos).sub_right hcomm
  have hNP : Commute pNeg qPos := hpNegEq ▸ (Commute.one_left qPos).sub_left hcomm
  have hNN : Commute pNeg qNeg := hpNegEq ▸ (Commute.one_left qNeg).sub_left hPN
  have iPP : IsIdempotentElem ePP := mixed_projector hpPos hqPos hcomm
  have iPN : IsIdempotentElem ePN := mixed_projector hpPos hqNeg hPN
  have iNP : IsIdempotentElem eNP := mixed_projector hpNeg hqPos hNP
  have iNN : IsIdempotentElem eNN := mixed_projector hpNeg hqNeg hNN
  have oPP_NN : ePP * eNN = 0 := by
    calc ePP * eNN = (pPos * (qPos * pNeg)) * qNeg := by simp only [ePP, eNN, mul_assoc]
      _ = (pPos * (pNeg * qPos)) * qNeg := by rw [hNP.symm.eq]
      _ = (pPos * pNeg) * (qPos * qNeg) := by simp only [mul_assoc]
      _ = 0 := by rw [hpOrth₁, zero_mul]
  have oNN_PP : eNN * ePP = 0 := by
    calc eNN * ePP = (pNeg * (qNeg * pPos)) * qPos := by simp only [ePP, eNN, mul_assoc]
      _ = (pNeg * (pPos * qNeg)) * qPos := by rw [hPN.symm.eq]
      _ = (pNeg * pPos) * (qNeg * qPos) := by simp only [mul_assoc]
      _ = 0 := by rw [hpOrth₂, zero_mul]
  have oPN_NP : ePN * eNP = 0 := by
    calc ePN * eNP = (pPos * (qNeg * pNeg)) * qPos := by simp only [ePN, eNP, mul_assoc]
      _ = (pPos * (pNeg * qNeg)) * qPos := by rw [hNN.symm.eq]
      _ = (pPos * pNeg) * (qNeg * qPos) := by simp only [mul_assoc]
      _ = 0 := by rw [hpOrth₁, zero_mul]
  have oNP_PN : eNP * ePN = 0 := by
    calc eNP * ePN = (pNeg * (qPos * pPos)) * qNeg := by simp only [ePN, eNP, mul_assoc]
      _ = (pNeg * (pPos * qPos)) * qNeg := by rw [hcomm.symm.eq]
      _ = (pNeg * pPos) * (qPos * qNeg) := by simp only [mul_assoc]
      _ = 0 := by rw [hpOrth₂, zero_mul]
  have oPP_PN : ePP * ePN = 0 := by
    calc ePP * ePN = (pPos * (qPos * pPos)) * qNeg := by simp only [ePP, ePN, mul_assoc]
      _ = (pPos * (pPos * qPos)) * qNeg := by rw [hcomm.symm.eq]
      _ = (pPos * pPos) * (qPos * qNeg) := by simp only [mul_assoc]
      _ = 0 := by rw [hqOrth₁, mul_zero]
  have oPP_NP : ePP * eNP = 0 := by
    calc ePP * eNP = (pPos * (qPos * pNeg)) * qPos := by simp only [ePP, eNP, mul_assoc]
      _ = (pPos * (pNeg * qPos)) * qPos := by rw [hNP.symm.eq]
      _ = (pPos * pNeg) * (qPos * qPos) := by simp only [mul_assoc]
      _ = 0 := by rw [hpOrth₁, zero_mul]
  have oNN_PN : eNN * ePN = 0 := by
    calc eNN * ePN = (pNeg * (qNeg * pPos)) * qNeg := by simp only [eNN, ePN, mul_assoc]
      _ = (pNeg * (pPos * qNeg)) * qNeg := by rw [hPN.symm.eq]
      _ = (pNeg * pPos) * (qNeg * qNeg) := by simp only [mul_assoc]
      _ = 0 := by rw [hpOrth₂, zero_mul]
  have oNN_NP : eNN * eNP = 0 := by
    calc eNN * eNP = (pNeg * (qNeg * pNeg)) * qPos := by simp only [eNN, eNP, mul_assoc]
      _ = (pNeg * (pNeg * qNeg)) * qPos := by rw [hNN.symm.eq]
      _ = (pNeg * pNeg) * (qNeg * qPos) := by simp only [mul_assoc]
      _ = 0 := by rw [hqOrth₂, mul_zero]
  have oPN_PP : ePN * ePP = 0 := by
    calc ePN * ePP = (pPos * (qNeg * pPos)) * qPos := by simp only [ePN, ePP, mul_assoc]
      _ = (pPos * (pPos * qNeg)) * qPos := by rw [hPN.symm.eq]
      _ = (pPos * pPos) * (qNeg * qPos) := by simp only [mul_assoc]
      _ = 0 := by rw [hqOrth₂, mul_zero]
  have oNP_PP : eNP * ePP = 0 := by
    calc eNP * ePP = (pNeg * (qPos * pPos)) * qPos := by simp only [eNP, ePP, mul_assoc]
      _ = (pNeg * (pPos * qPos)) * qPos := by rw [hcomm.symm.eq]
      _ = (pNeg * pPos) * (qPos * qPos) := by simp only [mul_assoc]
      _ = 0 := by rw [hpOrth₂, zero_mul]
  have oPN_NN : ePN * eNN = 0 := by
    calc ePN * eNN = (pPos * (qNeg * pNeg)) * qNeg := by simp only [ePN, eNN, mul_assoc]
      _ = (pPos * (pNeg * qNeg)) * qNeg := by rw [hNN.symm.eq]
      _ = (pPos * pNeg) * (qNeg * qNeg) := by simp only [mul_assoc]
      _ = 0 := by rw [hpOrth₁, zero_mul]
  have oNP_NN : eNP * eNN = 0 := by
    calc eNP * eNN = (pNeg * (qPos * pNeg)) * qNeg := by simp only [eNP, eNN, mul_assoc]
      _ = (pNeg * (pNeg * qPos)) * qNeg := by rw [hNP.symm.eq]
      _ = (pNeg * pNeg) * (qPos * qNeg) := by simp only [mul_assoc]
      _ = 0 := by rw [hqOrth₁, mul_zero]
  have hsum4 : ePP + ePN + eNP + eNN = 1 := by
    calc ePP + ePN + eNP + eNN = pPos * (qPos + qNeg) + pNeg * (qPos + qNeg) := by
          simp only [ePP, ePN, eNP, eNN, mul_add, add_assoc]
      _ = (pPos + pNeg) * 1 := by rw [hqSum, ← add_mul]
      _ = 1 := by rw [hpSum, mul_one]
  refine ⟨iPP, iPN, iNP, iNN, hsum4, ?_, ?_, ?_, ?_, ?_⟩
  · change (ePP + eNN) * (ePP + eNN) = ePP + eNN
    rw [add_mul, mul_add, mul_add, iPP.eq, iNN.eq, oPP_NN, oNN_PP, add_zero, zero_add]
  · change (ePN + eNP) * (ePN + eNP) = ePN + eNP
    rw [add_mul, mul_add, mul_add, iPN.eq, iNP.eq, oPN_NP, oNP_PN, add_zero, zero_add]
  · rw [add_mul, mul_add, mul_add, oPP_PN, oPP_NP, oNN_PN, oNN_NP, add_zero, add_zero]
  · rw [add_mul, mul_add, mul_add, oPN_PP, oPN_NN, oNP_PP, oNP_NN, add_zero, add_zero]
  · rw [← hsum4]; abel

end CommutingDigons

section HomologyLiftTransfer

variable (k : Type*) [CommRing k] [Invertible (2 : k)]
  {H : Type*} [AddCommGroup H] [Module k H]

include k in
/-- Under `[Invertible (2 : k)]`, doubling on any `k`-module is injective. -/
theorem doubling_injective_of_invertible_two :
    Function.Injective (fun x : H => x + x) := by
  intro x y h
  have h2 : (2 : k) • x = (2 : k) • y := by simpa only [two_smul] using h
  have h3 := congrArg (fun z : H => ⅟(2 : k) • z) h2
  simpa only [smul_smul, invOf_mul_self, one_smul] using h3

include k in
/-- Under `[Invertible (2 : k)]`, every blue homology class `b : H` admits a unique red
correction `r : H` with `b + (r + r) = 0` (F l.2376–2386, sharpening `WeightChange`). -/
theorem red_correction_existsUnique (b : H) :
    ∃! r : H, b + (r + r) = 0 := by
  have hb : ∃ c : H, c + c = b :=
    ⟨⅟(2 : k) • b, by rw [← two_smul k, smul_smul, mul_invOf_self, one_smul]⟩
  obtain ⟨r, hr⟩ := exists_red_correction b hb
  exact ⟨r, hr, fun s hs =>
    red_class_unique (doubling_injective_of_invertible_two k) b s r hs hr⟩

include k in
/-- Reversing the orientation of a sublink with class `c` (`b' = b - (c + c)`) transfers the
red homology lift uniquely from `r` to `r + c` (F l.2371–2392). -/
theorem red_reorientation_transfer (b c r r' : H)
    (hr : b + (r + r) = 0) (hr' : (b - (c + c)) + (r' + r') = 0) :
    r' = r + c := by
  have hrc : (b - (c + c)) + ((r + c) + (r + c)) = 0 := by
    calc (b - (c + c)) + ((r + c) + (r + c)) = b + (r + r) := by abel
      _ = 0 := hr
  exact red_class_unique (doubling_injective_of_invertible_two k)
    (b - (c + c)) r' (r + c) hr' hrc

include k in
/-- Full orientation reversal (`b ↦ -b`) negates the unique red homology lift (F l.2371–2392). -/
theorem red_full_reversal_transfer (b r r' : H)
    (hr : b + (r + r) = 0) (hr' : (-b) + (r' + r') = 0) :
    r' = -r := by
  have hneg : (-b) + ((-r) + (-r)) = 0 := by
    calc (-b) + ((-r) + (-r)) = -(b + (r + r)) := by abel
      _ = 0 := by rw [hr, neg_zero]
  exact red_class_unique (doubling_injective_of_invertible_two k) (-b) r' (-r) hr' hneg

include k in
/-- Red reconnection along two balanced components `(b₁, r₁)` and `(b₂, r₂)` uniquely transfers
the total homology lift to `r₁ + r₂`, and exchanging a red cycle `δ` between components
(`(r₁ + δ, r₂ - δ)`) preserves total balance and shifts the component blue classes by `∓ 2δ`
(F l.2371–2392). -/
theorem red_reconnection_transfer (b₁ b₂ r₁ r₂ rTotal δ : H)
    (h₁ : b₁ + (r₁ + r₁) = 0) (h₂ : b₂ + (r₂ + r₂) = 0)
    (hTot : (b₁ + b₂) + (rTotal + rTotal) = 0) :
    rTotal = r₁ + r₂ ∧
      (b₁ - (δ + δ)) + ((r₁ + δ) + (r₁ + δ)) = 0 ∧
      (b₂ + (δ + δ)) + ((r₂ - δ) + (r₂ - δ)) = 0 := by
  have hsum : (b₁ + b₂) + ((r₁ + r₂) + (r₁ + r₂)) = 0 := by
    calc (b₁ + b₂) + ((r₁ + r₂) + (r₁ + r₂)) = (b₁ + (r₁ + r₁)) + (b₂ + (r₂ + r₂)) := by abel
      _ = 0 := by rw [h₁, h₂, add_zero]
  refine ⟨red_class_unique (doubling_injective_of_invertible_two k)
      (b₁ + b₂) rTotal (r₁ + r₂) hTot hsum, ?_, ?_⟩
  · calc (b₁ - (δ + δ)) + ((r₁ + δ) + (r₁ + δ)) = b₁ + (r₁ + r₁) := by abel
      _ = 0 := h₁
  · calc (b₂ + (δ + δ)) + ((r₂ - δ) + (r₂ - δ)) = b₂ + (r₂ + r₂) := by abel
      _ = 0 := h₂

end HomologyLiftTransfer

end ExoticS4.SweepAlgebra
