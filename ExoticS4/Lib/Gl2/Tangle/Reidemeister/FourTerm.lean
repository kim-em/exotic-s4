/-
Extract the four differential entries of a two-crossing cube (F l.1272-1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Contraction
public import ExoticS4.Lib.Gl2.Tangle.Morse
/-! # The four-term model of a two-crossing complex

A degree-preserving diagonal change of objects identifies an arbitrary two-crossing
complex with the explicit RII diamond (F l.1272-1283).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Cx.FourCube
open CategoryTheory
variable {A : Type*} [Category A] [Preadditive A]
/-- The matrix object of the original two-crossing cube. -/
abbrev obj (W : Bool × Bool → A) : Mat_ A := ⟨Bool × Bool, W⟩
/-- The same four objects presented as an RII diamond. -/
abbrev normal (W : Bool × Bool → A) : Mat_ A :=
  RIIDiamond.obj (W (false, false)) (W (true, false)) (W (false, true)) (W (true, true))

/-- The diagonal forward change of presentation. -/
def toMatrix (W : Bool × Bool → A) : obj W ⟶ normal W := fun p => match p with
  | (false, false) => fun | (false, false) => 𝟙 _ | _ => 0
  | (true, false) => fun | (true, false) => 𝟙 _ | _ => 0
  | (false, true) => fun | (false, true) => 𝟙 _ | _ => 0
  | (true, true) => fun | (true, true) => 𝟙 _ | _ => 0

/-- The inverse diagonal change of presentation. -/
def fromMatrix (W : Bool × Bool → A) : normal W ⟶ obj W := fun p => match p with
  | (false, false) => fun | (false, false) => 𝟙 _ | _ => 0
  | (true, false) => fun | (true, false) => 𝟙 _ | _ => 0
  | (false, true) => fun | (false, true) => 𝟙 _ | _ => 0
  | (true, true) => fun | (true, true) => 𝟙 _ | _ => 0

theorem to_from (W : Bool × Bool → A) : toMatrix W ≫ fromMatrix W = 𝟙 (obj W) := by
  apply Mat_.hom_ext
  intro p q
  change (∑ r : Bool × Bool, toMatrix W p r ≫ fromMatrix W r q) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
    simp [toMatrix, fromMatrix]

theorem from_to (W : Bool × Bool → A) : fromMatrix W ≫ toMatrix W = 𝟙 (normal W) := by
  apply Mat_.hom_ext
  intro p q
  change (∑ r : Bool × Bool, fromMatrix W p r ≫ toMatrix W r q) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
    simp [toMatrix, fromMatrix]

/-- The original cube with its supplied differential and homological degrees. -/
def source (W : Bool × Bool → A) (n : Bool × Bool → ℤ)
    (δ : obj W ⟶ obj W) (hd : IsHomog n n 1 δ) (hsq : δ ≫ δ = 0) : Cx A :=
  ⟨obj W, n, δ, hd, hsq⟩

theorem d_zero {W : Bool × Bool → A} {n : Bool × Bool → ℤ}
    {δ : obj W ⟶ obj W} (hd : IsHomog n n 1 δ) (hdeg : ∀ p, n p = RIIDiamond.degree p)
    (p q : Bool × Bool) (hbad : RIIDiamond.degree q ≠ RIIDiamond.degree p + 1) : δ p q = 0 :=
  Classical.byContradiction fun h => hbad (by simpa only [hdeg] using hd p q h)

theorem square {W : Bool × Bool → A} {n : Bool × Bool → ℤ}
    {δ : obj W ⟶ obj W} (hd : IsHomog n n 1 δ) (hsq : δ ≫ δ = 0)
    (hdeg : ∀ p, n p = RIIDiamond.degree p) :
    δ (false, false) (true, false) ≫ δ (true, false) (true, true) +
      δ (false, false) (false, true) ≫ δ (false, true) (true, true) = 0 := by
  have h := congrFun (congrFun hsq (false, false)) (true, true)
  change (∑ r : Bool × Bool, δ (false, false) r ≫ δ r (true, true)) = 0 at h
  simp only [Fintype.sum_prod_type, Fintype.sum_bool,
    d_zero hd hdeg (false, false) (false, false) (by decide),
    d_zero hd hdeg (true, true) (true, true) (by decide),
    Limits.comp_zero, Limits.zero_comp, zero_add, add_zero] at h
  exact h

/-- The RII diamond built from the four potentially nonzero differential entries. -/
def target {W : Bool × Bool → A} {n : Bool × Bool → ℤ}
    {δ : obj W ⟶ obj W} (hd : IsHomog n n 1 δ) (hsq : δ ≫ δ = 0)
    (hdeg : ∀ p, n p = RIIDiamond.degree p) : Cx A :=
  RIIDiamond.complex (δ (false, false) (true, false)) (δ (false, false) (false, true))
    (δ (true, false) (true, true)) (δ (false, true) (true, true)) (square hd hsq hdeg)

/-- The diagonal forward chain map to the four-term model. -/
def toHom (W : Bool × Bool → A) (n : Bool × Bool → ℤ)
    (δ : obj W ⟶ obj W) (hd : IsHomog n n 1 δ) (hsq : δ ≫ δ = 0)
    (hdeg : ∀ p, n p = RIIDiamond.degree p) :
    source W n δ hd hsq ⟶ target hd hsq hdeg where
  f := toMatrix W
  deg := by
    change IsHomog n RIIDiamond.degree 0 (toMatrix W)
    rintro ⟨(_ | _), (_ | _)⟩ ⟨(_ | _), (_ | _)⟩ h <;>
      first
      | exact (h rfl).elim
      | simpa only [add_zero] using (hdeg (false, false)).symm
      | simpa only [add_zero] using (hdeg (true, false)).symm
      | simpa only [add_zero] using (hdeg (false, true)).symm
      | simpa only [add_zero] using (hdeg (true, true)).symm
  comm := by
    change δ ≫ toMatrix W = toMatrix W ≫ RIIDiamond.differential
      (δ (false, false) (true, false)) (δ (false, false) (false, true))
      (δ (true, false) (true, true)) (δ (false, true) (true, true))
    apply Mat_.hom_ext
    intro p q
    change (∑ r : Bool × Bool, δ p r ≫ toMatrix W r q) =
      ∑ r : Bool × Bool, toMatrix W p r ≫ RIIDiamond.differential
        (δ (false, false) (true, false)) (δ (false, false) (false, true))
        (δ (true, false) (true, true)) (δ (false, true) (true, true)) r q
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
      simp only [toMatrix, RIIDiamond.differential, Limits.zero_comp, Limits.comp_zero,
        zero_add, add_zero, Category.id_comp, Category.comp_id]
    all_goals exact d_zero hd hdeg _ _ (by decide)

/-- The diagonal inverse chain map from the four-term model. -/
def fromHom (W : Bool × Bool → A) (n : Bool × Bool → ℤ)
    (δ : obj W ⟶ obj W) (hd : IsHomog n n 1 δ) (hsq : δ ≫ δ = 0)
    (hdeg : ∀ p, n p = RIIDiamond.degree p) :
    target hd hsq hdeg ⟶ source W n δ hd hsq where
  f := fromMatrix W
  deg := by
    change IsHomog RIIDiamond.degree n 0 (fromMatrix W)
    rintro ⟨(_ | _), (_ | _)⟩ ⟨(_ | _), (_ | _)⟩ h <;>
      first
      | exact (h rfl).elim
      | simpa only [add_zero] using hdeg (false, false)
      | simpa only [add_zero] using hdeg (true, false)
      | simpa only [add_zero] using hdeg (false, true)
      | simpa only [add_zero] using hdeg (true, true)
  comm := by
    change RIIDiamond.differential (δ (false, false) (true, false))
      (δ (false, false) (false, true)) (δ (true, false) (true, true))
      (δ (false, true) (true, true)) ≫ fromMatrix W = fromMatrix W ≫ δ
    apply Mat_.hom_ext
    intro p q
    change (∑ r : Bool × Bool, RIIDiamond.differential
      (δ (false, false) (true, false)) (δ (false, false) (false, true))
      (δ (true, false) (true, true)) (δ (false, true) (true, true)) p r ≫ fromMatrix W r q) =
      ∑ r : Bool × Bool, fromMatrix W p r ≫ δ r q
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
      simp only [fromMatrix, RIIDiamond.differential, Limits.zero_comp, Limits.comp_zero,
        zero_add, add_zero, Category.id_comp, Category.comp_id]
    all_goals exact (d_zero hd hdeg _ _ (by decide)).symm

/-- Identify a two-crossing complex with its four-term RII model (F l.1272-1283). -/
def extractIso (W : Bool × Bool → A) (n : Bool × Bool → ℤ)
    (δ : obj W ⟶ obj W) (hd : IsHomog n n 1 δ) (hsq : δ ≫ δ = 0)
    (hdeg : ∀ p, n p = RIIDiamond.degree p) :
    source W n δ hd hsq ≅ target hd hsq hdeg where
  hom := toHom W n δ hd hsq hdeg
  inv := fromHom W n δ hd hsq hdeg
  hom_inv_id := hom_ext (to_from W)
  inv_hom_id := hom_ext (from_to W)

end ExoticS4.Gl2.Tangle.Cx.FourCube

namespace ExoticS4.Gl2.Tangle.Cx
open CategoryTheory
variable {A : Type*} [Category A] [Preadditive A]
/-- An object isomorphism induces an isomorphism of complexes concentrated in one degree. -/
def singleIso {X Y : A} (e : X ≅ Y) (n : ℤ) : single X n ≅ single Y n where
  hom := singleMap e.hom n
  inv := singleMap e.inv n
  hom_inv_id := by
    apply hom_ext
    apply Mat_.hom_ext
    intro i j
    cases i
    cases j
    change (∑ _ : Unit, e.hom ≫ e.inv) =
      (𝟙 (single X n).X : _ ⟶ _) () ()
    erw [Mat_.id_apply_self]
    change (∑ _ : Unit, e.hom ≫ e.inv) = 𝟙 X
    simpa only [Fintype.sum_unique] using e.hom_inv_id
  inv_hom_id := by
    apply hom_ext
    apply Mat_.hom_ext
    intro i j
    cases i
    cases j
    change (∑ _ : Unit, e.inv ≫ e.hom) =
      (𝟙 (single Y n).X : _ ⟶ _) () ()
    erw [Mat_.id_apply_self]
    change (∑ _ : Unit, e.inv ≫ e.hom) = 𝟙 Y
    simpa only [Fintype.sum_unique] using e.inv_hom_id
end ExoticS4.Gl2.Tangle.Cx
