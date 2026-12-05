/-
Extract the four differential entries of a two-crossing cube (F l.1272-1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.FourTerm
/-! # Exchanging the indices of a two-crossing complex

A degree-preserving permutation exchanges the two middle vertices before applying
the explicit RII diamond contraction (F l.1272-1283).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Cx.FourCubeSwap
open CategoryTheory
variable {A : Type*} [Category A] [Preadditive A]
/-- The matrix object of the original two-crossing cube. -/
abbrev obj (W : Bool × Bool → A) : Mat_ A := ⟨Bool × Bool, W⟩
/-- The four objects with the two middle vertices exchanged. -/
abbrev normal (W : Bool × Bool → A) : Mat_ A :=
  RIIDiamond.obj (W (false, false)) (W (false, true)) (W (true, false)) (W (true, true))

/-- The permutation matrix exchanging the middle vertices. -/
def toMatrix (W : Bool × Bool → A) : obj W ⟶ normal W := fun p => match p with
  | (false, false) => fun | (false, false) => 𝟙 _ | _ => 0
  | (true, false) => fun | (false, true) => 𝟙 _ | _ => 0
  | (false, true) => fun | (true, false) => 𝟙 _ | _ => 0
  | (true, true) => fun | (true, true) => 𝟙 _ | _ => 0

/-- The inverse middle-vertex permutation matrix. -/
def fromMatrix (W : Bool × Bool → A) : normal W ⟶ obj W := fun p => match p with
  | (false, false) => fun | (false, false) => 𝟙 _ | _ => 0
  | (true, false) => fun | (false, true) => 𝟙 _ | _ => 0
  | (false, true) => fun | (true, false) => 𝟙 _ | _ => 0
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

/-- The supplied two-crossing complex. -/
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
    δ (false, false) (false, true) ≫ δ (false, true) (true, true) +
      δ (false, false) (true, false) ≫ δ (true, false) (true, true) = 0 := by
  simpa only [add_comm] using FourCube.square hd hsq hdeg

/-- The RII diamond with its two crossing indices exchanged. -/
def target {W : Bool × Bool → A} {n : Bool × Bool → ℤ}
    {δ : obj W ⟶ obj W} (hd : IsHomog n n 1 δ) (hsq : δ ≫ δ = 0)
    (hdeg : ∀ p, n p = RIIDiamond.degree p) : Cx A :=
  RIIDiamond.complex (δ (false, false) (false, true)) (δ (false, false) (true, false))
    (δ (false, true) (true, true)) (δ (true, false) (true, true)) (square hd hsq hdeg)

/-- The forward chain map exchanging the middle vertices. -/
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
      | simpa only [add_zero, RIIDiamond.degree] using (hdeg (false, false)).symm
      | simpa only [add_zero, RIIDiamond.degree] using (hdeg (true, false)).symm
      | simpa only [add_zero, RIIDiamond.degree] using (hdeg (false, true)).symm
      | simpa only [add_zero, RIIDiamond.degree] using (hdeg (true, true)).symm
  comm := by
    change δ ≫ toMatrix W = toMatrix W ≫ RIIDiamond.differential
      (δ (false, false) (false, true)) (δ (false, false) (true, false))
      (δ (false, true) (true, true)) (δ (true, false) (true, true))
    apply Mat_.hom_ext
    intro p q
    change (∑ r : Bool × Bool, δ p r ≫ toMatrix W r q) =
      ∑ r : Bool × Bool, toMatrix W p r ≫ RIIDiamond.differential
        (δ (false, false) (false, true)) (δ (false, false) (true, false))
        (δ (false, true) (true, true)) (δ (true, false) (true, true)) r q
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
      simp only [toMatrix, RIIDiamond.differential, Limits.zero_comp, Limits.comp_zero,
        zero_add, add_zero, Category.id_comp, Category.comp_id]
    all_goals exact d_zero hd hdeg _ _ (by decide)

/-- The inverse chain map exchanging the middle vertices. -/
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
      | simpa only [add_zero, RIIDiamond.degree] using hdeg (false, false)
      | simpa only [add_zero, RIIDiamond.degree] using hdeg (true, false)
      | simpa only [add_zero, RIIDiamond.degree] using hdeg (false, true)
      | simpa only [add_zero, RIIDiamond.degree] using hdeg (true, true)
  comm := by
    change RIIDiamond.differential (δ (false, false) (false, true))
      (δ (false, false) (true, false)) (δ (false, true) (true, true))
      (δ (true, false) (true, true)) ≫ fromMatrix W = fromMatrix W ≫ δ
    apply Mat_.hom_ext
    intro p q
    change (∑ r : Bool × Bool, RIIDiamond.differential
      (δ (false, false) (false, true)) (δ (false, false) (true, false))
      (δ (false, true) (true, true)) (δ (true, false) (true, true)) p r ≫ fromMatrix W r q) =
      ∑ r : Bool × Bool, fromMatrix W p r ≫ δ r q
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
      simp only [fromMatrix, RIIDiamond.differential, Limits.zero_comp, Limits.comp_zero,
        zero_add, add_zero, Category.id_comp, Category.comp_id]
    all_goals exact (d_zero hd hdeg _ _ (by decide)).symm

/-- Exchange the crossing indices of the four-term RII model (F l.1283). -/
def extractIso (W : Bool × Bool → A) (n : Bool × Bool → ℤ)
    (δ : obj W ⟶ obj W) (hd : IsHomog n n 1 δ) (hsq : δ ≫ δ = 0)
    (hdeg : ∀ p, n p = RIIDiamond.degree p) :
    source W n δ hd hsq ≅ target hd hsq hdeg where
  hom := toHom W n δ hd hsq hdeg
  inv := fromHom W n δ hd hsq hdeg
  hom_inv_id := hom_ext (to_from W)
  inv_hom_id := hom_ext (from_to W)

end ExoticS4.Gl2.Tangle.Cx.FourCubeSwap
