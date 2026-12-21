import ExoticS4.Paper.Manifold.FourBarPolygonWords
import ExoticS4.Paper.Manifold.PrintedCableWord

/-!
# Polygon words in the printed four-bar group

The final based cover is the cover of the printed attachment. The four
stable letters use one basepoint from the original core; the polygon words
in those letters form a free basis (X l.816–855).
-/

set_option autoImplicit false

noncomputable section

open OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar.PrintedFourBar

open CableBar FourBarAttachment

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ) (p : Section × Band)

local notation "Y" => PrintedFourBar.Space H J a b c d i j
local notation "k" => PrintedFourBar.coreMap H J a b c d i j
local notation "cover" => basedCover H J a b c d i j p

/-- The lower-to-higher stable letters in the printed four-bar model
(X l.844–855). -/
def paperStableLetter (t : Pi1.Bar) : Loops Y (k oBase) :=
  (basedStableLettersOfLastCover H a b c d p cover (stableLetterBar.symm t))⁻¹

/-- The based pushout gives the paper's four generators directly in the
printed exterior under the three shear identities (X l.816–855). -/
theorem exists_mulEquiv_paperStableLetters
    (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1) (h₀₃ : i 1 + j 1 = 0) :
    ∃ E : Loops Y (k oBase) ≃* FreeGroup Pi1.Bar,
      ∀ t, E (paperStableLetter H J a b c d i j p t) = FreeGroup.of t := by
  obtain ⟨E, hE⟩ := exists_mulEquiv_freeGroup_of_last_cover H a b c d p cover
    (map_core_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃)
    (map_finalBar_eq_one H J a b c d i j h₁₂ h₄₅ h₀₃ (cover).sidePoint)
  exact exists_mulEquiv_paperStableLetters_of_basis _ E hE

/-- The prescribed word of a polygon circuit on the printed attachment's
based stable letters (X l.844–855). -/
def polygonWordValue (r : Fin 4) : Loops Y (k oBase) :=
  FreeGroup.lift (paperStableLetter H J a b c d i j p) (Pi1.meridianWord r)

/-- The row-zero word is expressed in the same directed stable letters as
the existing physical cable and bar-03 passages (X l.844–855). -/
theorem polygonWordValue_zero :
    polygonWordValue H J a b c d i j p 0 =
      positiveBar67 H J a b c d i j p * positiveBar03 H J a b c d i j p := by
  simp only [polygonWordValue, Pi1.meridianWord, map_mul, FreeGroup.lift_apply_of]
  rfl

/-- The four prescribed polygon words freely generate the printed
exterior group. Identifying each with the corresponding oriented cap
meridian is a separate geometric step (X l.844–855). -/
theorem polygonWordValue_freeBasis
    (h₁₂ : a 1 + b 1 = 0) (h₄₅ : c 1 + d 1 = 1) (h₀₃ : i 1 + j 1 = 0) :
    ∃ B : FreeGroupBasis (Fin 4) (Loops Y (k oBase)),
      ∀ r, B r = polygonWordValue H J a b c d i j p r := by
  obtain ⟨E, hE⟩ := exists_mulEquiv_paperStableLetters H J a b c d i j p h₁₂ h₄₅ h₀₃
  have h : E.symm.toMonoidHom = FreeGroup.lift (paperStableLetter H J a b c d i j p) := by
    apply FreeGroup.lift.symm.injective
    funext t
    change E.symm (FreeGroup.of t) = FreeGroup.lift _ (FreeGroup.of t)
    rw [FreeGroup.lift_apply_of, MulEquiv.symm_apply_eq]
    exact (hE t).symm
  exact ⟨Pi1.meridianBasis.map E.symm, fun r ↦ by
    change E.symm.toMonoidHom (Pi1.meridianBasis r) = _
    rw [Pi1.meridianBasis_apply, h]
    rfl⟩

end ExoticS4.KnotBar.PrintedFourBar
