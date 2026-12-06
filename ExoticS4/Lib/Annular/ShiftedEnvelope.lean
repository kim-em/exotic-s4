module

public import ExoticS4.Lib.Annular.EvenShift
public import ExoticS4.Lib.Homological.GComplexInverse
public import ExoticS4.Paper.PlanarHom.GradedTransfer

/-!
# Adjoining the even internal translates to a dg category

Translating both ends of a Hom changes its quantum grading by the
difference of their translations. The result is a dg category in which
the shifted Yoneda modules are actually represented (X 3867–3878, 4214–4216).
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

open CategoryTheory TensorProduct

variable {k : Type} [Field k] (C : DGCat k)

set_option backward.isDefEq.respectTransparency false

/-- Adjoin all even translates. On old arrows, composition is the original
one because both translations preserve parity. -/
def evenShiftEnvelope : DGCat k where
  Obj := C.Obj × ℤ
  Hom a b := (C.Hom a.1 b.1).evenShift (b.2 - a.2)
  comp a b c :=
    { f := (C.comp a.1 b.1 c.1).f
      comm := (C.comp a.1 b.1 c.1).comm
      deg_le h q := GComplex.tensorDeg_le _ _ fun t r g f hg hf =>
        C.compL_mem _ _ _ (h₁ := t + 2 * (c.2 - b.2)) (q₁ := r - 2 * (c.2 - b.2))
          hg hf (by omega) (by omega) }
  id a := C.id a.1
  id_deg a := by simpa [GComplex.evenShift] using C.id_deg a.1
  id_closed a := C.id_closed a.1
  id_comp a b := C.id_comp a.1 b.1
  comp_id a b := C.comp_id a.1 b.1
  assoc a b c d := C.assoc a.1 b.1 c.1 d.1

/-- The object with internal coordinate `j` represents exactly the
`j`-translate of the unshifted Yoneda object. The identity on underlying
Hom spaces also commutes with the actions of all shifted test objects. -/
def evenShiftRepresentative (a : C.Obj) (j : ℤ) :
    C.evenShiftEnvelope.shiftedRepresentable (a, 0) j ≅
      C.evenShiftEnvelope.derivedRepresentable (a, j) :=
  let f : ((C.evenShiftEnvelope.coyoneda (a, 0)).evenShift j).Hom
      (C.evenShiftEnvelope.coyoneda (a, j)) :=
    { app b :=
        { f := LinearMap.id
          comm := rfl
          deg_le h q x hx := by
            change x ∈ (C.Hom b.1 a).deg ((h + 2 * j) + 2 * (0 - b.2))
              ((q - 2 * j) - 2 * (0 - b.2)) at hx
            change x ∈ (C.Hom b.1 a).deg (h + 2 * (j - b.2)) (q - 2 * (j - b.2))
            simpa only [show h + 2 * j + 2 * (0 - b.2) = h + 2 * (j - b.2) by omega,
              show q - 2 * j - 2 * (0 - b.2) = q - 2 * (j - b.2) by omega] using hx }
      natural := fun _ _ _ _ => rfl }
  Localization.isoOfHom _ C.evenShiftEnvelope.rightModuleQuasiIso f fun b =>
    (f.app b).quasiIso_of_bijective Function.bijective_id

/-- Degree-preserving Hom in perverse degree `n` between the two translated
objects. The underlying Hom has the same diagonal degree. -/
theorem evenShiftEnvelope_Hom (a b : C.Obj) (i j n : ℤ) :
    (C.evenShiftEnvelope.Hom (a, i) (b, j)).Hdeg n 0 =
      (C.Hom a b).Hdeg (n + 2 * (j - i)) (2 * (i - j)) := by
  change (C.Hom a b).Hdeg _ (0 - 2 * (j - i)) = _
  rw [show 0 - 2 * (j - i) = 2 * (i - j) by omega]

/-- Negative Homs between shifts follow from the unshifted perverse bound. -/
theorem evenShiftEnvelope_negative (a b : C.Obj) (bound : (C.Hom a b).CohGE 0)
    (i j n : ℤ) (hn : n < 0) : (C.evenShiftEnvelope.Hom (a, i) (b, j)).Hdeg n 0 = ⊥ :=
  (C.evenShiftEnvelope_Hom a b i j n).trans ((GComplex.cohGE_iff.mp bound) _ _ (by omega))

/-- The unshifted boundary concentration of Proposition 7.2 separates
distinct grading characters on the actual objects of the shift envelope. -/
theorem evenShiftEnvelope_orthogonal (a b : C.Obj)
    (boundary : ∀ h q : ℤ, h + q = 0 → q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥)
    {i j : ℤ} (hne : i ≠ j) : (C.evenShiftEnvelope.Hom (a, i) (b, j)).Hdeg 0 0 = ⊥ :=
  (C.evenShiftEnvelope_Hom a b i j 0).trans (boundary _ _ (by omega) (by omega))

end ExoticS4.DGCat
