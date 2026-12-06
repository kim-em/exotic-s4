module

public import ExoticS4.Lib.Gluing.Sweep

/-!
# Width erasure in the sweep interface

The current interface can keep every constant coefficient and all vacuum data while erasing
positive width. This tests the provenance required by F 2485–2496 and X 2025–2028.
-/

@[expose] public section

namespace ExoticS4.SweepTheory

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation}
  {cut : Cut X} {T : ThomModel} {F : FaceTheory k o cut T}

/-- Preserve the constant coefficients (including the vacuum) and erase the widths and all
nonconstant coefficients. The replacement retains the geometric face, the word and lift groups,
and the vacuum trace maps. The lower-width test becomes vacuous. -/
noncomputable def eraseWidth (S : SweepTheory k F) : SweepTheory k F := by
  classical
  let constant (g : S.Word) (l : F.Link) : (F.C.Hom (F.obj l) (F.obj l)).cocycles :=
    Classical.choose (Submodule.Quotient.mk_surjective _ (S.coeff g l 0))
  have constant_class (g : S.Word) (l : F.Link) :
      Submodule.Quotient.mk (constant g l) = S.coeff g l 0 :=
    Classical.choose_spec (Submodule.Quotient.mk_surjective _ (S.coeff g l 0))
  exact { S with
    width := fun _ _ => 0
    width_one := fun _ => rfl
    width_inv := fun _ _ => rfl
    width_conj := fun _ _ _ => rfl
    width_vac := fun _ => rfl
    coeff := fun g l n => if n = 0 then S.coeff g l 0 else 0
    coeff_deg := fun g l n => if h : n = 0 then by simpa [h] using S.coeff_deg g l 0
      else by simp [h]
    coeff_inv := fun g l n => by simp [S.coeff_inv]
    coeff_conj := fun g h l n => by simp [S.coeff_conj]
    coeff_one := fun l n => by simp [S.coeff_one]
    pole_bound := fun _ _ n hn => by simp [ne_of_lt (show n < 0 from hn)]
    leadingRep := fun g l => constant g l
    leadingRep_closed := fun g l => (constant g l).property
    leadingRep_class := fun g l => by simpa [GComplex.cls] using constant_class g l
    leading := fun _ _ h => (Nat.lt_irrefl 0 h).elim
    vacValue_class := fun g => by simpa using S.vacValue_class g }

/-- The replacement above retains the constant term even on links of positive geometric width. -/
theorem eraseWidth_coeff_zero (S : SweepTheory k F) (g : S.Word) (l : F.Link) :
    S.eraseWidth.coeff g l 0 = S.coeff g l 0 := rfl

end ExoticS4.SweepTheory
