/-
The homogeneous fibre of the foam category at T = 0 (F l.1196-1200).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Parameter
public import ExoticS4.Lib.Gl2.Tangle.Cx
public import Mathlib.CategoryTheory.Quotient.Linear

/-!
# Reduction of foams modulo T

Since T has quantum degree 4 (F l.1196-1197), the degree-d relation module is
T times the degree-(d-4) foam module. In particular it is not the image of an
endomorphism of a fixed homogeneous Hom. This construction also applies to the
empty web. `FoamCat₀.reduce` is additive and k-linear, so existing complexes,
chain maps and homotopy equivalences specialize by `Cx.map` and `Cx.HEquiv.map`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open CategoryTheory Web

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}
  {C E E' : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

/-- Multiplication of a matrix by the parameter T, as a k-linear map. -/
def teeMatrix (P : Pigments R) (k : Type) [CommRing k] [Algebra k R]
    (E E' : Type) : Matrix (E → Bool) (E' → Bool) R →ₗ[k]
      Matrix (E → Bool) (E' → Bool) R where
  toFun M := P.teeVal • M
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _

/-- Degree-d multiples of T come from foams of degree d-4. -/
def teeFoamSub (P : Pigments R) (k : Type) [CommRing k] [Algebra k R]
    (W : Web C E) (W' : Web C E') (d : ℤ) :
    Submodule k (Matrix (E → Bool) (E' → Bool) R) :=
  (foamSub P k W W' (d - 4)).map (teeMatrix P k E E')

theorem mem_teeFoamSub {W : Web C E} {W' : Web C E'} {d : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) R} :
    M ∈ teeFoamSub P k W W' d ↔
      ∃ N, IsFoam P k W W' (d - 4) N ∧ P.teeVal • N = M := Iff.rfl

/-- The relation module lies in the degree-d foam module. -/
theorem teeFoamSub_le (W : Web C E) (W' : Web C E') (d : ℤ) :
    teeFoamSub P k W W' d ≤ foamSub P k W W' d := by
  rintro M ⟨N, hN, rfl⟩
  exact (hN.tee_mul P).of_eq (by ring)

namespace FoamCat

variable {C : Type}

/-- Congruence modulo the degree-four parameter, with the source degree recorded. -/
def teeRel : HomRel (FoamCat P k C) := fun X Y f g =>
  f.val - g.val ∈ teeFoamSub P k X.web Y.web (Y.shift - X.shift)

instance : Congruence (teeRel (P := P) (k := k) (C := C)) where
  equivalence :=
    { refl := fun f => by simp [teeRel]
      symm := fun {f g} h => by simpa only [teeRel, neg_sub] using neg_mem h
      trans := fun {f g h} h₁ h₂ => by
        simpa only [teeRel, sub_add_sub_cancel] using add_mem h₁ h₂ }
  comp_left {X Y Z} f g g' h := by
    obtain ⟨N, hN, heq⟩ := mem_teeFoamSub.1 h
    refine mem_teeFoamSub.2 ⟨f.val ⬝ N, (f.property.comp hN).of_eq (by ring), ?_⟩
    simpa only [comp_val, Matrix.mul_smul, Matrix.mul_sub] using
      congrArg (fun M => f.val ⬝ M) heq
  comp_right {X Y Z} f f' g h := by
    obtain ⟨N, hN, heq⟩ := mem_teeFoamSub.1 h
    refine mem_teeFoamSub.2 ⟨N ⬝ g.val, (hN.comp g.property).of_eq (by ring), ?_⟩
    simpa only [comp_val, Matrix.smul_mul, Matrix.sub_mul] using
      congrArg (fun M => M ⬝ g.val) heq

theorem teeRel_add ⦃X Y : FoamCat P k C⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y)
    (hf : teeRel f₁ f₂) (hg : teeRel g₁ g₂) : teeRel (f₁ + g₁) (f₂ + g₂) := by
  simpa only [teeRel, add_val, add_sub_add_comm] using add_mem hf hg

theorem teeRel_smul (r : k) ⦃X Y : FoamCat P k C⦄ (f g : X ⟶ Y)
    (hf : teeRel f g) : teeRel (r • f) (r • g) := by
  simpa only [teeRel, smul_val, smul_sub] using
    Submodule.smul_mem (teeFoamSub P k X.web Y.web (Y.shift - X.shift)) r hf

end FoamCat

/-- The homogeneous foam category at T = 0 (F l.1198-1199). -/
abbrev FoamCat₀ (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] (C : Type) :=
  Quotient (FoamCat.teeRel (P := P) (k := k) (C := C))

namespace FoamCat₀

variable {C : Type}

instance : Preadditive (FoamCat₀ P k C) := Quotient.preadditive _ FoamCat.teeRel_add

/-- Reduction modulo T, preserving the quantum shifts of objects. -/
abbrev reduce (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] (C : Type) :
    FoamCat P k C ⥤ FoamCat₀ P k C := Quotient.functor FoamCat.teeRel

instance : (reduce P k C).Additive :=
  Quotient.functor_additive _ FoamCat.teeRel_add

instance : Linear k (FoamCat₀ P k C) := Quotient.linear k _ FoamCat.teeRel_smul

instance : (reduce P k C).Linear k :=
  Quotient.linear_functor k _ FoamCat.teeRel_smul

/-- Exact kernel of reduction in every homogeneous Hom. -/
theorem map_eq_zero_iff {X Y : FoamCat P k C} (f : X ⟶ Y) :
    (reduce P k C).map f = 0 ↔
      ∃ N, IsFoam P k X.web Y.web (Y.shift - X.shift - 4) N ∧ P.teeVal • N = f.val := by
  rw [← (reduce P k C).map_zero, Quotient.functor_map_eq_iff]
  simpa only [FoamCat.teeRel, FoamCat.zero_val, sub_zero] using
    (mem_teeFoamSub (P := P) (k := k) (W := X.web) (W' := Y.web)
      (d := Y.shift - X.shift) (M := f.val))

theorem map_surjective {X Y : FoamCat P k C} :
    Function.Surjective ((reduce P k C).map : (X ⟶ Y) → _) :=
  (reduce P k C).map_surjective

/-- Specialization of the actual finite foam complexes, entry by entry. -/
def reduceCx : Cx (FoamCat P k C) ⥤ Cx (FoamCat₀ P k C) := Cx.map (reduce P k C)

/-- Specialization preserves the chain homotopy equivalences used by local moves. -/
def reduceHEquiv {K L : Cx (FoamCat P k C)} (e : Cx.HEquiv K L) :
    Cx.HEquiv (reduceCx.obj K) (reduceCx.obj L) := e.map (reduce P k C)

end FoamCat₀

end ExoticS4.Gl2.Tangle
